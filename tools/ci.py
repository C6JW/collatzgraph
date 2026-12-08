#!/usr/bin/env python3
"""Steps of the judge workflow (.github/workflows/judge.yml).

Everything here runs from the base branch. A pull request's file is only ever handled as data:
`mark` and `record` (which hold a write token) never build or run it, and `judge` (which builds it,
inside Lean's sandbox) holds no token.

    mark     classify a pull request; label a submission as `judging`
    judge    fetch the one submitted file and run `lake comparator --paranoid` on it
    record   write the verdict on the pull request, then settle the problem: the earliest
             submission that passed is merged and entered in ledger.jsonl
"""
import json, os, re, subprocess, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cg

REPO = os.environ.get("GITHUB_REPOSITORY", cg.REPO)
SUB = re.compile(r"^Collatz/P/((?:G|S\d{4})(?:_not)?)\.lean$")
MAX_PENDING = 3          # submissions one account may have in the judge at once
MAX_BYTES = 300_000      # size of one proof file
MARK = "<!-- collatzgraph-judge"


def api(path, method="GET", body=None, ok404=False):
    cmd = ["gh", "api", "-X", method, path]
    if body is not None:
        cmd += ["--input", "-"]
    r = subprocess.run(cmd, capture_output=True, text=True, input=json.dumps(body) if body is not None else None)
    if r.returncode != 0:
        if ok404 and "404" in r.stderr:
            return None
        raise RuntimeError(f"{method} {path}: {r.stderr.strip()[:300]}")
    return json.loads(r.stdout) if r.stdout.strip() else None


def out(key, value):
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        f.write(f"{key}<<__CG_EOF__\n{value}\n__CG_EOF__\n")


def comment(n, text):
    api(f"repos/{REPO}/issues/{n}/comments", "POST", {"body": text})


def relabel(n, add=(), remove=()):
    for name in remove:
        api(f"repos/{REPO}/issues/{n}/labels/{name}", "DELETE", ok404=True)
    if add:
        api(f"repos/{REPO}/issues/{n}/labels", "POST", {"labels": list(add)})


def close(n):
    api(f"repos/{REPO}/issues/{n}", "PATCH", {"state": "closed"})


def names(issue):
    return [l["name"] for l in issue["labels"]]


def submission_key(n):
    """The key if the pull request adds exactly one proof file and touches nothing else."""
    files = api(f"repos/{REPO}/pulls/{n}/files?per_page=100")
    if len(files) == 1 and files[0]["status"] == "added":
        m = SUB.match(files[0]["filename"])
        if m:
            return m.group(1), files
    return None, files


# ---- mark -----------------------------------------------------------------------------------

def mark():
    n, action = os.environ["N"], os.environ["ACTION"]
    pr = api(f"repos/{REPO}/pulls/{n}")
    labels = names(pr)
    pid = next((l.split(":", 1)[1] for l in labels if l.startswith("problem:")), "")
    if action == "closed":
        if "submission" in labels and not pr["merged"]:
            out("reconcile", pid)            # a withdrawn submission may have been holding others up
        return
    if action == "synchronize":
        if "submission" in labels:
            relabel(n, add=["withdrawn"], remove=["judging", "passed"])
            comment(n, "This pull request changed after it was received, so it is closed. "
                       "One submission per pull request: open a new one to resubmit.")
            close(n)
            out("reconcile", pid)
        return
    key, files = submission_key(n)
    if not key:
        if any(f["filename"].startswith("Collatz/P/") for f in files):
            comment(n, "Not judged. A submission adds exactly one new file, `Collatz/P/<ID>.lean` "
                       "(or `Collatz/P/<ID>_not.lean` for a refutation), and changes nothing else. "
                       "`python3 tools/cg.py submit <ID>` does this for you.")
        return
    pid, _ = cg.split(key)
    who = pr["user"]["login"]
    if pid not in cg.problems():
        comment(n, f"There is no problem `{pid}`.")
        return close(n)
    done = cg.solved().get(pid)
    if done:
        comment(n, f"`{pid}` was already {done['result']} by @{done['by']}. Closing.")
        return close(n)
    pending = api(f"repos/{REPO}/issues?creator={who}&labels=judging&state=open&per_page=100")
    if len(pending) >= MAX_PENDING:
        comment(n, f"You already have {len(pending)} submissions in the judge. Wait for a verdict, then submit again.")
        return close(n)
    relabel(n, add=["submission", f"problem:{pid}", "judging"])
    out("key", key)
    out("sha", pr["head"]["sha"])


# ---- judge (no token; the only step that touches the submitted file) -------------------------

def judge():
    n, key, sha = os.environ["N"], os.environ["KEY"], os.environ["SHA"]
    def done(verdict, detail):
        out("verdict", verdict)
        out("detail", detail[-3000:])
        print(verdict, "\n", detail)
    git = lambda *a: subprocess.run(["git", *a], cwd=cg.ROOT, capture_output=True)
    if git("fetch", "-q", "--depth=1", "origin", f"pull/{n}/head").returncode != 0:
        return done("fault", "could not fetch the pull request")
    if git("rev-parse", "FETCH_HEAD").stdout.decode().strip() != sha:
        return done("fault", "the pull request changed after it was received")
    path = f"Collatz/P/{key}.lean"
    size = git("cat-file", "-s", f"FETCH_HEAD:{path}")
    if size.returncode != 0 or int(size.stdout or 0) > MAX_BYTES:
        return done("rejected", f"{path} is missing or larger than {MAX_BYTES} bytes")
    with open(os.path.join(cg.ROOT, path), "wb") as f:
        f.write(git("show", f"FETCH_HEAD:{path}").stdout)
    code, text = cg.judge(key, sandbox=True, paranoid=True, timeout=4200)
    tail = "\n".join(text.strip().splitlines()[-25:])
    done({0: "accepted", 1: "rejected"}.get(code, "fault"), tail)


# ---- record ---------------------------------------------------------------------------------

def sh(*a, check=True):
    return subprocess.run(a, cwd=cg.ROOT, check=check, capture_output=True, text=True).stdout


def judged(n):
    """(key, sha) from the judge's own comment on a pull request."""
    for c in reversed(api(f"repos/{REPO}/issues/{n}/comments?per_page=100")):
        if c["user"]["login"] == "github-actions[bot]" and c["body"].startswith(MARK):
            m = re.search(r"key=(\S+) sha=([0-9a-f]{40}) verdict=accepted", c["body"])
            if m:
                return m.group(1), m.group(2)
    return None, None


BOT = ["-c", "user.name=github-actions[bot]", "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com"]


def apply_by_hand(key, pr, sha):
    """Put the judged file on main ourselves. GitHub refuses to let this workflow's token merge a pull
    request whose branch is older than a change to a workflow file on main, even when the pull request
    touches nothing but its proof; committing the one file directly is the same result."""
    n, path = pr["number"], f"Collatz/P/{key}.lean"
    if git_ok("fetch", "-q", "--depth=1", "origin", f"pull/{n}/head") != 0 or sh("git", "rev-parse", "FETCH_HEAD").strip() != sha:
        raise RuntimeError("could not fetch the judged commit")
    body = subprocess.run(["git", "show", f"FETCH_HEAD:{path}"], cwd=cg.ROOT, capture_output=True, check=True).stdout
    for attempt in range(4):
        sh("git", "pull", "-q", "--rebase", "origin", "main")
        if os.path.exists(os.path.join(cg.ROOT, path)):
            raise RuntimeError(f"{path} is already on main")
        with open(os.path.join(cg.ROOT, path), "wb") as f:
            f.write(body)
        sh("git", "add", path)
        sh("git", *BOT, "commit", "-q", "-m", f"{key} by @{pr['user']['login']} (#{n})")
        if git_ok("push", "-q", "origin", "HEAD:main") == 0:
            return sh("git", "rev-parse", "HEAD").strip()
        sh("git", "reset", "-q", "--hard", "origin/main")
        time.sleep(3)
    raise RuntimeError("could not push the proof")


def git_ok(*a):
    return subprocess.run(["git", *a], cwd=cg.ROOT, capture_output=True).returncode


def enter(pid, key, pr, merge_sha):
    """Append the solve to ledger.jsonl on main."""
    p = cg.problems()[pid]
    entry = {"problem": pid, "result": "refuted" if key.endswith("_not") else "proved",
             "by": pr["user"]["login"], "by_id": pr["user"]["id"], "pr": pr["number"],
             "received_at": pr["created_at"], "points": cg.points(p, cg.epoch(pr["created_at"])), "commit": merge_sha}
    for attempt in range(4):
        sh("git", "pull", "-q", "--rebase", "origin", "main")
        with open(os.path.join(cg.ROOT, "ledger.jsonl"), "a") as f:
            f.write(json.dumps(entry) + "\n")
        sh("git", "add", "ledger.jsonl")
        sh("git", *BOT, "commit", "-q", "-m", f"Record {key}: {entry['result']} by {entry['by']} (#{pr['number']}), {entry['points']} points")
        if subprocess.run(["git", "push", "-q", "origin", "HEAD:main"], cwd=cg.ROOT).returncode == 0:
            return entry
        sh("git", "reset", "-q", "--hard", "origin/main")
        time.sleep(3)
    raise RuntimeError("could not push the ledger")


def reconcile(pid):
    """Settle one problem. Submissions are taken in the order they arrived; one still in the judge
    makes the later ones wait, so a slow check never loses to a later, faster one."""
    sh("git", "pull", "-q", "--rebase", "origin", "main")
    prs = api(f"repos/{REPO}/issues?labels=problem:{pid}&state=open&per_page=100&sort=created&direction=asc")
    changed = False
    for issue in sorted((i for i in prs if "pull_request" in i), key=lambda i: i["number"]):
        n, labels = issue["number"], names(issue)
        done = cg.solved().get(pid)
        if done:
            comment(n, f"`{pid}` was {done['result']} first by @{done['by']}"
                       + (f" in #{done['pr']}" if done.get("pr") else "") + ". Closing.")
            relabel(n, add=["late"], remove=["judging"])
            close(n)
        elif "judging" in labels:
            break
        elif "passed" in labels:
            key, sha = judged(n)
            pr = api(f"repos/{REPO}/pulls/{n}")
            again, _ = submission_key(n)
            try:
                if not key or again != key or pr["head"]["sha"] != sha:
                    raise RuntimeError("the pull request is not what was judged")
                try:
                    merged = api(f"repos/{REPO}/pulls/{n}/merge", "PUT",
                                 {"merge_method": "squash", "sha": sha, "commit_title": f"{key} by @{pr['user']['login']} (#{n})"})["sha"]
                    by_hand = None
                except RuntimeError as e:
                    if "403" not in str(e):
                        raise
                    merged = by_hand = apply_by_hand(key, pr, sha)
                entry = enter(pid, key, pr, merged)
                comment(n, ("Merged" if not by_hand else f"Added to main as {by_hand[:7]} (GitHub would not let the bot merge this "
                            f"pull request, so it committed the judged file itself)") +
                           f". `{pid}` is {entry['result']}; **{entry['points']} points** to @{entry['by']}.\n\n"
                           f"Your page, with a card you can share: {cg.SITE}/u/{entry['by'].lower()}/ (it updates in a minute or two).")
                if by_hand:
                    close(n)
                changed = True
            except Exception as e:
                relabel(n, add=["fault"], remove=["passed"])
                comment(n, f"Could not merge this submission ({str(e)[:200]}). Open a new pull request to resubmit.")
                close(n)
        else:
            close(n)
    if changed:
        subprocess.run(["gh", "workflow", "run", "site.yml", "--repo", REPO, "--ref", "main"], capture_output=True)
        # central takes the new solve in at once; its schedule is only a safety net
        subprocess.run(["gh", "workflow", "run", "central.yml", "--repo", REPO, "--ref", "main"], capture_output=True)


def record():
    n, key, sha = os.environ["N"], os.environ.get("KEY", ""), os.environ.get("SHA", "")
    if not key:
        if os.environ.get("RECONCILE"):
            reconcile(os.environ["RECONCILE"])
        return
    pid, _ = cg.split(key)
    died = not os.environ.get("VERDICT")      # the judge job ended without a verdict: its machine was shut down
    verdict = os.environ.get("VERDICT") or "fault"
    detail = (os.environ.get("DETAIL") or "the judge did not finish").replace("```", "'''")
    pr = api(f"repos/{REPO}/pulls/{n}")
    again, _ = submission_key(n)
    if pr["state"] == "open" and pr["head"]["sha"] == sha and again == key and "judging" in names(pr):
        label = {"accepted": "passed", "rejected": "rejected"}.get(verdict, "fault")
        if label == "fault":
            verdict = "fault"
        head = {"passed": "**ACCEPTED** by `lake comparator --paranoid`. It is merged if no earlier submission for this problem passes.",
                "rejected": "**REJECTED** by `lake comparator --paranoid`.",
                "fault": "**FAULT**: the judge could not finish. This is not a verdict on the proof; open a new pull request to try again."}[label]
        if label == "fault" and died:
            head = ("**FAULT**: the judge's machine ran out of memory or time while checking this file and was shut down. "
                    "That usually means the proof is too heavy for the judge (large case splits or long computations). "
                    "Submitting the same file again will end the same way; a lighter proof is judged normally.")
        comment(n, f"{MARK} key={key} sha={sha} verdict={verdict} -->\n{head}\n\n```\n{detail}\n```")
        relabel(n, add=[label], remove=["judging"])
    reconcile(pid)


if __name__ == "__main__":
    {"mark": mark, "judge": judge, "record": record}[sys.argv[1]]()
