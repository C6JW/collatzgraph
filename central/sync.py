"""Keep the central state and the public repository in step.

pull: take every solve the judge recorded in ledger.jsonl into the state.
push: commit new statements, definitions, problems.json and the state, and push them (for running
      a round from a laptop; on GitHub the `publish` job of .github/workflows/central.yml pushes)."""
import datetime, json, os, subprocess
import lean
from db import LIB, add_event, item

REPO = LIB
PUBLISHED = ["Collatz/S", "Collatz/D", "problems.json", "central/state.sql"]


def git(*a, check=True):
    return subprocess.run(["git", *a], cwd=REPO, check=check, capture_output=True, text=True).stdout


def new_solves(con):
    """Ledger entries for items the state still has open, in ledger order (the first one wins)."""
    out, seen = [], set()
    for line in open(os.path.join(REPO, "ledger.jsonl")):
        if not line.strip():
            continue
        e = json.loads(line)
        r = item(con, e["problem"])
        if r is None or r["status"] != "open" or e["problem"] in seen:
            continue
        seen.add(e["problem"])
        out.append((e, r))
    return out


def pull(con, fetch=True):
    if fetch:
        git("pull", "-q", "--rebase", "--autostash", "origin", "main")
    out = []
    for e, r in new_solves(con):
        key = e["problem"] + ("_not" if e["result"] == "refuted" else "")
        t = datetime.datetime.fromisoformat(e["received_at"].replace("Z", "+00:00")).timestamp()
        con.execute("UPDATE item SET status=?, resolved_at=?, resolved_by=?, proof_module=?, proof_name=?, value_locked=? WHERE id=?",
                    (e["result"], t, e["by"], f"Collatz.P.{key}", f"Collatz.P.{key}", e.get("points", 0), r["id"]))
        if os.path.exists(os.path.join(REPO, f"Collatz/P/{key}.lean")):
            lean.freeze(con, f"Collatz/P/{key}.lean")
        add_event(con, "resolved", r["id"], {"direction": e["result"], "by": e["by"], "via": "repository"})
        out.append(f"{r['id']} {e['result']} by {e['by']}")
    con.commit()
    return out


def commit_message(names):
    added = [n for n in names if n.startswith("Collatz/S/")]
    return f"Open {len(added)} new problem(s)" if added else "Update central state"


def push():
    git("add", *PUBLISHED)
    names = git("diff", "--cached", "--name-only").split()
    if not names:
        return "nothing to push"
    git("commit", "-q", "-m", commit_message(names))
    git("pull", "-q", "--rebase", "origin", "main")
    git("push", "-q", "origin", "HEAD:main")
    return f"pushed ({sum(n.startswith('Collatz/S/') for n in names)} new statements)"
