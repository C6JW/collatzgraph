"""Steps of .github/workflows/central.yml that are not the round itself. Python and git only: none
of these runs Lean or an agent.

    gate                 is there anything to do? (writes work=true/false to $GITHUB_OUTPUT)
    collect OUT          after a round: copy what it may publish into OUT; fail on anything else
    apply ART            in the publish job: check the artifact ART against this checkout, copy it in
    keeps-ids REF        problems.json still lists every id that REF lists
    message              commit message for what is staged
"""
import json, os, re, shutil, sqlite3, subprocess, sys, tempfile

if __name__ == "__main__" and not os.environ.get("CENTRAL_DATA"):
    os.environ["CENTRAL_DATA"] = tempfile.mkdtemp(prefix="central-")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import db, sync

ROOT = db.LIB
ADDED = [re.compile(r"Collatz/S/S[0-9]{4}\.lean"), re.compile(r"Collatz/D/[A-Za-z0-9_]+\.lean")]
UPDATED = ["problems.json", "central/state.sql"]
MAX_LEAN = 200_000
MAX_STATE = 50_000_000


def git(*a):
    return subprocess.run(["git", *a], cwd=ROOT, check=True, capture_output=True, text=True).stdout


def output(key, value):
    print(f"{key}={value}")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write(f"{key}={value}\n")


def fail(msg):
    print(f"::error::{msg}")
    sys.exit(1)


# ---------------------------------------------------------------- gate
def gate():
    db.load_state()
    con = db.connect()
    solves = sync.new_solves(con)
    agenda = con.execute("SELECT COUNT(*) FROM agenda WHERE done IS NULL").fetchone()[0]
    pending = con.execute("SELECT COUNT(*) FROM submission WHERE status='pending'").fetchone()[0]
    credit = int(db.meta_get(con, "explore_credit", 0))
    room = (db.CFG["max_open"] - con.execute("SELECT COUNT(*) FROM item WHERE status='open' AND kind IN "
            "('statement','bridge')").fetchone()[0]) if db.CFG.get("max_open") else 1
    print(f"new solves: {len(solves)}; pending agenda: {agenda}; pending submissions: {pending}; "
          f"explore credit: {credit}")
    output("work", "true" if solves or agenda or pending or (credit > 0 and room > 0) else "false")


# ---------------------------------------------------------------- think job
def changes():
    """(status, path) for every change in the working tree, untracked files listed one by one."""
    out = git("status", "--porcelain=v1", "-z", "--untracked-files=all")
    return [(e[:2], e[3:]) for e in out.split("\0") if e]


def allowed(status, path):
    if status == "??":
        return any(p.fullmatch(path) for p in ADDED)
    return status == " M" and path in UPDATED


def placeholder(status, path):
    """The sandbox leaves 0-byte read-only files where it denied a write; they carry nothing."""
    full = os.path.join(ROOT, path)
    return status == "??" and os.path.isfile(full) and not os.path.islink(full) and os.path.getsize(full) == 0


def collect(out):
    bad = [f"{s} {p}" for s, p in changes() if not allowed(s, p) and not placeholder(s, p)]
    if bad:
        fail("the round changed files it may not publish (nothing uploaded):\n" + "\n".join(bad))
    os.makedirs(out, exist_ok=True)
    added = [p for s, p in changes() if s == "??" and allowed(s, p)]
    for p in UPDATED + added:          # problems.json and the state always travel together, changed or not
        os.makedirs(os.path.dirname(os.path.join(out, p)) or out, exist_ok=True)
        shutil.copyfile(os.path.join(ROOT, p), os.path.join(out, p))
        print(f"{'added' if p in added else 'copied'} {p}")


# ---------------------------------------------------------------- publish job
def ids(text):
    ps = json.loads(text)
    if not isinstance(ps, list) or not all(isinstance(p, dict) and isinstance(p.get("id"), str) for p in ps):
        raise ValueError("problems.json is not a list of problems")
    out = [p["id"] for p in ps]
    if len(out) != len(set(out)):
        raise ValueError("problems.json repeats an id")
    return set(out)


def apply(art):
    """Every file in the artifact must be an added statement or definition (absent here), or one of
    problems.json and central/state.sql; problems.json may not lose an id; problems.json and the
    state must describe the same problems (they come from one round)."""
    files = []
    for root, dirs, names in os.walk(art):
        for n in dirs + names:
            if os.path.islink(os.path.join(root, n)):
                fail(f"symlink in the artifact: {os.path.relpath(os.path.join(root, n), art)}")
        files += [os.path.relpath(os.path.join(root, n), art) for n in names]
    files = [f for f in files if f != "round.log"]
    errors = []
    for f in sorted(files):
        size = os.path.getsize(os.path.join(art, f))
        if f in UPDATED:
            if not os.path.exists(os.path.join(ROOT, f)):
                errors.append(f"{f}: expected to exist already")
        elif any(p.fullmatch(f) for p in ADDED):
            if os.path.exists(os.path.join(ROOT, f)):
                errors.append(f"{f}: already exists; central may only add files")
            elif size > MAX_LEAN:
                errors.append(f"{f}: {size} bytes")
        else:
            errors.append(f"{f}: not something central publishes")
    if errors:
        fail("artifact refused:\n" + "\n".join(errors))
    new = os.path.join(art, "problems.json")
    state = os.path.join(art, "central/state.sql")
    if not (os.path.exists(new) and os.path.exists(state)):
        fail("artifact refused: problems.json and central/state.sql must come together")
    if os.path.getsize(state) > MAX_STATE:
        fail("artifact refused: central/state.sql is too large")
    try:
        new_ids, old_ids = ids(open(new).read()), ids(open(os.path.join(ROOT, "problems.json")).read())
    except ValueError as e:
        fail(f"artifact refused: {e}")
    if old_ids - new_ids:
        fail("artifact refused: problems.json would lose " + ", ".join(sorted(old_ids - new_ids)))
    con = sqlite3.connect(":memory:")
    try:
        con.executescript(open(state).read())
        state_ids = {r[0] for r in con.execute("SELECT id FROM item WHERE kind != 'seed'")}
    except sqlite3.Error as e:
        fail(f"artifact refused: central/state.sql does not load: {e}")
    if state_ids != new_ids:
        fail("artifact refused: problems.json and central/state.sql disagree on "
             + ", ".join(sorted(state_ids ^ new_ids)[:20]))
    for f in files:
        m = re.fullmatch(r"Collatz/S/(S[0-9]{4})\.lean", f)
        if m and (m.group(1) not in new_ids or m.group(1) in old_ids):
            fail(f"artifact refused: {f} is not a newly opened problem")
    for f in files:
        dst = os.path.join(ROOT, f)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(os.path.join(art, f), dst)
    git("add", "--", *files)
    print(git("diff", "--cached", "--stat") or "no change")


def keeps_ids(ref):
    lost = ids(git("show", f"{ref}:problems.json")) - ids(open(os.path.join(ROOT, "problems.json")).read())
    if lost:
        fail("problems.json would lose " + ", ".join(sorted(lost)))
    print(f"problems.json keeps every id on {ref}")


def message():
    print(sync.commit_message(git("diff", "--cached", "--name-only").split()))


if __name__ == "__main__":
    cmd, args = sys.argv[1], sys.argv[2:]
    {"gate": gate, "collect": collect, "apply": apply, "keeps-ids": keeps_ids, "message": message}[cmd](*args)
