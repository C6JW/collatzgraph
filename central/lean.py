"""Everything that touches Lean: one build at a time, staging checks for proposed statements,
materialising accepted statements, and the judge. Only this file decides what is proved."""
import contextlib, fcntl, glob, hashlib, os, re, shutil, signal, subprocess
from db import CFG, DATA, LIB

ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ.get("PATH", ""))
# Optional wrapper that runs a command under a memory cap (on a laptop, e.g. a `systemd-run
# --user --scope -p MemoryMax=8G` script). On a CI runner the job's own machine is the limit.
WRAP = [os.environ["CENTRAL_CAPPED"]] if os.environ.get("CENTRAL_CAPPED") else []
OK_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Tokens a statement, definition or proof file may not contain.
BAD = re.compile(r"\b(sorry|native_decide|axiom|unsafe|implemented_by|extern|opaque|ofReduceBool|"
                 r"reduceBool|skipKernelTC|run_cmd|run_elab|run_meta|elab|elab_rules|macro|"
                 r"macro_rules|syntax|initialize|builtin_initialize)\b|#eval|#exit|\bopen\s+Lean\b|"
                 r"^\s*import\s+Lean\b", re.M)
NOISE = ("designed for use with the module system",)


@contextlib.contextmanager
def build_lock():
    """This machine can run one Lean build at a time; every lake/lean call takes this lock."""
    os.makedirs(DATA, exist_ok=True)
    f = open(os.path.join(DATA, "build.lock"), "w")
    fcntl.flock(f, fcntl.LOCK_EX)
    try:
        yield
    finally:
        fcntl.flock(f, fcntl.LOCK_UN)
        f.close()


def _run(args, timeout=None):
    """Run a command in the library (under the memory cap, if one is set). Returns (returncode, cleaned output)."""
    timeout = timeout or CFG["build_timeout_s"]
    p = subprocess.Popen(WRAP + args, cwd=LIB, env=ENV, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout)
        rc = p.returncode
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out, _ = p.communicate()
        rc, out = 124, (out or "") + f"\nTIMEOUT after {timeout}s"
    lines = [l for l in out.splitlines() if not any(n in l for n in NOISE)]
    return rc, "\n".join(lines)


def mod2rel(mod):
    return mod.replace(".", "/") + ".lean"


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def freeze(con, rel):
    con.execute("INSERT OR REPLACE INTO frozen(path,sha) VALUES(?,?)", (rel, sha(os.path.join(LIB, rel))))


def frozen_ok(con):
    bad = []
    for r in con.execute("SELECT path, sha FROM frozen"):
        p = os.path.join(LIB, r["path"])
        if not os.path.exists(p) or sha(p) != r["sha"]:
            bad.append(r["path"])
    return bad


def _clean_artifacts(rel):
    stem = rel[:-5]
    for pat in (f".lake/build/lib/lean/{stem}.*", f".lake/build/ir/{stem}.*"):
        for f in glob.glob(os.path.join(LIB, pat)):
            with contextlib.suppress(OSError):
                os.remove(f)


def _staged_files(staging):
    """Relative paths of the Lean files an agent staged. Only Collatz/S/X_<key>.lean (statements)
    and Collatz/D/<Name>.lean (definitions) are allowed."""
    files, errors = [], []
    for root, _, names in os.walk(os.path.join(staging, "Collatz")):
        for n in names:
            rel = os.path.relpath(os.path.join(root, n), staging)
            if re.fullmatch(r"Collatz/S/X_[A-Za-z0-9]+\.lean", rel) or re.fullmatch(r"Collatz/D/[A-Za-z0-9_]+\.lean", rel):
                files.append(rel)
            else:
                errors.append(f"{rel}: only Collatz/S/X_<key>.lean and Collatz/D/<Name>.lean are allowed")
    return sorted(files), errors


def stage_check(staging):
    """Type-check the statements and definitions an agent staged, without keeping anything.
    Returns (ok, report)."""
    files, errors = _staged_files(staging)
    if not files:
        return False, "no staged Lean files under ./Collatz/S or ./Collatz/D"
    for rel in files:
        text = open(os.path.join(staging, rel)).read()
        m = BAD.search(text)
        if m:
            errors.append(f"{rel}: forbidden token `{m.group(0).strip()}`")
        if rel.startswith("Collatz/S/"):
            key = os.path.basename(rel)[:-5]
            if not re.search(rf"\bdef\s+{key}\s*:\s*Prop\s*:=", text):
                errors.append(f"{rel}: must define `def {key} : Prop := ...` (no parameters) inside `namespace Collatz.S`")
            if "namespace Collatz.S" not in text:
                errors.append(f"{rel}: must be inside `namespace Collatz.S`")
        elif os.path.exists(os.path.join(LIB, rel)):
            errors.append(f"{rel}: a definitions file with this name already exists; pick another name or import it")
    if errors:
        return False, "\n".join(errors)
    with build_lock():
        copied = []
        try:
            for rel in files:
                dst = os.path.join(LIB, rel)
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                shutil.copyfile(os.path.join(staging, rel), dst)
                copied.append(rel)
            rc, out = _run(["lake", "build"] + [r[:-5].replace("/", ".") for r in files])
        finally:
            for rel in copied:
                with contextlib.suppress(OSError):
                    os.remove(os.path.join(LIB, rel))
                _clean_artifacts(rel)
    return rc == 0, ("OK: all staged files type-check" if rc == 0 else out[-6000:])


def materialise(con, staging, keymap):
    """Copy staged files into the library, renaming X_<key> to its final id, build, and freeze.
    Returns (ok, detail)."""
    files, errors = _staged_files(staging)
    if errors:
        return False, "\n".join(errors)
    pat = re.compile(r"\b(" + "|".join(re.escape(k) for k in keymap) + r")\b") if keymap else None
    written = []
    with build_lock():
        for rel in files:
            text = open(os.path.join(staging, rel)).read()
            if pat:
                text = pat.sub(lambda m: keymap[m.group(1)], text)
            base = os.path.basename(rel)[:-5]
            if rel.startswith("Collatz/S/"):
                if base not in keymap:
                    continue  # a staged statement that was not accepted
                rel = f"Collatz/S/{keymap[base]}.lean"
            dst = os.path.join(LIB, rel)
            if os.path.exists(dst):
                return False, f"{rel} already exists"
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            open(dst, "w").write(text)
            written.append(rel)
        rc, out = _run(["lake", "build"] + [r[:-5].replace("/", ".") for r in written])
        if rc != 0:
            for rel in written:
                os.remove(os.path.join(LIB, rel))
                _clean_artifacts(rel)
            return False, out[-4000:]
    for rel in written:
        freeze(con, rel)
    return True, written


def write_bridge(con, sid, title, premises, conclusion, names):
    """A bridge statement is generated mechanically: (P1 → P2 → ... → C). `names` maps an item id
    to (lean_module, lean_name). Literals may be negated with the prefix 'not:'."""
    def render(l):
        neg = l.startswith("not:")
        mod, name = names[l[4:] if neg else l]
        return (f"(¬ {name})" if neg else name), mod
    parts = [render(l) for l in premises + [conclusion]]
    imports = sorted({m for _, m in parts})
    body = " → ".join(p for p, _ in parts)
    text = "".join(f"import {m}\n" for m in imports) + f"\nnamespace Collatz.S\n\n/-- Bridge: {title} -/\ndef {sid} : Prop := {body}\n\nend Collatz.S\n"
    rel = f"Collatz/S/{sid}.lean"
    dst = os.path.join(LIB, rel)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with build_lock():
        open(dst, "w").write(text)
        rc, out = _run(["lake", "build", f"Collatz.S.{sid}"])
        if rc != 0:
            os.remove(dst)
            _clean_artifacts(rel)
            return False, out[-3000:]
    freeze(con, rel)
    return True, rel


def judge(con, row, direction, src_text, dry=False):
    """Decide whether `src_text` resolves item `row` in the given direction ('proved'/'refuted').
    Passes only if: no forbidden token, frozen files untouched, the module builds under the cap,
    the theorem has exactly the type of the frozen statement (or its negation), it depends only on
    the three standard axioms, and the independent kernel re-check accepts the module."""
    iid = row["id"]
    thm = f"Collatz.P.{iid}" + ("" if direction == "proved" else "_not")
    m = BAD.search(src_text)
    if m:
        return False, f"forbidden token `{m.group(0).strip()}`"
    bad = frozen_ok(con)
    if bad:
        return False, "frozen files changed: " + ", ".join(bad[:5])
    rel = f"Collatz/P/{iid}.lean"
    dst = os.path.join(LIB, rel)
    scratch = os.path.join(LIB, "Collatz/C/Judge.lean")
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    os.makedirs(os.path.dirname(scratch), exist_ok=True)
    typ = row["lean_name"] if direction == "proved" else f"¬ {row['lean_name']}"
    ok, detail = False, ""
    with build_lock():
        try:
            if os.path.exists(dst):
                return False, f"{rel} already exists (item already resolved?)"
            open(dst, "w").write(src_text)
            rc, out = _run(["lake", "build", f"Collatz.P.{iid}"])
            if rc != 0:
                detail = "build failed:\n" + out[-3000:]
                return False, detail
            open(scratch, "w").write(f"import {row['lean_module']}\nimport Collatz.P.{iid}\n"
                                     f"example : {typ} := {thm}\n#print axioms {thm}\n")
            rc, out = _run(["lake", "env", "lean", "Collatz/C/Judge.lean"])
            if rc != 0 or "error" in out:
                detail = f"theorem `{thm}` missing or not of type `{typ}`:\n" + out[-2000:]
                return False, detail
            ax = re.search(r"depends on axioms:\s*\[(.*?)\]", out, re.S)
            used = {a.strip() for a in ax.group(1).split(",")} if ax else set()
            if not ax and "does not depend on any axioms" not in out:
                detail = "could not read axiom report:\n" + out[-1000:]
                return False, detail
            if used - OK_AXIOMS:
                detail = "non-standard axioms: " + ", ".join(sorted(used - OK_AXIOMS))
                return False, detail
            rc, out = _run(["lake", "env", "leanchecker", f"Collatz.P.{iid}"])
            if rc != 0:
                detail = "kernel re-check failed:\n" + out[-2000:]
                return False, detail
            ok, detail = True, thm
            return True, thm
        finally:
            with contextlib.suppress(OSError):
                os.remove(scratch)
            if not ok or dry:          # a dry run leaves nothing behind
                with contextlib.suppress(OSError):
                    os.remove(dst)
                _clean_artifacts(rel)
            else:
                freeze(con, rel)
