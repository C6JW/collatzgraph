"""Command line for the central model."""
import argparse, json, os, sys
import core, lean, numbers, ops, publish, sync
from db import LIB, add_note, connect, item, items, load_state, now, value_now, write_state


def fmt_age(sec):
    m = int(sec / 60)
    return f"{m}m" if m < 120 else f"{m // 60}h" if m < 2880 else f"{m // 1440}d"


def board(con):
    rows = items(con, "status='open' AND kind IN ('statement','bridge')")
    g = item(con, "G")
    o = numbers.own(g) if g["own"] else None
    print(f"Target G: {g['status']}   effort to a proof {numbers.fmt(g['pn'])}, to a refutation {numbers.fmt(g['dn'])}"
          + (f", chance of neither {o['p_neither']:.0%}" if o else "") + f"   open tasks: {len(rows)}")
    if g["summary"]:
        print("  " + g["summary"])
    for r in sorted(rows, key=lambda r: -value_now(r)):
        tag = ("known " if r["known"] else "") + ("wall? " if r["wall_suspect"] else "")
        print(f"  {r['id']}  {value_now(r):>4} pts  open {fmt_age(now() - r['opened_at']):>4}  "
              f"proof {numbers.fmt(r['pn']):>9}  refute {numbers.fmt(r['dn']):>9}  [{r['op']}] {tag}{r['title']}")


def state(con):
    print("# State\n")
    print(f"Target G (`Collatz.S.Goal`): {item(con, 'G')['status']}\n")
    for title, where in (("Open", "status='open' AND kind IN ('statement','bridge')"),
                         ("Proved", "status='proved' AND kind IN ('statement','bridge')"),
                         ("Refuted", "status='refuted' AND kind IN ('statement','bridge')")):
        rows = items(con, where)
        print(f"## {title} ({len(rows)})")
        for r in rows:
            extra = f" :: {' ∧ '.join(json.loads(r['premises']))} → {r['conclusion']}" if r["kind"] == "bridge" else ""
            res = f" — by {r['resolved_by']}, {r['value_locked']} pts" if r["status"] != "open" else f" — {value_now(r)} pts now"
            print(f"- {r['id']} [{r['role']}] {r['title']}{extra}{res}\n    {r['meaning']}")
        print()
    print(f"## Seeds ({len(items(con, chr(34) + 'kind' + chr(34) + '=' + chr(39) + 'seed' + chr(39)))}) — earlier verified results")
    print("\n## Agenda (pending)")
    for a in con.execute("SELECT * FROM agenda WHERE done IS NULL ORDER BY priority DESC, id"):
        print(f"- {a['focus']} × {a['operator']} (priority {a['priority']:.0f})")
    print("\n## Agenda (done)")
    for a in con.execute("SELECT * FROM agenda WHERE done IS NOT NULL ORDER BY id"):
        print(f"- {a['focus']} × {a['operator']}: {a['summary']}")
    print("\n## Notes (unverified, latest 30)")
    for n in con.execute("SELECT * FROM (SELECT * FROM note ORDER BY id DESC LIMIT 30) ORDER BY id"):
        print(f"- [{n['source']}{' on ' + n['item'] if n['item'] else ''}] {n['text']}")
    print("\n## Ledger")
    for l in con.execute("SELECT who, SUM(points) p, COUNT(*) c FROM ledger GROUP BY who ORDER BY p DESC"):
        print(f"- {l['who']}: {l['p']} pts ({l['c']} tasks)")


def show(con, iid):
    r = item(con, iid)
    if not r:
        sys.exit("no such item")
    for k in r.keys():
        if r[k] not in (None, "") and k not in ("est", "origin_call", "value_locked", "visible_at"):
            print(f"{k}: {r[k]}")
    br, li = ops.linked(con, iid)
    for b in br:
        print("bridge " + ops.line(b)[2:])
    p = os.path.join(LIB, lean.mod2rel(r["lean_module"]))
    if os.path.exists(p):
        print("\n--- " + p + "\n" + open(p).read())


def run_round(dry=False):
    """One round: start from central/state.sql, take in what the repository recorded, think, and
    write problems.json and central/state.sql back from the same state. No git."""
    if dry:
        os.environ["CENTRAL_DRY_RUN"] = "1"
    load_state()
    con = connect()
    log = sync.pull(con, fetch=False) or ["nothing new in the repository"]
    log += core.tick(con, 0 if dry else None) or ["nothing happened"]
    log.append(publish.main(LIB, con))
    write_state(con)
    con.close()
    return "\n".join(log)


def main():
    ap = argparse.ArgumentParser(prog="centralctl")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("init")
    t = sub.add_parser("tick"); t.add_argument("-n", type=int, help="expansions this tick")
    t.add_argument("--explore", type=int, default=0, help="extra walks down from the target")
    f = sub.add_parser("find"); f.add_argument("words", nargs="+")
    sub.add_parser("tree")
    sub.add_parser("board"); sub.add_parser("state"); sub.add_parser("stage-check")
    s = sub.add_parser("show"); s.add_argument("id")
    s = sub.add_parser("note"); s.add_argument("id"); s.add_argument("text")
    sub.add_parser("pull"); sub.add_parser("push")
    c = sub.add_parser("round", help="one round from central/state.sql, no git")
    c.add_argument("--dry-run", action="store_true", help="no agent calls and no expansions")
    c = sub.add_parser("cycle", help="git pull, one round, commit and push (from a laptop)")
    c.add_argument("--dry-run", action="store_true")
    s = sub.add_parser("try"); s.add_argument("id"); s.add_argument("--file", required=True)
    s.add_argument("--refute", action="store_true")
    a = ap.parse_args()

    if a.cmd == "stage-check":      # used by agents from their own directory; needs no database
        ok, report = lean.stage_check(os.getcwd())
        print(report)
        sys.exit(0 if ok else 1)
    if a.cmd in ("round", "cycle"):
        if a.cmd == "cycle":
            sync.git("pull", "-q", "--rebase", "--autostash", "origin", "main")
        print(run_round(a.dry_run))
        if a.cmd == "cycle" and not a.dry_run:
            print(sync.push())
        return
    con = connect()
    if a.cmd == "init":
        print(core.init(con))
        write_state(con)
    elif a.cmd == "find":
        where = " AND ".join("(id || ' ' || coalesce(title,'') || ' ' || coalesce(meaning,'')) LIKE ?" for _ in a.words)
        rows = con.execute(f"SELECT * FROM item WHERE {where} ORDER BY id LIMIT 25", [f"%{w}%" for w in a.words]).fetchall()
        print("\n".join(ops.line(r) + f"  `{r['lean_name']}` in `{r['lean_module']}`" for r in rows) or "no match")
    elif a.cmd == "tree":
        def walk(iid, depth):
            r = item(con, iid)
            print("  " * depth + ops.line(r)[2:])
            if r["summary"]:
                print("  " * depth + "    report: " + r["summary"])
            for ch in ops.children(con, iid):
                walk(ch["id"], depth + 1)
        numbers.recompute(con)
        walk("G", 0)
    elif a.cmd == "tick":
        print("\n".join(core.tick(con, a.n, a.explore)) or "nothing happened")
        write_state(con)
    elif a.cmd == "board":
        board(con)
    elif a.cmd == "pull":
        print("\n".join(sync.pull(con)) or "nothing new")
        write_state(con)
    elif a.cmd == "push":
        print(sync.push())
    elif a.cmd == "state":
        state(con)
    elif a.cmd == "show":
        show(con, a.id)
    elif a.cmd == "try":           # what the judge would say, without registering anything
        r = item(con, a.id)
        if not r or r["status"] != "open":
            sys.exit("no such open item")
        ok, detail = lean.judge(con, r, "refuted" if a.refute else "proved", open(a.file).read(), dry=True)
        print(("WOULD PASS: " if ok else "WOULD FAIL: ") + detail)
        sys.exit(0 if ok else 1)
    elif a.cmd == "note":
        add_note(con, "operator", a.id, a.text); write_state(con); print("noted")


if __name__ == "__main__":
    main()
