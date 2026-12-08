"""The loop: results come in -> the graph changes -> central opens new work.

  tick():  judge submissions -> derive what follows through proved bridges -> recompute the numbers
           -> for each new result, ask what it makes possible (consequence)
           -> walk down from the target, one steering call per level, to the place most worth
              expanding, and expand it.

Central is not one agent. Every call sees one place of the graph and its surroundings: steering
calls read reports and numbers and decide where effort goes; working calls propose new items there;
checking calls gate them. Lean alone decides what is resolved."""
import glob, json, os, re, shutil
import agent, lean, numbers, ops
from db import CFG, DATA, add_event, add_note, item, items, lit, meta_get, meta_set, next_id, now, value_now


# ---------------------------------------------------------------- setup
def init(con):
    """Create the target and import the earlier verified results as seeds."""
    if item(con, "G"):
        return "already initialised"
    t = now()
    con.execute("INSERT INTO item(id,kind,title,meaning,lean_module,lean_name,status,opened_at) VALUES"
                "('G','goal','Collatz conjecture','Every positive integer reaches 1 under the Collatz map.',"
                "'Collatz.Goal','Collatz.S.Goal','open',?)", (t,))
    lean.freeze(con, "Collatz/Goal.lean")
    n = 0
    seed = os.environ.get("CENTRAL_SEED_PROJECT", "")   # the earlier project the seeds came from (first start only)
    for path in sorted(glob.glob(os.path.join(seed, "CollatzTest/Loop/Tasks/T*.lean"))) if seed else []:
        tid = os.path.basename(path)[:-5]
        sol = os.path.join(seed, f"CollatzTest/Loop/Sol/{tid}.lean")
        if not os.path.exists(sol) or f"{tid}_proved" not in open(sol).read():
            continue
        doc = re.search(r"/--(.*?)-/", open(path).read(), re.S)
        text = " ".join(doc.group(1).split()) if doc else tid
        n += 1
        con.execute("INSERT INTO item(id,kind,role,title,meaning,lean_module,lean_name,status,opened_at,"
                    "resolved_at,resolved_by,proof_module,proof_name,known) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,1)",
                    (f"K{n:03d}", "seed", "seed", text[:160], text, f"CollatzTest.Loop.Tasks.{tid}",
                     f"Collatz.Loop.{tid}_statement", "proved", t, t, "seed",
                     f"CollatzTest.Loop.Sol.{tid}", f"Collatz.Loop.{tid}_proved"))
    add_event(con, "seed", "G")
    con.commit()
    return f"initialised: target G and {n} seed results"


# ---------------------------------------------------------------- resolving
def resolve(con, row, direction, who, text, points):
    """Ask the judge; on success record the resolution, issue points, emit an event."""
    ok, detail = lean.judge(con, row, direction, text)
    if not ok:
        return False, detail
    t = now()
    con.execute("UPDATE item SET status=?, resolved_at=?, resolved_by=?, proof_module=?, proof_name=?,"
                " value_locked=? WHERE id=?",
                (direction, t, who, f"Collatz.P.{row['id']}", detail, points, row["id"]))
    if who != "central" and points > 0:
        con.execute("INSERT INTO ledger(ts,who,points,item,reason) VALUES(?,?,?,?,?)",
                    (t, who, points, row["id"], direction))
    add_event(con, "resolved", row["id"], {"direction": direction, "by": who})
    con.commit()
    return True, detail


def process_submissions(con):
    done = []
    for s in con.execute("SELECT * FROM submission WHERE status='pending' ORDER BY ts").fetchall():
        row = item(con, s["item"])
        if row is None or row["status"] != "open":
            status, detail = "late", "item is not open"
        else:
            ok, detail = resolve(con, row, s["direction"], s["who"], open(s["path"]).read(),
                                 value_now(row, s["ts"]))  # value is locked at registration time
            status = "accepted" if ok else "rejected"
        con.execute("UPDATE submission SET status=?, detail=?, judged_at=? WHERE id=?",
                    (status, detail[:4000], now(), s["id"]))
        con.commit()
        done.append((s["id"], s["item"], status))
    return done


def _truth(r):
    return {"proved": True, "refuted": False}.get(r["status"])


def propagate(con):
    """Mechanical consequences of proved bridges. If all premises hold, the conclusion follows; if the
    conclusion fails and all premises but one hold, that premise fails. The proof term is generated
    here and goes through the same judge as any submission."""
    done, tried = [], set(json.loads((con.execute("SELECT v FROM meta WHERE k='prop_failed'").fetchone() or ['[]'])[0]))
    changed = True
    while changed:
        changed = False
        for b in items(con, "kind='bridge' AND status='proved'"):
            prem = [lit(x) for x in json.loads(b["premises"])]
            cid, csign = lit(b["conclusion"])
            rows = {i: item(con, i) for i, _ in prem + [(cid, csign)]}
            val = lambda i, s: None if _truth(rows[i]) is None else (_truth(rows[i]) == s)
            pv, cv = [val(i, s) for i, s in prem], val(cid, csign)
            target = None
            if all(v is True for v in pv) and cv is None:
                target, direction = cid, ("proved" if csign else "refuted")
                term = " ".join([b["proof_name"]] + [rows[i]["proof_name"] for i, _ in prem])
            elif cv is False and pv.count(None) == 1 and all(v is not False for v in pv):
                j = pv.index(None)
                jid, jsign = prem[j]
                args = " ".join("h" if k == j else rows[i]["proof_name"] for k, (i, _) in enumerate(prem))
                inner = f"({b['proof_name']} {args})"
                contra = f"{rows[cid]['proof_name']} {inner}" if csign else f"{inner} {rows[cid]['proof_name']}"
                target, direction = jid, ("refuted" if jsign else "proved")
                term = f"fun h => {contra}" if jsign else f"Classical.byContradiction (fun h => {contra})"
            if not target or f"{b['id']}>{target}" in tried:
                continue
            r = rows[target]
            typ = r["lean_name"] if direction == "proved" else f"¬ {r['lean_name']}"
            mods = sorted({b["proof_module"], r["lean_module"]} | {rows[i]["proof_module"] for i in rows
                                                                    if rows[i]["status"] != "open"})
            text = "".join(f"import {m}\n" for m in mods) + (
                f"\n/-- Follows mechanically from bridge {b['id']}. -/\n"
                f"theorem Collatz.P.{target}{'' if direction == 'proved' else '_not'} : {typ} :=\n  {term}\n")
            ok, detail = resolve(con, r, direction, "central", text, 0)
            if ok:
                done.append((target, direction, b["id"]))
                changed = True
            else:
                tried.add(f"{b['id']}>{target}")
                add_note(con, "central", target, f"propagation through {b['id']} failed the judge: {detail[:300]}")
                con.execute("INSERT OR REPLACE INTO meta(k,v) VALUES('prop_failed',?)", (json.dumps(sorted(tried)),))
                con.commit()
    return done


# ---------------------------------------------------------------- deciding where to go
def _push(con, focus, op, ev=None, priority=50):
    if con.execute("SELECT 1 FROM agenda WHERE focus=? AND operator=? AND done IS NULL", (focus, op)).fetchone():
        return None
    cur = con.execute("INSERT INTO agenda(focus,operator,event,priority,created) VALUES(?,?,?,?,?)",
                      (focus, op, ev, priority, now()))
    con.commit()
    return cur.lastrowid


def schedule(con):
    """New results raise two things: for each resolved statement, the question of what it makes
    possible, asked at the result itself (a bridge only connects, so it raises no such question);
    and, once per batch of results, one walk down from the target, since the numbers changed."""
    events = con.execute("SELECT * FROM event WHERE handled_at IS NULL ORDER BY id").fetchall()
    for e in events:
        r = item(con, e["item"]) if e["item"] else None
        if e["type"] == "resolved" and r is not None and r["kind"] == "statement":
            _push(con, e["item"], "consequence", e["id"], 100)
        con.execute("UPDATE event SET handled_at=? WHERE id=?", (now(), e["id"]))
    if events:
        meta_set(con, "explore_credit", int(meta_get(con, "explore_credit", 0)) + 1)
    con.commit()


def room(con):
    """How many more tasks may be opened. No limit unless `max_open` is set to a positive number."""
    return (CFG["max_open"] - open_count(con)) if CFG.get("max_open") else 10 ** 9


def open_count(con):
    return con.execute("SELECT COUNT(*) FROM item WHERE status='open' AND kind IN ('statement','bridge')").fetchone()[0]


def steer(con, node):
    """One steering call standing at `node`. It rewrites the report of that place, records its
    intuition about it, and says where to go. Returns the decision dict or None."""
    cid, d = _new_call(con, "steer", node["id"], "", CFG["model"])
    prompt = ops.steer_prompt(con, node)
    open(os.path.join(d, "prompt.md"), "w").write(prompt)
    res = agent.call(prompt, d, CFG["model"])
    out = _load(os.path.join(d, "steer.json"))
    _finish_call(con, cid, res, 0, 0, None if out else "no steer.json")
    if not out:
        return None
    if isinstance(out.get("summary"), str):
        con.execute("UPDATE item SET summary=?, summary_at=? WHERE id=?", (out["summary"][:900], now(), node["id"]))
    if isinstance(out.get("own"), dict):
        con.execute("UPDATE item SET own=? WHERE id=?", (json.dumps(out["own"]), node["id"]))
    con.commit()
    numbers.recompute(con)
    dec = out.get("decision") or {}
    dec["_call"] = cid
    return dec


def descend(con, max_depth=6):
    """Walk down from the target. At each level a steering call that sees only that place decides:
    expand here, expand one of the items below, go one level down, or wait. Returns (item, operator)."""
    node, trail = item(con, "G"), []
    for _ in range(max_depth):
        dec = steer(con, node)
        if not dec:
            return None, f"steering at {node['id']} produced nothing"
        act = dec.get("action")
        below = {c["id"]: c for c in ops.children(con, node["id"])}
        trail.append(f"{node['id']}:{act}")
        if act == "descend" and dec.get("child") in below and ops.children(con, dec["child"]):
            node = below[dec["child"]]
            continue
        if act == "expand":
            tgt = node if dec.get("target") in (None, node["id"]) else below.get(dec.get("target"))
            op = dec.get("operator")
            allowed = ops.ON_OPEN if tgt is not None and tgt["status"] == "open" else ops.ON_RESOLVED
            if tgt is not None and op in allowed:
                add_note(con, f"steer {dec['_call']}", tgt["id"], f"chose {op} here: {str(dec.get('reason'))[:400]}")
                con.commit()
                return (tgt, op), " > ".join(trail)
            return None, f"steering at {node['id']} gave an invalid expansion ({dec.get('target')}, {op})"
        add_note(con, f"steer {dec['_call']}", node["id"], f"wait: {str(dec.get('reason'))[:400]}")
        con.commit()
        return None, " > ".join(trail) + f" ({str(dec.get('reason'))[:160]})"
    return None, "too deep"


# ---------------------------------------------------------------- expanding
def _new_call(con, kind, focus, operator, model):
    cur = con.execute("INSERT INTO call(ts,kind,focus,operator,model) VALUES(?,?,?,?,?)",
                      (now(), kind, focus, operator, model))
    con.commit()
    rel = os.path.join("calls", f"{cur.lastrowid:05d}_{kind}_{focus}_{operator}")   # relative to the data folder
    d = os.path.join(DATA, rel)
    os.makedirs(d, exist_ok=True)
    con.execute("UPDATE call SET dir=? WHERE id=?", (rel, cur.lastrowid))
    con.commit()
    return cur.lastrowid, d


def _finish_call(con, cid, res, proposed=0, opened=0, error=None):
    con.execute("UPDATE call SET seconds=?, cost=?, proposed=?, opened=?, error=? WHERE id=?",
                (res.get("seconds"), res.get("cost"), proposed, opened, error or res.get("error"), cid))
    con.commit()


def _load(path):
    try:
        return json.load(open(path))
    except Exception:
        return None


def expand(con, a):
    """One agenda entry: call the proposer, re-check its Lean ourselves, call the independent checker,
    open what survives. Returns a one-line summary."""
    focus = item(con, a["focus"])
    con.execute("UPDATE agenda SET started=? WHERE id=?", (now(), a["id"]))
    con.commit()                                  # never hold the database across an agent call
    cid, d = _new_call(con, "expand", focus["id"], a["operator"], CFG["model"])
    prompt = ops.expand_prompt(con, focus, a["operator"])
    open(os.path.join(d, "prompt.md"), "w").write(prompt)
    con.commit()
    res = agent.call(prompt, d, CFG["model"])
    acts = _load(os.path.join(d, "actions.json"))

    def finish(summary, proposed=0, opened=0, error=None):
        _finish_call(con, cid, res, proposed, opened, error)
        con.execute("UPDATE agenda SET done=?, call=?, summary=? WHERE id=?", (now(), cid, summary, a["id"]))
        con.commit()
        return summary

    if acts is None:
        return finish("no actions.json produced", error=res.get("error") or "no actions.json")
    for n in acts.get("notes", []) or []:
        add_note(con, f"call {cid} ({a['operator']})", focus["id"], str(n)[:1500])
    stmts = [s for s in acts.get("statements", []) or [] if re.fullmatch(r"[A-Za-z0-9]+", str(s.get("key", "")))]
    stmts = stmts[:CFG["max_actions_per_call"]]
    bridges = acts.get("bridges", []) or []
    if not stmts and not bridges:
        return finish("proposed nothing (see notes)")
    if stmts:
        ok, report = lean.stage_check(d)
        if not ok:
            add_note(con, "central", focus["id"], f"call {cid}: staged Lean did not type-check; nothing opened")
            return finish("staged Lean failed type-check", len(stmts), 0, report[-1500:])

    # Independent gate. No points depend on it; it only decides what is opened.
    kid, kd = _new_call(con, "check", focus["id"], a["operator"], CFG["check_model"])
    cprompt = ops.check_prompt(con, d, {"statements": stmts, "bridges": bridges}, focus)
    open(os.path.join(kd, "prompt.md"), "w").write(cprompt)
    cres = agent.call(cprompt, kd, CFG["check_model"])
    ver = _load(os.path.join(kd, "verdicts.json"))
    _finish_call(con, kid, cres, len(stmts) + len(bridges), 0, None if ver else "no verdicts.json")
    if ver is None:
        return finish("checker produced no verdicts; nothing opened", len(stmts) + len(bridges))
    verdict = {str(v.get("key")): v for v in ver.get("verdicts", [])}

    space = room(con)
    keymap, accepted, rejected = {}, [], []
    for s in stmts:
        v = verdict.get(s["key"], {})
        if v.get("verdict") != "ok":
            rejected.append(f"{s['key']}:{v.get('reason') or 'unchecked'}")
            add_note(con, f"check {kid}", focus["id"], f"rejected proposal '{s.get('title')}': {v.get('reason')} — {v.get('comment','')}"[:800])
            continue
        if len(accepted) >= space:
            rejected.append(f"{s['key']}:board full")
            continue
        accepted.append((s, v))
    for s, v in accepted:   # ids are assigned in order; next_id reads the table, so insert placeholders late
        keymap[f"X_{s['key']}"] = None
    base = int(next_id(con)[1:])
    for k, key in enumerate(keymap):
        keymap[key] = f"S{base + k:04d}"
    opened = []
    if accepted:
        ok, detail = lean.materialise(con, d, keymap)
        if not ok:
            return finish("could not materialise accepted statements", len(stmts), 0, str(detail)[-1500:])
        for s, v in accepted:
            sid = keymap[f"X_{s['key']}"]
            con.execute("INSERT INTO item(id,kind,role,title,meaning,lean_module,lean_name,status,opened_at,"
                        "origin_call,focus,known,source,wall_suspect,why,if_true,if_false,est,op) VALUES"
                        "(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                        (sid, "statement", s.get("role"), s.get("title"), s.get("meaning"), f"Collatz.S.{sid}",
                         f"Collatz.S.{sid}", "open", now(), cid, focus["id"], int(bool(v.get("known"))),
                         v.get("source") or s.get("source"), int(bool(v.get("wall_suspect"))), s.get("why"),
                         s.get("if_true"), s.get("if_false"),
                         json.dumps({"proposer": {k: s.get(k) for k in ("p_true", "effort_min", "p_neither")},
                                     "checker": {k: v.get(k) for k in ("p_true", "effort_min", "p_neither")}}),
                         a["operator"]))
            opened.append(sid)
        con.commit()

    names = {r["id"]: (r["lean_module"], r["lean_name"]) for r in items(con)}
    for b in bridges:
        v = verdict.get(str(b.get("key")), {})
        lits = [str(x) for x in (b.get("premises") or [])] + [str(b.get("conclusion"))]
        lits = [("not:" if l.startswith("not:") else "") + keymap.get(l[4:] if l.startswith("not:") else l,
                                                                   l[4:] if l.startswith("not:") else l) for l in lits]
        if v.get("verdict") != "ok" or len(lits) < 2 or any(lit(l)[0] not in names for l in lits) \
                or room(con) <= 0:
            rejected.append(f"{b.get('key')}:{v.get('reason') or 'unresolvable literal or board full'}")
            continue
        sid = next_id(con)
        ok, detail = lean.write_bridge(con, sid, b.get("title", ""), lits[:-1], lits[-1], names)
        if not ok:
            rejected.append(f"{b.get('key')}:bridge did not type-check")
            continue
        con.execute("INSERT INTO item(id,kind,role,title,meaning,lean_module,lean_name,status,opened_at,"
                    "origin_call,focus,why,est,premises,conclusion,op) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                    (sid, "bridge", "bridge", b.get("title"), f"{' and '.join(lits[:-1])} implies {lits[-1]}",
                     f"Collatz.S.{sid}", f"Collatz.S.{sid}", "open", now(), cid, focus["id"], b.get("why"),
                     json.dumps({"proposer": {k: b.get(k) for k in ("p_true", "effort_min", "p_neither")},
                                 "checker": {k: v.get(k) for k in ("p_true", "effort_min", "p_neither")}}),
                     json.dumps(lits[:-1]), lits[-1], a["operator"]))
        names[sid] = (f"Collatz.S.{sid}", f"Collatz.S.{sid}")
        opened.append(sid)
        con.commit()
    summary = f"opened {', '.join(opened) or 'nothing'}" + (f"; not opened: {', '.join(rejected)}" if rejected else "")
    return finish(summary, len(stmts) + len(bridges), len(opened))


def tick(con, expansions=None, explore=0):
    """One turn of the loop. Returns a log of what happened."""
    log = []
    log += [f"submission {i} on {it}: {st}" for i, it, st in process_submissions(con)]
    log += [f"followed: {t} {d} via {b}" for t, d, b in propagate(con)]
    numbers.recompute(con)
    schedule(con)
    if explore:
        meta_set(con, "explore_credit", int(meta_get(con, "explore_credit", 0)) + explore)
        con.commit()
    for _ in range(CFG["expansions_per_tick"] if expansions is None else expansions):
        a = con.execute("SELECT * FROM agenda WHERE done IS NULL ORDER BY priority DESC, id LIMIT 1").fetchone()
        if not a:
            credit = int(meta_get(con, "explore_credit", 0))
            if credit <= 0 or room(con) <= 0:
                break
            meta_set(con, "explore_credit", credit - 1)
            con.commit()
            target, trail = descend(con)
            log.append(f"steering: {trail}")
            if not target:
                continue
            aid = _push(con, target[0]["id"], target[1], None, 50)
            a = con.execute("SELECT * FROM agenda WHERE id=?", (aid,)).fetchone() if aid else None
            if not a:
                continue
        log.append(f"{a['focus']} × {a['operator']}: " + expand(con, a))
        numbers.recompute(con)
    log += [f"followed: {t} {d} via {b}" for t, d, b in propagate(con)]
    numbers.recompute(con)
    return log
