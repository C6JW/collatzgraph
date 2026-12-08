"""The numbers written on every place in the graph.

Each open item carries two efforts, in minutes: to a proof (pn) and to a refutation (dn), plus a
chance that neither will ever come. They start from the agents' intuition (own estimate) and from
the time the item has already stayed open, and are combined along bridges where bridges exist:
everything a route needs is added, and of several routes the cheapest counts. Items without bridges
keep their own numbers; what they mean for the items above them is judged by the steering calls."""
import json
from db import items, lit, now

INF = 1e12
DEFAULT = {"p_true": 0.5, "effort_min": 10000.0, "p_neither": 0.02}


def own(r):
    """Latest intuition about one item: the steering call's if there is one, else the average of
    the proposer's and the checker's."""
    if r["own"]:
        try:
            o = json.loads(r["own"])
            return {k: float(o.get(k, DEFAULT[k]) if o.get(k) is not None else DEFAULT[k]) for k in DEFAULT}
        except Exception:
            pass
    out = dict(DEFAULT)
    try:
        est = json.loads(r["est"] or "{}")
    except Exception:
        est = {}
    for k in DEFAULT:
        v = [float(e[k]) for e in est.values() if isinstance(e, dict) and isinstance(e.get(k), (int, float))]
        if v:
            out[k] = sum(v) / len(v)
    return out


def own_numbers(r, t=None):
    if r["status"] == "proved":
        return 0.0, INF
    if r["status"] == "refuted":
        return INF, 0.0
    o = own(r)
    if r["kind"] == "goal" and not r["own"]:
        return INF, INF                          # no intuition recorded yet: only routes count
    p = min(max(o["p_true"], 0.01), 0.99)
    q = min(max(o["p_neither"], 0.0), 0.95)
    spent = ((t or now()) - r["opened_at"]) / 60
    e = max(o["effort_min"], spent, 1.0)        # time already spent without a result raises the estimate
    return e / (p * (1 - q)), e / ((1 - p) * (1 - q))


def recompute(con):
    """Recompute pn/dn for every item and remember which route gives each minimum."""
    rows = {r["id"]: r for r in items(con)}
    pn, dn, pv, dv = {}, {}, {}, {}
    for i, r in rows.items():
        pn[i], dn[i] = own_numbers(r)
        pv[i] = dv[i] = "own"
    bridges = [(b["id"], [lit(x) for x in json.loads(b["premises"])], lit(b["conclusion"]))
               for b in rows.values() if b["kind"] == "bridge" and b["status"] != "refuted"]
    cost = lambda i, sign: pn[i] if sign else dn[i]          # effort to make a literal true
    for _ in range(12):
        changed = False
        for bid, prem, (c, cs) in bridges:
            if any(i not in rows for i, _ in prem + [(c, cs)]):
                continue
            base = pn[bid] + sum(cost(i, s) for i, s in prem)
            tgt, via = (pn, pv) if cs else (dn, dv)           # premises true -> conclusion literal true
            if rows[c]["status"] == "open" and base < tgt[c] - 1e-6:
                tgt[c], via[c], changed = base, bid, True
            for k, (j, js) in enumerate(prem):                # conclusion false -> one premise false
                rest = sum(cost(i, s) for m, (i, s) in enumerate(prem) if m != k)
                alt = pn[bid] + cost(c, not cs) + rest
                tgt, via = (dn, dv) if js else (pn, pv)
                if rows[j]["status"] == "open" and alt < tgt[j] - 1e-6:
                    tgt[j], via[j], changed = alt, bid, True
        if not changed:
            break
    for i in rows:
        con.execute("UPDATE item SET pn=?, dn=?, pn_via=?, dn_via=? WHERE id=?",
                    (min(pn[i], INF), min(dn[i], INF), pv[i], dv[i], i))
    con.commit()


def on_route(con, root="G"):
    """Items lying on the cheapest route to a proof of the root and to a refutation of it."""
    rows = {r["id"]: r for r in items(con)}
    out = {"proof": set(), "refute": set()}

    def walk(i, want_true, bag, depth=0):
        if i not in rows or i in bag or depth > 30:
            return
        bag.add(i)
        via = rows[i]["pn_via"] if want_true else rows[i]["dn_via"]
        b = rows.get(via)
        if not b or b["kind"] != "bridge":
            return
        bag.add(b["id"])
        prem, (c, cs) = [lit(x) for x in json.loads(b["premises"])], lit(b["conclusion"])
        if c == i and cs == want_true:
            for j, s in prem:
                walk(j, s, bag, depth + 1)
        else:
            walk(c, not cs, bag, depth + 1)
            for j, s in prem:
                if j != i:
                    walk(j, s, bag, depth + 1)
    walk(root, True, out["proof"])
    walk(root, False, out["refute"])
    return out


def fmt(x):
    if x is None:
        return "?"
    if x >= INF:
        return "—"
    if x == 0:
        return "done"
    return f"{x:,.0f}" if x < 1e6 else f"{x:.1e}"
