#!/usr/bin/env python3
"""Build the public page: python3 tools/site.py <out-dir>. Reads problems.json and ledger.jsonl."""
import json, os, re, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cg

HERE = os.path.dirname(os.path.abspath(__file__))


def lean(p):
    """The Lean definition, without imports and comments."""
    src = re.sub(r"/-.*?-/\s*", "", cg.statement(p), flags=re.S)
    m = re.search(r"^def .*?(?=^end )", src, flags=re.S | re.M)
    return (m.group(0) if m else src).strip()


def snapshot():
    ko = json.load(open(os.path.join(HERE, "titles_ko.json")))
    done, entries = cg.solved(), cg.ledger()
    nodes = []
    for p in cg.problems().values():
        e = done.get(p["id"])
        nodes.append({
            "id": p["id"], "kind": p["kind"], "role": p["role"], "title": p["title"], "text": p["text"],
            "ko": ko.get(p["id"]), "parent": p["parent"], "premises": p["premises"], "conclusion": p["conclusion"],
            "status": e["result"] if e else "open", "opened": cg.epoch(p["opened_at"]),
            "resolved": cg.epoch(e["received_at"]) if e else None, "by": e["by"] if e else None,
            "pr": e.get("pr") if e else None, "won": e["points"] if e else None, "lean": lean(p),
        })
    people = {}
    for e in entries:
        if e.get("pr"):
            w = people.setdefault(e["by"], {"who": e["by"], "pts": 0, "n": 0})
            w["pts"] += e["points"]; w["n"] += 1
    return {"now": time.time(), "repo": cg.REPO, "nodes": nodes,
            "people": sorted(people.values(), key=lambda w: -w["pts"])}


def main(out):
    os.makedirs(out, exist_ok=True)
    data = json.dumps(snapshot(), ensure_ascii=False).replace("</", "<\\/")
    page = open(os.path.join(HERE, "site_template.html")).read().replace("/*DATA*/", data)
    with open(os.path.join(out, "index.html"), "w") as f:
        f.write(page)
    print(os.path.join(out, "index.html"))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "site")
