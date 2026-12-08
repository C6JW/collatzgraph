"""Write the public files of the repository from the central state: statements, definitions and
problems.json. Existing entries keep their `opened_at`; a problem's clock starts when it is published."""
import json, os, sys, time, datetime
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from db import LIB, connect, items

def iso(t): return datetime.datetime.fromtimestamp(t, datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

def main(repo=LIB, con=None):
    con = con or connect()
    path = os.path.join(repo, "problems.json")
    old = {p["id"]: p for p in json.load(open(path))} if os.path.exists(path) else {}
    now, out = time.time(), []
    for r in items(con, "kind != 'seed'"):
        out.append({
            "id": r["id"], "kind": r["kind"], "role": r["role"], "title": r["title"],
            "text": "" if r["kind"] == "bridge" else (r["meaning"] or ""),
            "module": r["lean_module"], "name": r["lean_name"], "parent": r["focus"],
            "premises": json.loads(r["premises"]) if r["premises"] else [], "conclusion": r["conclusion"],
            "opened_at": old.get(r["id"], {}).get("opened_at") or iso(now),
        })
    with open(path, "w") as f:
        f.write("[\n" + ",\n".join(json.dumps(p, ensure_ascii=False) for p in out) + "\n]\n")
    return f"{len(out)} problems, {len(out) - len(old)} new"

if __name__ == "__main__":
    print(main(sys.argv[1] if len(sys.argv) > 1 else LIB))
