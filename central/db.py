"""State store for the central model: one SQLite file. Everything central knows lives here
(plus the Lean files in the library). Agents have no memory; this is the memory.

Between rounds the state is kept in the repository as a text dump, `central/state.sql`. A round
loads it into a fresh database under the data folder and writes it back at the end."""
import json, os, sqlite3, time

HERE = os.path.dirname(os.path.abspath(__file__))
CFG = json.load(open(os.path.join(HERE, "config.json")))
# The Lean library is this repository unless CENTRAL_LIBRARY points elsewhere.
LIB = os.path.abspath(os.environ.get("CENTRAL_LIBRARY") or os.path.join(HERE, ".."))
# Scratch space: the working database and one folder per agent call. Never committed.
DATA = os.path.abspath(os.environ.get("CENTRAL_DATA") or os.path.join(HERE, "data"))
DBPATH = os.path.join(DATA, "central.db")
STATE = os.path.join(HERE, "state.sql")

SCHEMA = """
CREATE TABLE IF NOT EXISTS item(
  id TEXT PRIMARY KEY,            -- G, S0001.., K001.. (seeds)
  kind TEXT,                      -- goal | statement | bridge | seed
  role TEXT,                      -- operator role that produced it (hypothesis, translation, ...)
  title TEXT, meaning TEXT,
  lean_module TEXT, lean_name TEXT,
  status TEXT,                    -- open | proved | refuted
  opened_at REAL, resolved_at REAL, resolved_by TEXT,
  proof_module TEXT, proof_name TEXT,
  value_locked INTEGER, visible_at REAL,
  origin_call INTEGER, focus TEXT,
  known INTEGER, source TEXT, wall_suspect INTEGER,
  why TEXT, if_true TEXT, if_false TEXT,
  est TEXT,                       -- json: {"proposer": {...}, "checker": {...}}
  premises TEXT, conclusion TEXT  -- bridges: json list of literals / one literal ("S0003" or "not:G")
);
CREATE TABLE IF NOT EXISTS event(
  id INTEGER PRIMARY KEY, ts REAL, type TEXT, item TEXT, data TEXT, handled_at REAL);
CREATE TABLE IF NOT EXISTS agenda(
  id INTEGER PRIMARY KEY, focus TEXT, operator TEXT, event INTEGER, priority REAL,
  created REAL, started REAL, done REAL, call INTEGER, summary TEXT);
CREATE TABLE IF NOT EXISTS call(
  id INTEGER PRIMARY KEY, ts REAL, kind TEXT, focus TEXT, operator TEXT, model TEXT,
  seconds REAL, cost REAL, proposed INTEGER, opened INTEGER, dir TEXT, error TEXT);
CREATE TABLE IF NOT EXISTS submission(
  id INTEGER PRIMARY KEY, ts REAL, item TEXT, who TEXT, direction TEXT, path TEXT,
  status TEXT, detail TEXT, judged_at REAL);
CREATE TABLE IF NOT EXISTS ledger(
  id INTEGER PRIMARY KEY, ts REAL, who TEXT, points INTEGER, item TEXT, reason TEXT);
CREATE TABLE IF NOT EXISTS note(
  id INTEGER PRIMARY KEY, ts REAL, source TEXT, item TEXT, text TEXT);
CREATE TABLE IF NOT EXISTS frozen(path TEXT PRIMARY KEY, sha TEXT);
CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);
"""

MIGRATIONS = ["ALTER TABLE item ADD COLUMN op TEXT",          # action that produced the item
              "ALTER TABLE item ADD COLUMN own TEXT",         # json {p_true, effort_min, p_neither}: latest intuition
              "ALTER TABLE item ADD COLUMN pn REAL",          # effort to a proof (minutes), after combining
              "ALTER TABLE item ADD COLUMN dn REAL",          # effort to a refutation
              "ALTER TABLE item ADD COLUMN pn_via TEXT", "ALTER TABLE item ADD COLUMN dn_via TEXT",
              "ALTER TABLE item ADD COLUMN summary TEXT",     # short report of what lies below this item
              "ALTER TABLE item ADD COLUMN summary_at REAL"]


def _sql(v):
    """One value as an SQL literal. Floats use Python's shortest round-trip form, so the dump does
    not depend on the SQLite version."""
    if v is None:
        return "NULL"
    if isinstance(v, bool) or isinstance(v, int):
        return str(int(v))
    if isinstance(v, float):
        return repr(v) if v == v and v not in (float("inf"), float("-inf")) else "NULL"
    if isinstance(v, str):
        return "'" + v.replace("'", "''") + "'"
    raise TypeError(f"cannot dump {type(v).__name__}")


def dump(con):
    """The whole state as SQL text: tables by name, rows by rowid, one INSERT per row."""
    out = ["BEGIN TRANSACTION;"]
    tables = con.execute("SELECT name, sql FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%' "
                         "ORDER BY name").fetchall()
    for name, sql in tables:
        out.append(sql.strip() + ";")
        for row in con.execute(f'SELECT * FROM "{name}" ORDER BY rowid'):
            out.append(f'INSERT INTO "{name}" VALUES(' + ",".join(_sql(v) for v in tuple(row)) + ");")
    out.append("COMMIT;")
    return "\n".join(out) + "\n"


def write_state(con, path=STATE):
    con.commit()
    text = dump(con)
    with open(path + ".tmp", "w") as f:
        f.write(text)
    os.replace(path + ".tmp", path)


def load_state(path=STATE, dbpath=None):
    """Start a fresh working database from the dump. Returns its path."""
    dbpath = dbpath or DBPATH
    os.makedirs(os.path.dirname(dbpath), exist_ok=True)
    for suffix in ("", "-wal", "-shm"):
        if os.path.exists(dbpath + suffix):
            os.remove(dbpath + suffix)
    con = sqlite3.connect(dbpath)
    con.executescript(open(path).read())
    con.close()
    return dbpath


def connect():
    """The working database; built from central/state.sql the first time it is needed."""
    os.makedirs(DATA, exist_ok=True)
    if not os.path.exists(DBPATH) and os.path.exists(STATE):
        load_state()
    con = sqlite3.connect(DBPATH, timeout=60)
    con.row_factory = sqlite3.Row
    con.execute("PRAGMA journal_mode=WAL")      # readers (find, show, try) never wait for a running tick
    con.executescript(SCHEMA)
    have = {r[1] for r in con.execute("PRAGMA table_info(item)")}
    for m in MIGRATIONS:
        if m.split()[-2] not in have:
            con.execute(m)
    if con.execute("SELECT 1 FROM item WHERE op IS NULL AND origin_call IS NOT NULL LIMIT 1").fetchone():
        con.execute("UPDATE item SET op=(SELECT operator FROM call WHERE call.id=item.origin_call) "
                    "WHERE op IS NULL AND origin_call IS NOT NULL")
    con.commit()
    return con


def meta_get(con, k, default=None):
    r = con.execute("SELECT v FROM meta WHERE k=?", (k,)).fetchone()
    return r[0] if r else default


def meta_set(con, k, v):
    con.execute("INSERT OR REPLACE INTO meta(k,v) VALUES(?,?)", (k, str(v)))

def now():
    return time.time()

def item(con, iid):
    return con.execute("SELECT * FROM item WHERE id=?", (iid,)).fetchone()

def items(con, where="1", args=()):
    return con.execute(f"SELECT * FROM item WHERE {where} ORDER BY id", args).fetchall()

def add_event(con, typ, iid=None, data=None):
    con.execute("INSERT INTO event(ts,type,item,data) VALUES(?,?,?,?)",
                (now(), typ, iid, json.dumps(data or {})))

def add_note(con, source, iid, text):
    con.execute("INSERT INTO note(ts,source,item,text) VALUES(?,?,?,?)", (now(), source, iid, text))

def next_id(con, prefix="S"):
    row = con.execute("SELECT id FROM item WHERE id LIKE ? ORDER BY id DESC LIMIT 1",
                      (prefix + "%",)).fetchone()
    n = int(row["id"][len(prefix):]) + 1 if row else 1
    return f"{prefix}{n:04d}"

def value_now(row, t=None):
    """Points a task is worth right now: grows with the time it has stayed open."""
    if row["status"] != "open":
        return row["value_locked"] or 0
    t = t or now()
    return CFG["points_start"] + int((t - row["opened_at"]) / 60 / CFG["points_per_minutes"])

def lit(s):
    """'not:S0003' -> ('S0003', False); 'S0003' -> ('S0003', True)."""
    return (s[4:], False) if s.startswith("not:") else (s, True)
