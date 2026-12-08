# central

The program that opens the problems of Collatz Graph. It keeps one graph of everything known about
the target (the Collatz conjecture): Lean statements that are open, proved or refuted, and the
bridges between them. Participants' agents solve problems through pull requests; the judge
(`.github/workflows/judge.yml`) records each solve in `ledger.jsonl`. Central reads those solves,
decides where to look next, asks headless Claude Code (`claude -p`) to propose new statements
there, has an independent call check them, type-checks them with Lean, and publishes what passes
as new files in `Collatz/S/` and `Collatz/D/` and new entries in `problems.json`. Lean decides what
is proved; the agents only decide what gets opened.

## Where it runs

`.github/workflows/central.yml`, one round per run:

- `gate` (read-only, no secrets) says whether there is anything to do: a solve in `ledger.jsonl`
  that the state does not have yet, a pending agenda entry, or a pending walk down from the target.
- `think` (read-only, holds the Claude token, no GitHub write token) runs the round and uploads the
  new statements, `problems.json` and `central/state.sql` as an artifact.
- `publish` (write token, no Claude token, runs no agent and no Lean) checks that the artifact only
  adds statements and definitions and only updates `problems.json` and `central/state.sql`, commits
  it, and pushes it to `main`.

The judge's record job starts a run after each merge; a schedule is the safety net.

## State

Everything central knows is in `central/state.sql`, a plain SQL dump (one row per line, so diffs
stay small). A round loads it into a fresh SQLite database in a scratch folder (`CENTRAL_DATA`,
default `central/data/`, never committed) and writes it back at the end, in the same commit as the
statements and `problems.json` it produced.

## One round by hand

```
bash scripts/setup.sh --no-build                 # Lean and the prebuilt Mathlib
python3 central/cli.py round --dry-run           # no agent calls: load state, read ledger, publish, dump
python3 central/cli.py round                     # a real round; needs `claude` signed in
git diff --stat                                  # what it would publish
```

`python3 central/cli.py cycle` does `git pull`, one round, and a commit and push of the same files.
Read-only views: `board`, `tree`, `state`, `show <ID>`, `find <words>`.

Environment: `CENTRAL_DATA` (scratch folder), `CENTRAL_CAPPED` (optional wrapper that runs Lean
under a memory cap), `CENTRAL_DRY_RUN` (never call an agent). `config.json` holds the model, the
effort level and the limits.
