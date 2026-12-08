"""Operators: the kinds of move central can make from a focus item, and the prompts that turn
one (focus, operator) pair into a single agent call. The loop decides WHICH pair to run; the
agent only supplies what an algorithm cannot: inventing the neighbouring statements and judging
them by intuition."""
import json, os
from db import CFG, HERE, LIB, items, item, lit, now
import numbers
from agent import CTL


OPERATORS = {
"hypothesis": """Make a HYPOTHESIS about the focus: a guess about what governs it — a mechanism, an invariant,
a regularity, an obstruction — whose truth you do NOT know. A known theorem is not a hypothesis, and
neither is a statement you are already nearly sure of, nor the focus restated: a hypothesis is
something worth finding out, and it may turn out either way. Do not decide in advance which way it
should go. For each one say what follows for the focus if it turns out true and what follows if it
turns out false, and give the bridges that make those consequences checkable (bridges may use
negated literals, e.g. premises ["X_h1"] → conclusion "G", or ["not:X_h1"] → "X_p1"). Both
outcomes count as progress. If you can find no hypothesis with a real idea behind it, propose none
and explain in `notes` what you tried.""",
"translate": """TRANSLATE the focus into the language of a different area of mathematics where existing
theory might apply (for example: dynamics on the 2-adic integers or other completions, ergodic
theory and invariant measures, automata / rewriting systems / computability, transcendence and
Diophantine approximation, additive combinatorics, generating functions and functional equations,
graph theory, function fields). A translation is a new statement in that area's own vocabulary
together with bridges in BOTH directions between it and the focus. Renaming or re-indexing is not a
translation: the test is that the other area has named theorems or tools you could then try to
apply — say which, in `why`.""",
"similar": """Build a SIMILAR WORLD: a problem that resembles the focus but differs in one deliberate
respect (another ring or number system, another map from the same family, a restricted class of
inputs, a randomised or continuous version, ...). State what happens there as a statement — worlds
where the analogue FAILS are as informative as worlds where it holds. Then add one statement that
tests whether the phenomenon or method carries back to the real focus, or pins down exactly which
feature of the real problem blocks it. Prefer worlds that are not trivially easy.""",
"literature": """Bring in results from the research LITERATURE that bear on the focus and are not yet in the
state. Prefer the strongest and most recent results (the actual state of the art) and results from
neighbouring fields that could serve as tools, over classical elementary ones. State each one whole
and faithfully, as its authors state it, with a citation in `source`; do not pre-cut it into steps
and do not weaken it to make it easy — it is fine if formalising it would take days. Use the web
to get statements right.""",
"consequence": """The focus has JUST BEEN RESOLVED (see its status). Read its proof file. What does this make
possible that was not possible before? For example: a more general or different statement that the
same method might reach, a hypothesis that it now supports or kills, a tension with another item, a
question it raises about the other side (Goal vs ¬Goal). If the focus was a premise of a bridge and
was refuted, what could replace it? Do not propose the same statement with a parameter pushed.""",
"split": """The focus has stayed OPEN and is too large to attack as it is. Make new tasks out of it:
intermediate statements that together give the focus, with the bridge from them to the focus. Cut
at the real difficulty: each part should be a meaningful statement in its own right, and it should
be clear which part carries the hard content.""",
"observe": """Run cheap EXPERIMENTS (python, a few minutes in total) about the focus, looking for a pattern
that is not yet recorded in the state. Turn what you see into a general statement — a hypothesis
that may be false — not a finite check. Record the evidence in `why` and anything else you noticed
in `notes`.""",
}


ON_OPEN = ["hypothesis", "translate", "similar", "literature", "split", "observe"]
ON_RESOLVED = ["consequence", "similar", "observe"]

RULES = """## How this works
You are one step in a loop run by a program ("central") that coordinates work on a mathematical
problem. Everything known so far is kept in one graph: items (Lean statements that are open, proved
or refuted) and the links between them. Other people's agents try to prove or refute the open items;
a Lean checker decides. Central's job is to decide where to look next and to open new items there.
No agent sees the whole graph — not you, and not the call that sent you here. You see one place and
its surroundings, which is enough; search the rest when you need it. You have no memory of earlier
calls.

Principles:
- Nothing is assumed about the target. It may be true, false, or undecidable. Every item counts as
  resolved when it is proved OR refuted.
- Statements whose truth you do not know are welcome. Give honest numbers.
- Things that cannot be machine-checked (an idea, a hypothesis, a definition, an observation, a
  translation) must be turned into Lean statements. Where a logical link to an existing item can
  be stated, state it as a bridge; where it cannot, do not force one — say in `why` how the item
  bears on its parent.
- Not wanted: the same statement repeated with a parameter pushed further, pure large finite
  computations, statements true by unfolding definitions, statements unrelated to the target, and
  the target itself (or a famous open problem) merely renamed.
- Do NOT prove anything. You only open tasks.
- At most {max_actions} statements in this call. Zero is acceptable — then say why in `notes`.

## What you may do
- Read any file. The Lean library is at `{lib}` (statements `Collatz/S/`, accepted proofs
  `Collatz/P/`, definitions `Collatz/D/`, target `Collatz/Goal.lean`). Earlier verified material is
  in `Collatz/Known/` there (`Collatz/Defs.lean` defines `Collatz.T`, `Collatz.Reaches`,
  `Collatz.oddCount`, `Collatz.VerifiedUpTo`).
- Look around the graph:  `{ctl} find <words>`  lists items whose title or meaning contain all
  the words;  `{ctl} show <ID>`  prints one item with its Lean statement and links.
- Search and read the web (read-only; never log in, post or register anywhere).
- Run `python3` for cheap experiments (under about 3 minutes each).
- Write files only in your current directory. Never run `lake` or `lean` yourself.
- To type-check what you staged, run exactly:  `{ctl} stage-check`

## What to produce (in your current directory)
1. For each new statement, a file `Collatz/S/X_<key>.lean` (key = short letters/digits, e.g. `h1`):
   ```lean
   import Collatz.Defs          -- and specific Mathlib modules; never `import Mathlib`
   namespace Collatz.S
   /-- plain description -/
   def X_h1 : Prop := ...
   end Collatz.S
   ```
   A closed `Prop` with no parameters. Existing items can be used by their Lean names after
   importing their modules (`show` prints both). New concepts go in `Collatz/D/<Name>.lean`
   (definitions only; pick an unused name). Make the Lean say exactly what your plain description
   says (watch n = 0, truncated subtraction on ℕ, quantifier order).
2. Run `{ctl} stage-check` and fix errors until it reports OK.
3. Write `actions.json`:
   ```json
   {{"statements": [{{"key": "h1", "title": "short title", "meaning": "one or two plain sentences",
       "role": "hypothesis|translation|similar_world|literature|consequence|part|observation",
       "source": "citation if from the literature, else empty", "why": "why this, why here",
       "if_true": "what a proof would make possible", "if_false": "what a refutation would tell us",
       "p_true": 0.5, "effort_min": 600, "p_neither": 0.02}}],
     "bridges": [{{"key": "b1", "title": "short title", "premises": ["X_h1", "S0003"],
       "conclusion": "G", "why": "...", "p_true": 0.9, "effort_min": 60, "p_neither": 0.0}}],
     "notes": ["unverified remarks worth keeping: what you tried, what you saw, ideas not yet statable"]}}
   ```
   - `p_true`: your probability that the statement is true. `effort_min`: minutes a strong agent
     would need to settle it. `p_neither`: your probability that it can never be settled either way.
   - A bridge is the statement "premises → conclusion"; central writes its Lean itself. Literals
     are item ids (e.g. `G`, `S0003`, `K014`) or your own `X_<key>`, optionally prefixed with
     `not:` for the negation. Do not write Lean files for bridges.
Your final message can be one line; only the files count.
"""


def line(r, flags=""):
    extra = f" :: {' ∧ '.join(json.loads(r['premises']))} → {r['conclusion']}" if r["kind"] == "bridge" else ""
    num = f"proof {numbers.fmt(r['pn'])} / refute {numbers.fmt(r['dn'])}" if r["status"] == "open" else r["status"]
    return f"- {r['id']} [{r['op'] or r['kind']}; {num}]{flags} {r['title']}{extra}"


def children(con, iid):
    return con.execute("SELECT * FROM item WHERE focus=? AND kind IN ('statement','bridge') ORDER BY id", (iid,)).fetchall()


def linked(con, iid):
    """Bridges that mention an item, and the items those bridges mention."""
    br = [b for b in items(con, "kind='bridge'") if iid in [lit(x)[0] for x in json.loads(b["premises"]) + [b["conclusion"]]]]
    ids = {lit(x)[0] for b in br for x in json.loads(b["premises"]) + [b["conclusion"]]} - {iid}
    return br, [item(con, i) for i in sorted(ids) if item(con, i)]


def view(con, r, cap=30):
    """The part of the graph one call gets to see: the item, the chain above it, what came out of
    it, what is linked to it by bridges, and the notes attached to it."""
    g = item(con, "G")
    out = ["## Target", f"G = `Collatz.S.Goal` (module `Collatz.Goal`): every n > 0 reaches 1 under the Collatz map T "
           f"(T n = n/2 if n even, (3n+1)/2 if n odd). Status: {g['status']}. Effort to a proof {numbers.fmt(g['pn'])}, "
           f"to a refutation {numbers.fmt(g['dn'])} (minutes, rough)."]
    if g["summary"]:
        out.append("Overall: " + g["summary"])
    out += ["", f"## This place: {r['id']} — {r['title']}",
            f"Status: {r['status']}" + (f" (by {r['resolved_by']}; proof `{r['proof_name']}` in module `{r['proof_module']}`)" if r["status"] != "open" else
                                        f"; open for {(now() - r['opened_at']) / 60:.0f} min; effort to a proof {numbers.fmt(r['pn'])}, to a refutation {numbers.fmt(r['dn'])}"),
            f"Lean: `{r['lean_name']}` in module `{r['lean_module']}`", f"Meaning: {r['meaning']}"]
    for k in ("why", "if_true", "if_false", "summary"):
        if r[k]:
            out.append(f"{k}: {r[k]}")
    chain, cur = [], r
    while cur and cur["focus"] and len(chain) < 6:
        cur = item(con, cur["focus"])
        if cur:
            chain.append(cur)
    if chain:
        out += ["", "## Where it came from (nearest first)"]
        out += [f"- {c['id']}: {c['title']}" + (f" — {c['summary']}" if c["summary"] and c["id"] != "G" else "") for c in chain]
    ch = children(con, r["id"])
    if ch:
        out += ["", f"## What has come out of this place ({len(ch)})"] + [line(c) for c in ch[-cap:]]
    br, li = linked(con, r["id"])
    if br:
        out += ["", "## Bridges touching it"] + [line(b) for b in br[:cap]]
        out += ["Items those bridges mention:"] + [line(x) for x in li[:cap]]
    done = con.execute("SELECT operator, summary FROM agenda WHERE focus=? AND done IS NOT NULL", (r["id"],)).fetchall()
    if done:
        out += ["", "## Actions already applied here"] + [f"- {d['operator']}: {d['summary']}" for d in done]
    notes = con.execute("SELECT * FROM note WHERE item=? ORDER BY id DESC LIMIT 12", (r["id"],)).fetchall()
    if notes:
        out += ["", "## Notes on this place (unverified)"] + [f"- [{n['source']}] {n['text']}" for n in reversed(notes)]
    n_seed = con.execute("SELECT COUNT(*) FROM item WHERE kind='seed'").fetchone()[0]
    n_all = con.execute("SELECT COUNT(*) FROM item").fetchone()[0]
    out += ["", f"(The graph has {n_all} items, {n_seed} of them earlier verified results with ids K001…; "
            f"use `find` and `show` to look beyond this view.)"]
    return "\n".join(out)


def expand_prompt(con, focus, operator):
    rules = RULES.format(max_actions=CFG["max_actions_per_call"], lib=LIB, ctl=CTL)
    return "\n\n".join([rules, view(con, focus), f"## Action to take here: {operator}\n{OPERATORS[operator]}"])


STEER = """You are a steering call in a program ("central") that coordinates work on a mathematical problem.
Everything known is kept in one graph of items (Lean statements: open, proved or refuted) and links.
No call sees the whole graph. You are standing at ONE place and see only it and what has come out
of it; the places below have been summarised for you. Like a manager who reads reports rather than
every document, decide where effort should go next from here. You have no memory of earlier calls.

Nothing is assumed about the target: it may be true, false or undecidable, and progress toward any
of the three counts. The numbers are rough efforts in minutes (to a proof / to a refutation),
written down from agents' intuition and combined along bridges; treat them as a guide, not as fact.

You may read any file, and look around with `{ctl} find <words>` and `{ctl} show <ID>`. Do not run
`lake` or `lean`. Do not write Lean. Keep this call short.

{view}

## Marked by the program
On the currently cheapest route to a proof of the target: {proof}
On the currently cheapest route to a refutation of the target: {refute}

## Actions that can be applied
To this place ({here}): {here_ops}
To a place below it: for an open item any of {open_ops}; for a resolved item any of {res_ops}.
(hypothesis = a guess whose truth is not known; translate = restate in another area of
mathematics; similar = a similar world; literature = bring in existing results whole; split = make
new tasks out of a stuck item; observe = cheap experiments; consequence = what a new result makes
possible.) Actions already applied to a place are listed in its line or in the view; prefer what
has not been tried there.

## Decide
1. `summary`: rewrite the report of this place in at most 90 words — what has been tried from
   here, what is settled, what is stuck, what looks promising. It is all that the call above you
   will read about this place.
2. `own`: your own intuition about THIS place, taking everything below into account, including
   results that have no bridge to it: `p_true`, `effort_min` (minutes to settle it), `p_neither`
   (chance it can never be settled either way).
3. `decision`, exactly one of:
   - {{"action": "expand", "target": "<this place or an item directly below it>", "operator": "<one action>", "reason": "..."}}
   - {{"action": "descend", "child": "<an item below that itself has items below it>", "reason": "..."}}
     (another steering call will then stand there and decide)
   - {{"action": "wait", "reason": "..."}}  — if opening more here now would only add noise.

Write `steer.json` in your current directory:
```json
{{"summary": "...", "own": {{"p_true": 0.9, "effort_min": 100000, "p_neither": 0.05}},
  "decision": {{"action": "expand", "target": "S0003", "operator": "hypothesis", "reason": "..."}}}}
```
Your final message can be one line.
"""


def tried(con, iid):
    return [a["operator"] for a in con.execute("SELECT operator FROM agenda WHERE focus=? AND done IS NOT NULL", (iid,))]


def steer_prompt(con, r):
    route = numbers.on_route(con)
    ch = children(con, r["id"])
    lines = []
    for c in ch[-40:]:
        n_below = con.execute("SELECT COUNT(*) FROM item WHERE focus=?", (c["id"],)).fetchone()[0]
        t = tried(con, c["id"])
        flags = (f" (has {n_below} below)" if n_below else "") + (f" (applied: {', '.join(t)})" if t else "")
        lines.append(line(c, flags) + (f"\n    report: {c['summary']}" if c["summary"] else ""))
    v = view(con, r, cap=0)
    if lines:
        v += f"\n\n## Places directly below ({len(ch)})\n" + "\n".join(lines)
    here_ops = ON_OPEN if r["status"] == "open" else ON_RESOLVED
    used = tried(con, r["id"])
    return STEER.format(ctl=CTL, view=v, proof=", ".join(sorted(route["proof"])) or "none",
                        refute=", ".join(sorted(route["refute"])) or "none", here=r["id"],
                        here_ops=", ".join(f"{o}{' (already applied)' if o in used else ''}" for o in here_ops),
                        open_ops=", ".join(ON_OPEN), res_ops=", ".join(ON_RESOLVED))


CHECK = """You are an independent checker in a program that coordinates work on the Collatz problem. Another
agent has proposed new tasks (Lean statements) at one place in the graph. Nothing is rewarded for
your verdict; your job is only to keep bad tasks from being opened and to add your own independent
numbers. You do not see the proposer's reasoning on purpose. Do not try to prove the statements.

You may read any file (library at `{lib}`, earlier material in `Collatz/Known/` there), look around the graph with
`{ctl} find <words>` and `{ctl} show <ID>` (use them to look for duplicates), search the web
(read-only), and run `python3` for quick sanity checks. Never run `lake` or `lean`.

{view}

## Candidates
The proposer's Lean files are in `{stage}` (statements in `Collatz/S/X_<key>.lean`, new definitions
in `Collatz/D/`). Read each file itself; judge the Lean, not the description.
{cands}

## For each candidate decide
- `verdict`: "ok" or "reject". Reject ONLY for one of these reasons:
  - "vacuous": true (or false) for a trivial reason, by unfolding definitions, or because a
    hypothesis can never hold / a quantifier is empty;
  - "misstated": the Lean does not say what the plain meaning says (edge cases n = 0, truncated
    subtraction, quantifier order, wrong constant);
  - "duplicate": the same as an existing item up to trivial rewriting;
  - "ladder": an existing item repeated with a parameter pushed further;
  - "unrelated": no real connection to settling the target either way;
  - "computation": its content is a large finite check (a bounded range verified case by case)
    rather than an argument.
  Being hard, being possibly false, or being a known theorem from the literature are NOT reasons to
  reject.
- `known`: true if this is an established result in the literature (give `source`).
- `wall_suspect`: true if it looks equivalent to the target or to a famous open problem.
- Your own `p_true` (probability the statement is true), `effort_min` (minutes for a strong agent
  to settle it) and `p_neither` (probability it can never be settled either way).
For bridges ("premises → conclusion") judge whether the implication is a real step: reject as
"vacuous" if a premise is just the conclusion in disguise.

Write `verdicts.json` in your current directory:
```json
{{"verdicts": [{{"key": "h1", "verdict": "ok", "reason": "", "comment": "one line",
   "known": false, "source": "", "wall_suspect": false, "p_true": 0.5, "effort_min": 600, "p_neither": 0.02}}]}}
```
Include one entry per candidate key (statements and bridges). Your final message can be one line.
"""


def check_prompt(con, stage, actions, focus):
    cands = []
    for s in actions.get("statements", []):
        cands.append(f"- statement `{s['key']}` (file `Collatz/S/X_{s['key']}.lean`): {s.get('title','')} — meaning: {s.get('meaning','')}")
    for b in actions.get("bridges", []):
        cands.append(f"- bridge `{b['key']}`: {' ∧ '.join(b['premises'])} → {b['conclusion']} — {b.get('title','')}")
    return CHECK.format(lib=LIB, ctl=CTL, view=view(con, focus), stage=stage, cands="\n".join(cands))
