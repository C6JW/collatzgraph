"""One stateless agent call. The agent is a general-purpose model used as a single step of the
loop (generate neighbours / judge candidates); it keeps nothing between calls."""
import json, os, signal, subprocess, time
from db import CFG, HERE

CTL = os.path.join(HERE, "centralctl")


class Unavailable(RuntimeError):
    """The model could not be reached at all (no login, expired token, CLI missing). The round is
    abandoned without saving anything, so an outage does not use up the agenda."""


# Where the agents run under Claude Code's sandbox (the workflow), these say which folders their
# commands may use and which settings file holds the sandbox rules. Unset on a plain local run.
POLICY = []
if os.environ.get("CENTRAL_CLAUDE_ADD_DIRS"):
    POLICY += ["--add-dir", *os.environ["CENTRAL_CLAUDE_ADD_DIRS"].split(os.pathsep)]
if os.environ.get("CENTRAL_CLAUDE_SETTINGS"):
    POLICY += ["--settings", os.environ["CENTRAL_CLAUDE_SETTINGS"]]
# Under the sandbox Claude Code ignores acceptEdits, so the folder the agents may write in is named
# as an explicit rule (absolute path).
WRITE = [f"Edit(/{os.environ['CENTRAL_CLAUDE_EDIT_ROOT']}/**)"] if os.environ.get("CENTRAL_CLAUDE_EDIT_ROOT") else []


def call(prompt, cwd, model=None, timeout=None):
    """Run one headless agent in `cwd`. It may read anything, write only in `cwd`, search the web,
    run python3 for cheap experiments, and type-check staged Lean through `centralctl stage-check`.
    No connectors or MCP servers are loaded. Returns dict(ok, text, cost, seconds, error)."""
    os.makedirs(cwd, exist_ok=True)
    if os.environ.get("CENTRAL_DRY_RUN"):     # plumbing tests: never reach the model
        return dict(ok=False, text="", cost=0, seconds=0, error="dry run: no agent called")
    cmd = ["claude", "-p", prompt, "--model", model or CFG["model"], "--output-format", "json",
           *(["--effort", CFG["effort"]] if CFG.get("effort") else []),
           "--no-session-persistence", "--strict-mcp-config", "--permission-mode", "acceptEdits",
           *POLICY,
           "--allowedTools", "Read", "Grep", "Glob", "WebSearch", "WebFetch",
           f"Bash({CTL} stage-check*)", f"Bash({CTL} find *)", f"Bash({CTL} show *)",
           "Bash(python3 *)", *WRITE]
    t0 = time.time()
    try:
        p = subprocess.Popen(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             start_new_session=True)
    except FileNotFoundError as e:
        raise Unavailable(f"claude CLI not found: {e}")
    try:
        out, err = p.communicate(timeout=timeout or CFG["agent_timeout_s"])
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out, err = p.communicate()
        return dict(ok=False, text="", cost=0, seconds=time.time() - t0, error="timeout")
    open(os.path.join(cwd, "agent_output.json"), "w").write(out or "")
    try:
        j = json.loads(out)
    except Exception as e:
        if p.returncode != 0:
            raise Unavailable(f"claude exited {p.returncode} without a result: {(err or out or '')[-500:]}")
        return dict(ok=False, text=out or "", cost=0, seconds=time.time() - t0,
                    error=f"unparseable output: {e}; stderr: {(err or '')[-500:]}")
    cost = j.get("total_cost_usd", 0) or 0
    if j.get("is_error") and not cost:
        raise Unavailable(f"claude never reached the model: {str(j.get('result'))[:500]}")
    return dict(ok=not j.get("is_error", False), text=j.get("result", ""), cost=cost,
                seconds=time.time() - t0, error=None if not j.get("is_error") else j.get("result", "error"))
