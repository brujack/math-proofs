# Frontier engine PR1: Opus and Fable behind the worker's prove loop — Implementation Plan

> **Status: DONE**

spec: docs/superpowers/specs/2026-12-12-frontier-engine-design.md
scope: PR1

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** `/prove` with `engine: opus` (or `fable`) runs the existing one-shot loop on `claude -p` under the operator's Ultra token, bounded by a weekly ceiling the worker keeps in an append-only ledger.

**Architecture:** A new `worker/claude_engine.py` holds the model-call types (`ModelError`, `Completion`, which move here from `lean_worker.py` so the new client can raise and return them without a circular import; `lean_worker` re-exports both) plus `FrontierStop` and `ClaudeClient`, which runs `claude` as a subprocess. A new `worker/ledger.py` appends `start`/`end` lines and sums the ISO week. `lean_worker.py` routes on `engine`, checks `frontier_ok` and the ceiling before every attempt, ends a job on `FrontierStop`, and reports frontier state on `/health`. The client gains `--engine`; the verifier reports each theorem's engine.

**Tech Stack:** Python 3 standard library only (`tests/test_worker_hygiene.py`), `unittest`, ruff 0.17.4, pyright 1.1.411.

## Global Constraints

- Every exact string, value, argv flag and environment entry comes from the spec's R2-R13 (`python3 ~/.claude/scripts/spec_contract.py docs/superpowers/specs/2026-12-12-frontier-engine-design.md | grep -P '^R'`); copy them from there, do not retype from memory.
- The `qwen4` path keeps its model, 8 attempts and prompt; its journal lines gain only `engine=` and `model=` (N2).
- No test runs the real `claude`: every test puts a fake `claude` script first on `PATH` (R12).
- No third-party package in `worker/` or `scripts/worker_client.py` (N3); `--tools ""` always passed (N4).
- `UNFINISHED_CALL_USD = 4.20`; ceiling file `$STATE_DIRECTORY/frontier-weekly-usd`, default 25; working directory `$STATE_DIRECTORY/claude-cwd`; config directory `$STATE_DIRECTORY/claude`; token file `$CREDENTIALS_DIRECTORY/claude-token`.
- New test files go in the `worker-lookup` shard of `tests/ci_shards.json` (371 s today; target about 600 s).
- `make test` takes about 1000 s: task gates run shards; the orchestrator runs `make test` once after Task 5.

## Verification

- `make test` passes. After deploy: V1 and V2 on the worker host (ansible session), then V3, `prove fib Fib.fib_gcd --engine opus --apply` on the fib branch with `final Fib.fib_gcd ok engine=opus` from the verifier.

---

### Task 1: `ClaudeClient` and the model-call types

```yaml-task
id: 1
description: worker/claude_engine.py with ModelError and Completion moved from lean_worker (re-exported), FrontierStop, and ClaudeClient running the R2 argv with the R2 environment and working directory, classifying replies per R3, tested against a fake claude
role: executor
model: sonnet
tdd: required
requirements: [R2, R3, R12]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-lookup
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-service
    exit_code: 0
  - cmd: make test-python PY_SHARD=tooling-scripts
    exit_code: 0
  - cmd: pyright worker/claude_engine.py worker/lean_worker.py tests/test_claude_engine.py
    exit_code: 0
max_retries: 3
files_touched: [worker/claude_engine.py, worker/lean_worker.py, tests/test_claude_engine.py, tests/ci_shards.json]
depends_on: []
```

**Files:** move `ModelError` and `Completion` (`worker/lean_worker.py:308-316`) into `worker/claude_engine.py`; `lean_worker` imports them back (`from worker.claude_engine import ...`), so `lean_worker.ModelError` and `lean_worker.Completion` still resolve. `Completion` gains `cost_usd: float | None = None` and `stop_reason: str | None = None`. `FrontierStop(ModelError)` carries `kind` (`"token"` or `"limit"`).

**`ClaudeClient`** takes the model id, effort, timeout, output cap, state directory, credentials directory, system text and poll interval. `complete(job, prompt, number)` reads the token file at call time, starts `claude` with `start_new_session=True`, `cwd` the claude-cwd directory (created if missing), stdin the prompt. It polls `job.stop` (a `threading.Event`) and the deadline every poll interval, killing the process group (`os.killpg`) on either; on a stop it raises the worker's cancel (`pipeline.Cancelled`). The ledger is not called here (Task 3 wires it).

**Tests** (`tests/test_claude_engine.py`, a fake `claude` written per test that records argv, environment and cwd to files and prints canned JSON): exact argv and the four R2 environment entries; a passing reply; no Lean block; `Not logged in`, `revoked`, `api_error_status` 401 (each `FrontierStop` `token`); 429, and `You've hit your session limit` / `Usage limit reached` / `Fable limit reached` with `is_error` false (each `FrontierStop` `limit`); `output token maximum` (`Completion` with empty text and `stop_reason` `output_cap`); `stop_reason` `refusal`, non-zero exit, unparsable stdout (each `ModelError`, detail at most 500 bytes); a timeout and a stop, with a fake that forks a sleeping grandchild, asserting the grandchild's PID is gone afterwards.

**Interfaces:** Produces `claude_engine.ModelError`, `Completion(text, completion_tokens, cost_usd=None, stop_reason=None)`, `FrontierStop(kind, detail)`, `ClaudeClient(...).complete(job, prompt, number) -> Completion`.

### Task 2: The ledger and the ceiling

```yaml-task
id: 2
description: worker/ledger.py appends start and end lines with a newline guard, sums the ISO week with the 4.20 charges, and reads the ceiling file, per R6 and R7's ceiling rules
role: executor
model: sonnet
tdd: required
requirements: [R6, R12]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-lookup
    exit_code: 0
  - cmd: make test-python PY_SHARD=tooling-scripts
    exit_code: 0
  - cmd: pyright worker/ledger.py tests/test_frontier_ledger.py
    exit_code: 0
max_retries: 3
files_touched: [worker/ledger.py, tests/test_frontier_ledger.py, tests/ci_shards.json]
depends_on: [1]
```

**Files:** `worker/ledger.py`: `UNFINISHED_CALL_USD = 4.20`; `start(path, engine, model, target, now) -> str` (returns the uuid4 hex id); `end(path, id, outcome, cost_usd, now)` (`outcome` `ok` or `error`; `cost_usd` None writes 4.20); both write the newline guard first; `spent_this_week(path, now) -> float` per R6 (unmatched `start` and unparsable lines charged 4.20, an unparsable line to the week of the last parsable line before it); `read_ceiling(state_dir) -> float` (absent: 25; raises `ValueError` unless a finite non-negative decimal).

**Tests** (`tests/test_frontier_ledger.py`): a returned call's two lines; an `end` with `cost_usd` None; an unmatched `start`; a torn last line then an append (two lines, torn one charged to the previous line's week, no raise); Sunday 23:59:59 UTC and Monday 00:00:00 UTC in different weeks; ceiling absent, `50`, `inf`, `-1`, `abc`.

**Interfaces:** Produces `ledger.start`, `ledger.end`, `ledger.spent_this_week`, `ledger.read_ceiling`, `ledger.UNFINISHED_CALL_USD`.

### Task 3: Routing, budget, `FrontierStop` and settings in the worker

```yaml-task
id: 3
description: settings keys (R4), engine routing with sequential frontier attempts (R5), the per-attempt frontier_ok and budget refusals with ledger lines around each call (R7), FrontierStop ending the job refused with the restart-only latch (R8), and _judge's frontier details (R11)
role: executor
model: sonnet
tdd: required
requirements: [R4, R5, R7, R8, R11, R12]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-service
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-lookup
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-pipeline
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-faults
    exit_code: 0
  - cmd: pyright worker/lean_worker.py tests/test_worker_frontier.py tests/test_worker_service.py
    exit_code: 0
max_retries: 3
files_touched: [worker/lean_worker.py, worker/settings.json, tests/test_worker_frontier.py, tests/test_worker_service.py, tests/ci_shards.json]
depends_on: [2]
```

**Files:** `Settings` gains `frontier_models`, `frontier_effort`, `frontier_attempts`, `frontier_timeout_s`, `frontier_max_output_tokens`, `frontier_cli_version` with R4's values; update the exact-key pin in `tests/test_worker_service.py` (`SettingsAndConfigTest`). `Worker.prove` reads `engine` (400 for an unknown one, naming `qwen4`, `opus`, `fable`); a frontier job builds a `ClaudeClient` for the job and calls `ProveRun.run(min(attempts, frontier_attempts), 1)`. Before each frontier attempt, `ProveRun` checks `frontier_ok` and the ceiling and, on a refusal, stops with the R7 detail, keeping earlier attempts; it writes `ledger.start`/`ledger.end` around each call (an unfinished call writes no `end`). A `FrontierStop` attempt is logged `model_error`, then the job returns `{"status": "refused", "step": "frontier", "detail": ...}`; a `token` kind sets `Worker`'s latch (an instance field, cleared only by a new instance). `_judge` never uses `settings.max_tokens` for a frontier attempt, and gives `stop_reason` `output_cap` the R11 cap detail.

**Tests** (`tests/test_worker_frontier.py`, fake `claude` on `PATH`): routing and the 400; R7's three refusals with no `claude` call (the fake records calls); spend crossing the ceiling after attempt 1; a 401 (attempt `model_error`, job `refused`, latch set, a new `Worker` over the same state directory unlatched); a 429; `parallel_attempts` 2 with frontier still sequential; a 30,000-token frontier reply with no Lean block (no `max_tokens` detail); an `output_cap` reply; ledger lines after a timeout.

**Interfaces:** Consumes Tasks 1 and 2. Produces `Worker.frontier_state() -> tuple[bool, str | None]` (ok, reason) for Task 4.

### Task 4: `/health` frontier fields and journal fields

```yaml-task
id: 4
description: /health reports frontier_cli, frontier_ok, frontier_reason, frontier_spent_week and frontier_ceiling (R9), and the attempt and job journal lines carry engine= and model= (R10, worker side)
role: executor
model: sonnet
tdd: required
requirements: [R9, R10, R12]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-service
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-lookup
    exit_code: 0
  - cmd: pyright worker/lean_worker.py tests/test_worker_frontier.py tests/test_worker_lookup.py
    exit_code: 0
max_retries: 3
files_touched: [worker/lean_worker.py, tests/test_worker_frontier.py, tests/test_worker_lookup.py, tests/test_worker_service.py]
depends_on: [3]
```

**Files:** `Worker.health` adds the five R9 fields (`frontier_cli` from `claude --version` with a 10 s timeout; first-word equality with `frontier_cli_version`; `frontier_ceiling` `None` when the file does not parse). The `prove attempt=` line adds `engine=<engine> model=<model id>` (for `qwen4`, `settings.model`) and the `prove job` line `engine=<engine>`; update the field-set pin in `tests/test_worker_lookup.py` (`ProveLogTest`) and any `/health` key pin in `tests/test_worker_service.py` (`HealthTest`).

**Tests:** version `2.1.346 (Claude Code)` vs pin `2.1.346` (ok), vs pin `2.1.34` (not ok, reason `cli version`); empty token file (`no token`); latched (`token rejected`); bad ceiling file (`frontier_ceiling` null); both journal lines for a `qwen4` and an `opus` job.

**Interfaces:** Consumes `Worker.frontier_state()`. Produces the journal format Task 5's verifier reads.

### Task 5: Client `--engine` and the verifier's engine

```yaml-task
id: 5
description: worker_client prove takes --engine and checks frontier_ok for a frontier engine, health prints the frontier fields (R11 client part, R9), and verify_prove_journal prints engine= on each final line from the matching passing attempt line (R10)
role: executor
model: sonnet
tdd: required
requirements: [R9, R10, R11, R12]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: make test-python PY_SHARD=tooling-scripts
    exit_code: 0
  - cmd: pyright scripts/worker_client.py scripts/verify_prove_journal.py tests/test_worker_client.py tests/test_verify_prove_journal.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/worker_client.py, scripts/verify_prove_journal.py, tests/test_worker_client.py, tests/test_verify_prove_journal.py]
depends_on: [4]
```

**Files:** `worker_client.py`: `prove --engine {qwen4,opus,fable}` (default `qwen4`) sent as `engine`; `require_healthy` takes the engine and, for a frontier one, requires `frontier_ok` instead of `model_reachable`, exiting 8 with `frontier engine unavailable: <frontier_reason>`; `health` prints the five fields. `verify_prove_journal.py`: parse optional `engine=` and `model=` on attempt and job lines; `final <theorem> ok engine=<engine>` from the passing attempt whose `proof_sha256` matches, `unknown` when absent.

**Tests:** each `--engine` value on the wire; the exit-8 message; a campaign with one theorem closed by `qwen4` and one by `opus`; an old-format line without `engine=` (`engine=unknown`).

### Task 6: Docs, ADR amendment and layout

```yaml-task
id: 6
description: worker/README.md frontier section, worker/DEPLOY.md frontier deploy, the ADR-0006 amendment (R13), and the CLAUDE.md and AGENTS.md layout lines naming the two new worker modules (docs-only; suite unaffected except the hygiene and CLAUDE.md budget tests)
role: executor
model: sonnet
tdd: not-applicable
requirements: [R13]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: make test-python PY_SHARD=tooling-scripts
    exit_code: 0
  - cmd: 'grep -q "The frontier engine" worker/README.md'
    exit_code: 0
  - cmd: 'grep -q "setup-token" worker/DEPLOY.md'
    exit_code: 0
  - cmd: 'grep -q "Accept the risk" docs/adr/0006-lean-worker.md'
    exit_code: 0
max_retries: 3
files_touched: [worker/README.md, worker/DEPLOY.md, docs/adr/0006-lean-worker.md, CLAUDE.md, AGENTS.md]
depends_on: [5]
```

**Files:** contents exactly as R13 lists (README: engines, argv and environment, ledger and ceiling file with `echo 50 | sudo -u leanworker tee $STATE_DIRECTORY/frontier-weekly-usd`, failure table; DEPLOY: pinned CLI, `claude setup-token`, `LoadCredential=claude-token:<path>`, `CLAUDE_CONFIG_DIR`, `DISABLE_AUTOUPDATER=1`, `CLAUDE_CODE_MAX_OUTPUT_TOKENS`, egress, token deploy restarts the unit, CLI upgrade changes `frontier_cli_version` and the role pin together; ADR-0006: an amendment with the second engine, the one credential, and the LAN exposure with the operator's "Accept the risk"). The `worker/` layout line in `CLAUDE.md` (and its mirror in `AGENTS.md`) adds `claude_engine.py, ledger.py`. Keep `CLAUDE.md` under 30,000 bytes (`python3 scripts/claude_md_budget.py`).

## After Task 6 (orchestrator)

- [ ] `make test` in the background (`.venv/bin` first on `PATH`); Phase 3; draft PR; CI; ready; operator merge.
- [ ] Message the ansible session: install the pinned CLI, the token credential (the operator runs `claude setup-token` in his own terminal), `ReadWritePaths`, egress, then V2 before the deploy and V1 after it.
- [ ] V3 on the fib branch.

## Non-goal check

Reviewer (fresh subagent, 2026-12-13) over the effective N1-N6: every non-goal CLEAR. Noted without conflict: N1/N4 rest on Task 1's exact-argv test against R2; N6 holds because `worker/sandbox.py` is in no task's files; N2's qwen4 job line gains only `engine=`. No resolution needed.
