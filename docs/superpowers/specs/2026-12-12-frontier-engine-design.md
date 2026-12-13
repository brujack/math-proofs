# Frontier engine for the Lean worker (option A)

- **Date:** 2026-12-12
- **Status:** Draft
- **Related:** ADR-0006 (the Lean worker), spec `2026-12-11-fib-qwen4-design.md` (E), Backlog rows "frontier engine for the hard tier" and "prove evidence snapshots refused by stage 1"

## Problem

The fib campaign (spec E) showed that `qwen4:35b-a3b` writes single Lean steps but cannot plan a multi-step proof. `Fib.fib_gcd` stayed open across 7 runs (56 attempts, 55 of them at the token limit with no proof), even with 4 helper statements written by the session. Raising `max_tokens` from 16384 to 24000 (#14) changed nothing.

The operator's decisions (2026-12-12):

- "The goal is the proofs".
- Opus is the default frontier model; Fable only for the extremely hard theorems.
- The budget is the Claude Ultra subscription's weekly allowance, not a per-token API bill.
- Option A: a drop-in engine behind the worker's existing one-shot loop. The agentic prover (option B) is deferred to the harder math-repo projects.

## Measurements (2026-12-12)

All probes ran on the session machine as the operator's user, logged in to Ultra, with `claude-haiku-5-5` and one call each. The population is that machine and that login; the worker host's `leanworker` account has not been measured.

| Probe                                                                                                 | Result                                                                                                                                                                                                 |
| ----------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `claude -p ... --bare`                                                                                | `"Not logged in · Please run /login"`, exit 1. `--bare` reads only `ANTHROPIC_API_KEY` or `apiKeyHelper` ("OAuth and keychain are never read", `claude --help`), so a subscription login rules it out. |
| `claude -p "Reply with the single word ok." --output-format json --tools "" --no-session-persistence` | `result` `ok`; `usage` and `modelUsage` present, with `costUSD` and `costBasis: "list"`; 76,985 cache-creation tokens.                                                                                 |
| the same plus `--system-prompt "You are a terse assistant."`                                          | 73,691 cache-creation tokens: replacing the system prompt alone barely moves the preamble.                                                                                                             |
| the same plus `--setting-sources "" --strict-mcp-config --disable-slash-commands`                     | 597 cache-creation tokens, `total_cost_usd` 0.0001216, login still used.                                                                                                                               |
| `command -v claude` on the worker host                                                                | absent; the worker runs as `leanworker` (`systemctl show lean-worker -p User`).                                                                                                                        |

The 597-token figure comes from an account with a large `~/.claude`. `leanworker`'s home is empty, so its overhead should be no larger, but that is unmeasured (V2).

## Design

### Components

- **`worker/claude_engine.py`** (new, standard library only). `ClaudeClient` has the interface of `ModelClient.complete(job, prompt, number) -> Completion`. It runs `claude` with the argv of R2 in its own process group, writes the prompt on stdin, and parses the single JSON object on stdout.
- **`worker/ledger.py`** (new). An append-only `frontier-ledger.jsonl` in the worker's state directory: one line per frontier model call, never rewritten. `spent_this_week(now)` sums the current ISO week.
- **`worker/settings.json`** gains the frontier keys of R4.
- **`worker/lean_worker.py`**: `/prove` takes an `engine` field. `qwen4` (the default) is today's path, unchanged. `opus` or `fable` checks the budget, then runs `ProveRun` with `ClaudeClient` and `frontier_attempts`. `/health` reports frontier state.
- **`scripts/worker_client.py`**: `prove ... --engine qwen4|opus|fable`.
- **Journal and verifier**: attempt and job lines gain `engine=`, attempt lines gain `model=` and `cost_usd=`; `scripts/verify_prove_journal.py` parses and reports them.
- **Outside this repo** (terraform_ansible, the ansible session): a pinned `claude` CLI for `leanworker`, egress to Anthropic, and the operator's one-time `claude /login` as `leanworker`.

### One frontier job

1. Request validation, preflight, the citation ban and `locate` run as today.
2. Budget: when the ledger's spend for the current ISO week is at or above `frontier_weekly_usd`, the job ends `refused`, step `budget`, with no model call.
3. Up to `frontier_attempts` attempts. Each sends `build_prompt`'s text (unchanged) on stdin, appends a ledger line once the call returns (whatever the outcome), then judges the reply exactly as today and carries the feedback into the next prompt.
4. The system prompt is the worker's own rule text, passed with `--system-prompt`.

### Failures

Every failure maps onto an outcome the worker already has; only the `budget` refusal step is new.

| Failure                                                                | Outcome                                                                                         |
| ---------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------- |
| not logged in, or the login expired                                    | `model_error`, detail `frontier login required: run claude /login as leanworker`; the job stops |
| usage or rate limit (`api_error_status` 429, or `is_error` with a limit message)       | `model_error`; the job stops instead of spending its remaining attempts                         |
| non-zero exit, unparsable JSON, `is_error`, or `stop_reason` `refusal` | `model_error` with the first 500 bytes of stderr or `result`                                    |
| `frontier_timeout_s` passes                                            | process group killed; `model_error`                                                             |
| client disconnects                                                     | the existing cancel watcher kills the process group                                             |
| `claude` missing                                                       | `/health` `frontier_ok: false`; frontier jobs refused                                           |

### The weekly ceiling

The ledger records `total_cost_usd` as claude reports it, which is a list-price figure. Ultra's own meter is not readable by a program, so the ceiling is an estimate: the operator calibrates `frontier_weekly_usd` once against `/usage` (V3). The worker's week is the ISO week, Monday 00:00 UTC; Ultra's reset moment may differ.

### Rollout

1. **PR0:** the evidence snapshot rename (R1), which unblocks pushing the fib branch.
2. **PR1:** the engine (R2-R12).
3. **Deploy:** the ansible session installs `claude` and the operator logs in as `leanworker` (V1).
4. **Calibration:** Opus proves four theorems qwen4 already closed (`Fib.fib_ten`, `Fib.sum_add_one`, `Fib.coprime_step`, `Fib.gcd_add_mul_self`) in a throwaway worktree with each target reset to `sorry`, without `--apply` on the fib branch. The runs are evidence only and leave those bodies as qwen4's (V3).
5. **Use:** `Fib.fib_gcd` and `Fib.gcd_mathlib_form` with `--engine opus` on the fib branch (V4).

## Requirements

- **R1.** `[PR0]` `scripts/verify_prove_journal.py` reads each run's module snapshot from `<theorem>-<n>.module.lean.txt` (not `<theorem>-<n>.module.lean`), its docstring and the spec `2026-12-11-fib-qwen4-design.md` (by an amendment to R6 and §2.5) name that file, and `tests/test_verify_prove_journal.py` builds its evidence with that name.
- **R2.** `[PR1]` `worker/claude_engine.py`'s `ClaudeClient.complete` runs exactly `claude -p --output-format json --model <model id> --effort <frontier_effort> --tools "" --no-session-persistence --system-prompt <system text> --setting-sources "" --strict-mcp-config --disable-slash-commands`, writes the prompt on stdin, starts the process in a new session (its own process group), and kills that group when the job is cancelled or `frontier_timeout_s` passes.
- **R3.** `[PR1]` `ClaudeClient.complete` returns the reply text from the JSON `result` and the output token count from `usage.output_tokens`, together with `total_cost_usd`; a non-zero exit, unparsable stdout, `is_error: true` or `stop_reason` `refusal` raises the worker's `ModelError`, whose detail is `frontier login required: run claude /login as leanworker` when `result` contains `Not logged in`, and otherwise holds at most the first 500 bytes of `result` or stderr; an `api_error_status` of 429 or `is_error: true` with a `result` containing `limit`, ends the job after that attempt.
- **R4.** `[PR1]` `worker/settings.json` holds exactly the existing keys plus `frontier_models` = `{"opus": "claude-opus-5-5", "fable": "claude-fable-5-2"}`, `frontier_effort` = `"high"`, `frontier_attempts` = `4`, `frontier_weekly_usd` = `100` and `frontier_timeout_s` = `900`, and `tests/test_worker_service.py` pins those values.
- **R5.** `[PR1]` `/prove` reads an optional `engine` field: absent or `"qwen4"` runs today's path unchanged; `"opus"` or `"fable"` runs `ProveRun` with `ClaudeClient`, the model from `frontier_models` and `frontier_attempts` attempts; any other value is a 400 naming the allowed values.
- **R6.** `[PR1]` `worker/ledger.py` appends, after every frontier model call that returns, one JSON line `{"ts": <UTC ISO-8601>, "engine": <engine>, "model": <model id>, "target": <theorem>, "output_tokens": <int>, "cost_usd": <float>}` to `frontier-ledger.jsonl` in the worker state directory and never rewrites the file; `spent_this_week(now)` sums `cost_usd` over lines whose `ts` falls in the ISO week of `now` (Monday 00:00 UTC to the next Monday 00:00 UTC), and a line that does not parse makes it raise.
- **R7.** `[PR1]` Before its first model call a frontier job ends with status `refused`, step `budget`, and detail `weekly frontier budget spent: <spent> of <ceiling> USD` when `spent_this_week` is at or above `frontier_weekly_usd`, and with detail `frontier ledger unreadable` when `spent_this_week` raises; neither case calls `claude`.
- **R8.** `[PR1]` `GET /health` adds `frontier_ok` (true when `claude --version` exits 0 within 10 s), `frontier_spent_week` and `frontier_ceiling`; while `frontier_ok` is false a frontier job ends with status `refused`, step `frontier`, and detail `claude CLI unavailable`, without calling `claude`.
- **R9.** `[PR1]` Every `prove attempt=` journal line adds `engine=<engine> model=<model id>` (for `qwen4` the model is `settings.model`) and, for a frontier attempt, `cost_usd=<float>` (otherwise `cost_usd=none`); every `prove job` line adds `engine=<engine>`; `scripts/verify_prove_journal.py` accepts lines with and without these fields and prints the engine in each `final <theorem>` line as `final <theorem> ok engine=<engine>`.
- **R10.** `[PR1]` `scripts/worker_client.py prove` takes `--engine` with the choices `qwen4`, `opus` and `fable`, default `qwen4`, and sends it as the request's `engine` field.
- **R11.** `[PR1]` A new test file, listed in a shard of `tests/ci_shards.json`, puts a fake `claude` on `PATH` that records its argv and returns canned output, and checks: the exact argv of R2; a passing proof; a reply with no Lean block; `Not logged in`; a 429; a refusal; a non-zero exit; unparsable stdout; a timeout that kills the process group; a cancel that kills the process group; the ledger line of R6; the ISO-week boundary (an attempt at Sunday 23:59:59 UTC and one at Monday 00:00:00 UTC fall in different weeks); the refusal and the unreadable-ledger refusal of R7; and the journal fields of R9.
- **R12.** `[PR1]` `worker/README.md` gains a section "The frontier engine" (engines, the argv, the ledger and ceiling, the failure table), `worker/DEPLOY.md` states the `claude` install, the operator's `claude /login` as `leanworker` and egress to Anthropic, and `docs/adr/0006-*.md` gains an amendment recording the second engine and the subscription login.
- **V1.** After the ansible deploy, `/health` on the worker host reports `frontier_ok: true` and `worker_rev` equal to PR1's merge commit.
- **V2.** On the worker host, one `claude -p` call as `leanworker` with the R2 argv reports cache-creation tokens at or below 2000.
- **V3.** The four calibration runs of Rollout step 4 are recorded with their `cost_usd`, the operator compares the ledger total with `/usage`, and sets `frontier_weekly_usd` in a follow-up commit.
- **V4.** `Fib.fib_gcd` and `Fib.gcd_mathlib_form` are run with `--engine opus`, and the result, closed or open, is recorded in the fib evidence with the engine named.
- **N1.** No `ANTHROPIC_API_KEY`, `apiKeyHelper` or `--bare`: the frontier engine runs only on the operator's Ultra login.
- **N2.** The `qwen4` path keeps its model, its 8 attempts and its prompt; its journal lines change only by the added `engine=`, `model=` and `cost_usd=none` fields.
- **N3.** No third-party Python package in `worker/` or `scripts/worker_client.py`.
- **N4.** The frontier engine gets no tools: `--tools ""` is always passed, and no MCP server or skill is loaded.
- **N5.** The session never writes a final proof body; frontier proofs arrive through `prove --apply`, as in spec E's N1.

## Multi-Lens Review

Reviewed at commit: `bfcc5409be5d9184810c724e33950937c8a529c7` (Step 7 self-review commit, before Step 8 dispatch)

### Goal-Fit

Finding: The deciding question, whether Opus one-shot with no tools and the unchanged `build_prompt` closes `Fib.fib_gcd`, is answered last (V4), after PR0, PR1, the deploy, the login and calibration; it can be answered now with `claude -p` on the operator's login and `worker_client.py check`, at negligible cost. V3 calibration cannot produce a usable ratio: `/usage` is a coarse, account-wide meter shared with every development session, and four easy proofs barely move it. Reads-it: `/health`'s `frontier_spent_week` and `frontier_ceiling` change no decision and persist nowhere; the journal's `cost_usd=` duplicates the ledger. V1-V4 all pass on a frontier engine that produces nothing (V1 is `claude --version`; V4 accepts "open"). Off-lens: `worker_client.py prove` calls `require_healthy(need_model=True)`, so a frontier prove is refused whenever llama-server is down; `ProveRun._judge` reads `settings.max_tokens`, whose meaning for a frontier attempt is unstated. Premise verified: 7 runs, 56 attempts, 55 `no_proof` at the limit.
Assumption: `claude -p` with a subscription login keeps working inside the worker's systemd unit (`ProtectSystem=strict`, home read-only); settled by a `systemd-run` call with the unit's properties, once after login and once after the access token expires.
Disposition:

### Ergonomics

Finding: Under `ProtectSystem=strict` (`worker/DEPLOY.md:53`) `leanworker`'s home is read-only, so the CLI cannot save `~/.claude.json` or a refreshed OAuth token; the login works until the first refresh, then every frontier job is `model_error`, `/health` stays green (`frontier_ok` is only `claude --version`), and the fix is an interactive re-login on the worker host. Fix direction: `CLAUDE_CONFIG_DIR` under `STATE_DIRECTORY`, `/health` reporting login state, V2 run under `systemd-run` with the unit's properties. V3 calibration is noise for the same reasons as Goal-Fit; a usage-limit hit from frontier work also lands on the operator's development sessions with no notification (ntfy unused). The spec contradicts itself: the failure table stops the job on a login failure, R3 stops it only on 429, and `ProveRun.attempt` continues after any `ModelError` (`lean_worker.py:618-620`).
Assumption: same as Goal-Fit, with the `systemd-run` probe run immediately and after `expiresAt` in `leanworker`'s `.credentials.json`.
Disposition:

### Risk

Finding: Same break as above, measured on the session machine: `~/.claude.json` was written 43 s before the check and `.credentials.json` rotated about 3 h before (`stat`), and the CLI binary carries `EROFS`, `CLAUDE_CONFIG_DIR`, `CLAUDE_CODE_OAUTH_TOKEN` and `setup-token` handling. Fix direction: a long-lived token from `claude setup-token`, passed only to the `claude` child as `CLAUDE_CODE_OAUTH_TOKEN` from a systemd credential or root-owned `EnvironmentFile` (an amendment to ADR-0006's no-credential line); `CLAUDE_CONFIG_DIR` under `STATE_DIRECTORY`; `DISABLE_AUTOUPDATER=1`; `/health` reports the CLI version and refuses one that differs from the pin; V1 replaced by a real one-word call through `ClaudeClient` under the unit. Secondary: the ledger writes no line for a call killed at the timeout (the costliest case) or one that raises; one torn ledger line disables the engine until a hand edit of a never-rewritten file; `Job.cancel()` only shuts down HTTP sockets, so `ClaudeClient` must poll `job.stop` itself (`sandbox.run` forces `stdin=DEVNULL` and cannot be reused); stopping the job on login or limit and carrying `cost_usd` in `Completion` are new plumbing R3 does not name; the verifier should require `engine` opus or fable on a line with `cost_usd` other than `none`. Not raised: prompt injection (operator's own module, no tools, sandboxed checks), slot lock, hygiene test, bwrap exposure of the token (`--clearenv`, `--tmpfs /home`).
Assumption: same as Goal-Fit; a failure on either `systemd-run` probe makes `setup-token` plus `CLAUDE_CODE_OAUTH_TOKEN` a requirement before PR1's deploy.
Disposition:

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.
