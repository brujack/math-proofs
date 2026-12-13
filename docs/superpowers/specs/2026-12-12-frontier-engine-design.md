# Frontier engine for the Lean worker (option A)

- **Date:** 2026-12-12
- **Status:** Draft
- **Related:** ADR-0006 (the Lean worker), spec `2026-12-11-fib-qwen4-design.md` (E), Backlog rows "frontier engine for the hard tier" and "prove evidence snapshots refused by stage 1"

## Problem

The fib campaign (spec E) showed that `qwen4:35b-a3b` writes single Lean steps but never finishes a multi-step proof. `Fib.fib_gcd` stayed open across 7 runs: 56 attempts, 55 of them `no_proof` at the token limit. That was so even with 4 helper statements written by the session. Raising `max_tokens` from 16384 to 24000 (#14) changed nothing.

The operator's decisions (2026-12-12):

- "The goal is the proofs".
- Opus is the default frontier model; Fable only for the extremely hard theorems.
- The budget is the Claude Ultra subscription's weekly allowance, not a per-token API bill.
- Option A: a drop-in engine behind the worker's existing one-shot loop. The agentic prover (option B) is deferred to the harder math-repo projects.
- Engine chosen per request, default `qwen4`.
- A hard weekly ceiling.
- 4 attempts at effort `high`.
- The worker authenticates with a long-lived token from `claude setup-token` (round 1 Risk finding), not an interactive login.

## Measurements (2026-12-12)

Unless a row says otherwise, the probes ran on the session machine as the operator's user, logged in to Ultra, with `claude-haiku-5-5` and one call each. That machine and that login are the whole population; the worker host's `leanworker` account and its systemd unit are unmeasured (V2).

| Probe | Result |
| ----- | ------ |
| `claude -p ... --bare` | `"Not logged in · Please run /login"`, exit 1. `--bare` reads only `ANTHROPIC_API_KEY` or `apiKeyHelper`, so a subscription credential rules it out. |
| `claude -p "Reply with the single word ok." --output-format json --tools "" --no-session-persistence` | `result` `ok`; `usage` and `modelUsage` present, with `costUSD` and `costBasis: "list"`; 76,985 cache-creation tokens |
| the same plus `--system-prompt "You are a terse assistant."` | 73,691 cache-creation tokens |
| the same plus `--setting-sources "" --strict-mcp-config --disable-slash-commands` | 597 cache-creation tokens, `total_cost_usd` 0.0001216 |
| `command -v claude` on the worker host | absent; the worker runs as `leanworker` |
| `stat` of `~/.claude.json` and `~/.claude/.credentials.json` (round 1 Risk lens) | written 43 s and about 3 h before the check, so the CLI writes its home on ordinary use and rotates the OAuth token |
| `worker/DEPLOY.md:53` | the unit runs `ProtectSystem=strict`, so `leanworker`'s home is read-only inside it; the worker writes only under `STATE_DIRECTORY` |
| feasibility probe, Opus 5.5 (`claude-opus-5-5`) at effort `high` with the R2 flags, on the session machine, replies sent to the deployed worker's `/check` | see "Feasibility probe" below |

## Design

### Components

- **`worker/claude_engine.py`** (new, standard library only). `ClaudeClient` has `ModelClient`'s interface, `complete(job, prompt, number) -> Completion`.
  - It starts `claude` with the argv of R2 in a new session and writes the prompt on stdin.
  - It polls `job.stop` and the deadline every `POLL_S`, killing the process group on either. `Job.cancel()` today only shuts down HTTP sockets, and `sandbox.run` forces `stdin=DEVNULL`, so neither can be reused.
  - The child's environment is the worker's, plus `CLAUDE_CODE_OAUTH_TOKEN` (read from the credential file at call time), `CLAUDE_CONFIG_DIR=$STATE_DIRECTORY/claude` and `DISABLE_AUTOUPDATER=1`. No other process gets the token.
- **`Completion`** gains `cost_usd` (`None` for `qwen4`).
- **A `ModelError` subclass, `FrontierStop`**, raised for a login or limit failure. `ProveRun` ends the job on it instead of spending the remaining attempts.
- **`worker/ledger.py`** (new): append-only `frontier-ledger.jsonl` in `STATE_DIRECTORY`.
  - One line for every frontier call, whatever its outcome.
  - A call killed by timeout or cancel is charged `KILLED_CALL_USD` (2.00), because claude reports nothing for it.
  - `spent_this_week(now)` sums the current ISO week.
  - An unparsable last line (a torn append) is skipped; an unparsable earlier line fails closed.
- **`worker/settings.json`** gains the frontier keys of R4.
- **`worker/lean_worker.py`:**
  - `/prove` takes `engine`: `qwen4` (the default) is today's path, unchanged.
  - `opus` or `fable` checks `frontier_ok` and the budget, then runs `ProveRun` with `ClaudeClient` and `frontier_attempts`.
  - For a frontier attempt, the token-limit detail of spec E's R17 applies when `stop_reason` is `max_tokens`.
  - `/health` adds `frontier_ok` and `frontier_cli`.
- **`scripts/worker_client.py`**: `prove ... --engine qwen4|opus|fable`. A frontier prove requires `frontier_ok`, not `model_reachable`.
- **Journal and verifier**: attempt and job lines gain `engine=`; attempt lines gain `model=`. The verifier prints the engine per theorem, and a line without `engine=` reads as `unknown`, never `qwen4`.
- **Outside this repo** (terraform_ansible, the ansible session):
  - a pinned `claude` CLI on the worker host;
  - the token, delivered root-owned as a systemd credential (`LoadCredential=claude-token:<path>`);
  - `ReadWritePaths` covering nothing beyond `StateDirectory`;
  - egress to Anthropic.
  - The operator runs `claude setup-token` once, on any machine, and hands the token to the role's vault.

### One frontier job

1. Request validation, preflight, the citation ban and `locate` run as today.
2. If `frontier_ok` is false, the job ends `refused`, step `frontier`.
3. If the ledger's spend for the ISO week is at or above `frontier_weekly_usd`, the job ends `refused`, step `budget`. Neither refusal calls `claude`.
4. Up to `frontier_attempts` attempts. Each sends `build_prompt`'s text (unchanged) and appends a ledger line, whatever the outcome. The reply is judged exactly as today, and the feedback carries into the next prompt. `FrontierStop` ends the job at once.

### Failures

| Failure | Outcome |
| ------- | ------- |
| token missing, rejected or expired (`is_error` with `Not logged in`, or a 401) | `FrontierStop`, detail `frontier token rejected: run claude setup-token and redeploy the token` |
| usage or rate limit (`api_error_status` 429, or `is_error` with a limit message) | `FrontierStop`, detail `frontier usage limit reached` |
| non-zero exit, unparsable JSON, other `is_error`, or `stop_reason` `refusal` | `model_error` with at most the first 500 bytes of `result` or stderr; the job continues |
| `frontier_timeout_s` passes, or the client disconnects | process group killed; ledger line charged `KILLED_CALL_USD`; `model_error` (timeout) or cancel (disconnect) |
| `claude --version` not the pinned version, or no token file | `/health` `frontier_ok: false`; frontier jobs refused at step `frontier` |

### The weekly ceiling

The ledger records `total_cost_usd` as claude reports it, a list-price figure. Ultra's meter is not readable by a program and is shared with every development session, so no calibration against `/usage` is attempted. `frontier_weekly_usd` starts at 25 USD, which bounds the first week's damage. The operator raises it from real spend, as the ledger records it, in an ordinary commit. The worker's week is the ISO week, Monday 00:00 UTC; Ultra's reset moment may differ.

### Feasibility probe

Before any engine code, the round 1 Goal-Fit question ("can Opus one-shot close `Fib.fib_gcd` at all?") was settled from the session machine. The setup:

- `claude -p` with the R2 flags, Opus 5.5 at `high`, the worker's real `build_prompt` text.
- Up to 4 attempts, the `/check` verdict fed back as the previous proof's feedback.
- Each reply checked by the deployed worker's `/check` (worker rev 15b8fca), which never writes the tree.

The prompts, replies and verdicts are in `docs/superpowers/specs/2026-12-12-frontier-engine/`.

| Run | Module sent | Result | Cost (list) |
| --- | ----------- | ------ | ----------- |
| aided | `fib/Fib/Basic.lean` at 0a93bcf, with the session's 6 helper statements | closed at attempt 1 (14 s, 1518 output tokens), a 5-line Euclid induction citing `Fib.gcd_fib_mod` | $0.0686 |
| unaided | only the imports and `Fib.fib_gcd` | attempts 1 and 2 refused `forbidden` (cited `Nat.fib_gcd`, then `Nat.gcd_fib_add_mul_self`), attempt 3 refused `build`, attempt 4 closed: it stated and proved its own coprimality, addition formula, gcd step and k-fold step, then the Euclid induction (about 80 s in all) | $0.2583 |

The same theorem stayed open for qwen4 in 56 attempts, with the 6 helpers. The probe is evidence of feasibility only: the body still has to arrive through `prove --engine opus --apply` (N5).

### Rollout

1. **PR0:** the evidence snapshot rename (R1), which unblocks pushing the fib branch.
2. **PR1:** the engine (R2-R12).
3. **Deploy:** the ansible session installs the pinned CLI and the token credential (V1, V2).
4. **Use:** `Fib.fib_gcd` and `Fib.gcd_mathlib_form` with `--engine opus` on the fib branch (V3).
5. **First week:** the operator reviews the ledger total and sets `frontier_weekly_usd` (V4).

## Requirements

- **R1.** `[PR0]` `scripts/verify_prove_journal.py` reads each run's module snapshot from `<theorem>-<n>.module.lean.txt` (not `<theorem>-<n>.module.lean`), its docstring and the spec `2026-12-11-fib-qwen4-design.md` (by an amendment to R6 and §2.5) name that file, and `tests/test_verify_prove_journal.py` builds its evidence with that name.
- **R2.** `[PR1]` `worker/claude_engine.py`'s `ClaudeClient.complete` runs exactly `claude -p --output-format json --model <model id> --effort <frontier_effort> --tools "" --no-session-persistence --system-prompt <system text> --setting-sources "" --strict-mcp-config --disable-slash-commands`, writes the prompt on stdin, starts the process in a new session, passes it `CLAUDE_CODE_OAUTH_TOKEN` (the credential file's content), `CLAUDE_CONFIG_DIR=<STATE_DIRECTORY>/claude` and `DISABLE_AUTOUPDATER=1`, and kills its process group when `job.stop` is set or `frontier_timeout_s` passes, polling both at the worker's `POLL_S`.
- **R3.** `[PR1]` `ClaudeClient.complete` returns `Completion` with the reply text from `result`, `usage.output_tokens` as its token count and `total_cost_usd` as its new `cost_usd` field; it raises `FrontierStop` (a `ModelError` subclass) with detail `frontier token rejected: run claude setup-token and redeploy the token` when `is_error` is true and `result` contains `Not logged in` or `api_error_status` is 401, and with detail `frontier usage limit reached` when `api_error_status` is 429 or `is_error` is true and `result` contains `limit`; it raises `ModelError` with at most the first 500 bytes of `result` or stderr for any other non-zero exit, unparsable stdout, `is_error`, or `stop_reason` `refusal`; and `ProveRun` ends the job, with no further attempts, after an attempt that raised `FrontierStop`.
- **R4.** `[PR1]` `worker/settings.json` holds exactly the existing keys plus `frontier_models` = `{"opus": "claude-opus-5-5", "fable": "claude-fable-5-2"}`, `frontier_effort` = `"high"`, `frontier_attempts` = `4`, `frontier_weekly_usd` = `25`, `frontier_timeout_s` = `900` and `frontier_cli_version` = the pinned CLI version string, and `tests/test_worker_service.py` pins those values.
- **R5.** `[PR1]` `/prove` reads an optional `engine` field: absent or `"qwen4"` runs today's path unchanged; `"opus"` or `"fable"` runs `ProveRun` with `ClaudeClient`, the model from `frontier_models` and `frontier_attempts` attempts (a request's `attempts` field caps it); any other value is a 400 naming the allowed values.
- **R6.** `[PR1]` `worker/ledger.py` appends, after every frontier call, one JSON line `{"ts": <UTC ISO-8601>, "engine": <engine>, "model": <model id>, "target": <theorem>, "outcome": <"ok"|"error"|"killed">, "cost_usd": <float>}` to `frontier-ledger.jsonl` in `STATE_DIRECTORY` and never rewrites the file; a call killed at the timeout or by a cancel is charged `KILLED_CALL_USD` = 2.00, and a call that returned with no `total_cost_usd` is charged 0; `spent_this_week(now)` sums `cost_usd` over lines whose `ts` falls in the ISO week of `now` (Monday 00:00 UTC to the next Monday 00:00 UTC), skips an unparsable last line, and raises on any other unparsable line.
- **R7.** `[PR1]` Before its first call a frontier job ends with status `refused`: step `frontier` and detail `frontier engine unavailable: <reason>` when `frontier_ok` is false; step `budget` and detail `weekly frontier budget spent: <spent> of <ceiling> USD` when `spent_this_week` is at or above `frontier_weekly_usd`; step `budget` and detail `frontier ledger unreadable` when `spent_this_week` raises; none of these calls `claude`.
- **R8.** `[PR1]` `GET /health` adds `frontier_cli` (the output of `claude --version`, or `null` when it fails or takes over 10 s) and `frontier_ok`, true only when `frontier_cli` contains `frontier_cli_version` and the token credential file exists and is non-empty.
- **R9.** `[PR1]` Every `prove attempt=` journal line adds `engine=<engine> model=<model id>` (for `qwen4` the model is `settings.model`), every `prove job` line adds `engine=<engine>`, and `scripts/verify_prove_journal.py` prints each `final <theorem>` line as `final <theorem> ok engine=<engine>`, reading a line without `engine=` as `engine=unknown`.
- **R10.** `[PR1]` `scripts/worker_client.py prove` takes `--engine` with the choices `qwen4`, `opus` and `fable`, default `qwen4`, sends it as the request's `engine` field, and for `opus` or `fable` requires `/health`'s `frontier_ok` instead of `model_reachable`.
- **R11.** `[PR1]` A new test file, listed in a shard of `tests/ci_shards.json`, puts a fake `claude` on `PATH` that records its argv and environment and returns canned output, and checks: the exact argv and the three environment entries of R2; a passing proof; a reply with no Lean block; `Not logged in` and a 401 (job stops after one attempt); a 429 (job stops); a refusal; a non-zero exit; unparsable stdout; a timeout and a cancel, each of which kills the process group and writes a `killed` ledger line charged 2.00; the ledger line of R6 for a returned call; the ISO-week boundary (Sunday 23:59:59 UTC and Monday 00:00:00 UTC fall in different weeks); a torn last line (skipped) and a torn earlier line (refusal); the three refusals of R7; the `/health` fields of R8 for a matching version, a different version and a missing token; and the journal fields of R9.
- **R12.** `[PR1]` `worker/README.md` gains a section "The frontier engine" (engines, the argv and environment, the ledger and ceiling, the failure table); `worker/DEPLOY.md` states the pinned CLI, `claude setup-token`, the token delivered as a systemd credential, `CLAUDE_CONFIG_DIR` under `StateDirectory`, `DISABLE_AUTOUPDATER=1` and egress to Anthropic; `docs/adr/0006-*.md` gains an amendment recording the second engine and that the worker now holds one credential, the Ultra token, readable only by the `claude` child.
- **V1.** After the ansible deploy, `/health` on the worker host reports `frontier_ok: true` and `worker_rev` equal to PR1's merge commit, and one `prove` of a fixture-sized target with `--engine opus` makes a real authenticated call through the deployed unit (an attempt with an outcome other than `model_error`).
- **V2.** On the worker host, one `claude -p` call under `systemd-run` with the unit's properties (`--uid=leanworker`, `ProtectSystem=strict`, `PrivateTmp=yes`, `NoNewPrivileges=yes`, the state directory) and the R2 argv and environment returns `is_error: false` and reports cache-creation tokens at or below 2000.
- **V3.** `Fib.fib_gcd` and `Fib.gcd_mathlib_form` are run with `--engine opus`, and each closes, or its evidence shows at least one attempt judged by the build (an outcome other than `model_error`).
- **V4.** After the first week of use the operator reads the ledger's weekly total and sets `frontier_weekly_usd` in a commit.
- **N1.** No `ANTHROPIC_API_KEY`, `apiKeyHelper` or `--bare`: the frontier engine runs only on the operator's Ultra subscription.
- **N2.** The `qwen4` path keeps its model, its 8 attempts and its prompt; its journal lines change only by the added `engine=` and `model=` fields.
- **N3.** No third-party Python package in `worker/` or `scripts/worker_client.py`.
- **N4.** The frontier engine gets no tools: `--tools ""` is always passed, and no MCP server, skill or settings source is loaded.
- **N5.** The session never writes a final proof body; frontier proofs arrive through `prove --apply`, as in spec E's N1.
- **N6.** The token never reaches a Lean step: the sandbox's environment allowlist and `--tmpfs /home` stay unchanged, and the token is not written under `STATE_DIRECTORY`.

## Multi-Lens Review

Reviewed at commit: `bfcc5409be5d9184810c724e33950937c8a529c7` (Step 7 self-review commit, before Step 8 dispatch)

### Goal-Fit

Finding: The deciding question, whether Opus one-shot with no tools and the unchanged `build_prompt` closes `Fib.fib_gcd`, is answered last (V4), after PR0, PR1, the deploy, the login and calibration; it can be answered now with `claude -p` on the operator's login and `worker_client.py check`, at negligible cost. V3 calibration cannot produce a usable ratio: `/usage` is a coarse, account-wide meter shared with every development session, and four easy proofs barely move it. Reads-it: `/health`'s `frontier_spent_week` and `frontier_ceiling` change no decision and persist nowhere; the journal's `cost_usd=` duplicates the ledger. V1-V4 all pass on a frontier engine that produces nothing (V1 is `claude --version`; V4 accepts "open"). Off-lens: `worker_client.py prove` calls `require_healthy(need_model=True)`, so a frontier prove is refused whenever llama-server is down; `ProveRun._judge` reads `settings.max_tokens`, whose meaning for a frontier attempt is unstated. Premise verified: 7 runs, 56 attempts, 55 `no_proof` at the limit.
Assumption: `claude -p` with a subscription login keeps working inside the worker's systemd unit (`ProtectSystem=strict`, home read-only); settled by a `systemd-run` call with the unit's properties, once after login and once after the access token expires.
Disposition: Addressed (operator, 2026-12-12: "Addressed, revise spec"): the feasibility probe ran first (operator: "Probe now") and closed `Fib.fib_gcd` aided and unaided; V3 calibration against `/usage` was dropped for a 25 USD starting ceiling set from the ledger (V4); `/health`'s spend fields and the journal's `cost_usd=` were dropped; V1 now makes a real authenticated call through the unit; a frontier prove requires `frontier_ok`, not `model_reachable` (R10); the frontier token-limit detail keys on `stop_reason` `max_tokens`.

### Ergonomics

Finding: Under `ProtectSystem=strict` (`worker/DEPLOY.md:53`) `leanworker`'s home is read-only, so the CLI cannot save `~/.claude.json` or a refreshed OAuth token; the login works until the first refresh, then every frontier job is `model_error`, `/health` stays green (`frontier_ok` is only `claude --version`), and the fix is an interactive re-login on the worker host. Fix direction: `CLAUDE_CONFIG_DIR` under `STATE_DIRECTORY`, `/health` reporting login state, V2 run under `systemd-run` with the unit's properties. V3 calibration is noise for the same reasons as Goal-Fit; a usage-limit hit from frontier work also lands on the operator's development sessions with no notification (ntfy unused). The spec contradicts itself: the failure table stops the job on a login failure, R3 stops it only on 429, and `ProveRun.attempt` continues after any `ModelError` (`lean_worker.py:618-620`).
Assumption: same as Goal-Fit, with the `systemd-run` probe run immediately and after `expiresAt` in `leanworker`'s `.credentials.json`.
Disposition: Addressed (operator, 2026-12-12: "Addressed, revise spec"): the login is a `claude setup-token` token (operator: "setup-token") passed only to the `claude` child, with `CLAUDE_CONFIG_DIR` under `STATE_DIRECTORY` (R2); V2 runs under `systemd-run` with the unit's properties; `FrontierStop` ends the job on a login or limit failure (R3); calibration dropped as under Goal-Fit; ntfy on a budget or limit refusal left out (one more network dependency), see the Backlog.

### Risk

Finding: Same break as above, measured on the session machine: `~/.claude.json` was written 43 s before the check and `.credentials.json` rotated about 3 h before (`stat`), and the CLI binary carries `EROFS`, `CLAUDE_CONFIG_DIR`, `CLAUDE_CODE_OAUTH_TOKEN` and `setup-token` handling. Fix direction: a long-lived token from `claude setup-token`, passed only to the `claude` child as `CLAUDE_CODE_OAUTH_TOKEN` from a systemd credential or root-owned `EnvironmentFile` (an amendment to ADR-0006's no-credential line); `CLAUDE_CONFIG_DIR` under `STATE_DIRECTORY`; `DISABLE_AUTOUPDATER=1`; `/health` reports the CLI version and refuses one that differs from the pin; V1 replaced by a real one-word call through `ClaudeClient` under the unit. Secondary: the ledger writes no line for a call killed at the timeout (the costliest case) or one that raises; one torn ledger line disables the engine until a hand edit of a never-rewritten file; `Job.cancel()` only shuts down HTTP sockets, so `ClaudeClient` must poll `job.stop` itself (`sandbox.run` forces `stdin=DEVNULL` and cannot be reused); stopping the job on login or limit and carrying `cost_usd` in `Completion` are new plumbing R3 does not name; the verifier should require `engine` opus or fable on a line with `cost_usd` other than `none`. Not raised: prompt injection (operator's own module, no tools, sandboxed checks), slot lock, hygiene test, bwrap exposure of the token (`--clearenv`, `--tmpfs /home`).
Assumption: same as Goal-Fit; a failure on either `systemd-run` probe makes `setup-token` plus `CLAUDE_CODE_OAUTH_TOKEN` a requirement before PR1's deploy.
Disposition: Addressed (operator, 2026-12-12: "Addressed, revise spec"): token via `setup-token` and a systemd credential (R2, R12, N6), `DISABLE_AUTOUPDATER=1` and a pinned CLI version that `/health` checks (R4, R8); V1 is a real call; the ledger charges killed calls 2.00 and skips a torn last line (R6); `ClaudeClient` polls `job.stop` itself (R2); `FrontierStop` and `Completion.cost_usd` are named (R3); the journal's `cost_usd=` was dropped, and a line without `engine=` reads as `unknown` (R9).

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.
