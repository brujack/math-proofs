# Frontier engine for the Lean worker (option A)

- **Date:** 2026-12-12
- **Status:** Approved
- **Approved:** 2026-12-13
- **Related:** ADR-0006 (the Lean worker), spec `2026-12-11-fib-qwen4-design.md` (E), Backlog rows "frontier engine for the hard tier" and "prove evidence snapshots refused by stage 1"

## Problem

The fib campaign (spec E) showed that `qwen4:35b-a3b` writes single Lean steps but never finishes a multi-step proof. `Fib.fib_gcd` stayed open across 7 runs: 56 attempts, 55 of them `no_proof` at the token limit. That was so even with 4 helper statements written by the session. Raising `max_tokens` from 16384 to 24000 (#14) changed nothing.

The operator's decisions (2026-12-12 and 2026-12-13):

- "The goal is the proofs".
- Opus is the default frontier model; Fable only for the extremely hard theorems.
- The budget is the Claude Ultra subscription's weekly allowance, not a per-token API bill.
- Option A: a drop-in engine behind the worker's existing one-shot loop. The agentic prover (option B) is deferred to the harder math-repo projects.
- Engine chosen per request, default `qwen4`.
- A hard weekly ceiling, kept in a file the operator edits on the worker host.
- 4 attempts at effort `high`, each reply capped at 32,000 output tokens.
- A rejected token stops the frontier engine until the worker restarts.
- The worker authenticates with a long-lived token from `claude setup-token`, tested on the worker host at deploy (V2).

## Measurements (2026-12-12 and 2026-12-13)

Unless a row says otherwise, the probes ran on the session machine as the operator's user, logged in to Ultra, with `claude-haiku-5-5` and one call each. That machine and that login are the whole population; the worker host's `leanworker` account, a `setup-token` token and the systemd unit are unmeasured (V2).

| Probe | Result |
| ----- | ------ |
| `claude -p ... --bare` | `"Not logged in · Please run /login"`, exit 1. `--bare` reads only `ANTHROPIC_API_KEY` or `apiKeyHelper`, so a subscription credential rules it out. |
| `claude -p "Reply with the single word ok." --output-format json --tools "" --no-session-persistence` | `result` `ok`; `usage` and `modelUsage` present, with `costUSD` and `costBasis: "list"`; 76,985 cache-creation tokens |
| the same plus `--system-prompt "You are a terse assistant."` | 73,691 cache-creation tokens |
| the same plus `--setting-sources "" --strict-mcp-config --disable-slash-commands` | 597 cache-creation tokens, `total_cost_usd` 0.0001216 |
| `command -v claude` on the worker host | absent; the worker runs as `leanworker` |
| `stat` of `~/.claude.json` and `~/.claude/.credentials.json` | written 43 s and about 3 h before the check: the CLI writes its home on ordinary use and rotates an interactive login's OAuth token |
| `worker/DEPLOY.md:53` | the unit runs `ProtectSystem=strict`; `leanworker`'s home is read-only inside it, and the worker writes only under `STATE_DIRECTORY` |
| `claude --help` and `claude --version` (CLI 2.1.346) | every R2 flag and the `setup-token` command exist; `claude --version` prints `2.1.346 (Claude Code)` |
| an invalid token (`CLAUDE_CODE_OAUTH_TOKEN=sk-ant-oat01-invalid`, empty `CLAUDE_CONFIG_DIR`) | exit 1, JSON on stdout: `is_error: true`, `api_error_status: 401`, `result` `Failed to authenticate. API Error: 401 OAuth access token is invalid.`, `total_cost_usd` 0; the CLI created `backups/`, `projects/` and `sessions/` in the config directory |
| the same with `HOME` a mode-555 directory, under `strace` | no write under `HOME`, no `EROFS`; writes went to the config directory and `/tmp` only (the 401 path; the success path is V2) |
| `claude-fable-5-2`, effort `low`, `Reply with the single word ok.` | `is_error: false`, `result` `ok`, `total_cost_usd` 0.0604: the Fable model id is valid |
| usage-limit messages in the CLI 2.1.346 binary (`strings`) | `You've hit your session limit`, `Usage limit reached`, `Fable limit reached`, `You've hit your fast limit`; whether a `-p` call reports them with `is_error` true is unmeasured |
| `CLAUDE_CODE_MAX_OUTPUT_TOKENS=300`, Haiku, a prompt asking for 2000 words | exit 1, `is_error: true`, `result` `API Error: Claude's response exceeded the 300 output token maximum. To configure this behavior, set the CLAUDE_CODE_MAX_OUTPUT_TOKENS environment variable.`, `num_turns` 4, 1200 output tokens billed: the CLI retries 4 times before giving up, so a capped call bills up to 4 times the cap; across the 4 turns cache writes were 4,566 tokens against 383 in the first, so the retries re-send the partial output |
| feasibility probes, Opus 5.5 (`claude-opus-5-5`) at effort `high` with the R2 flags, replies sent to the deployed worker's `/check` | see "Feasibility probes" below |

## Feasibility probes

Before any engine code, the round 1 and round 2 Goal-Fit questions were settled from the session machine:

- Round 1: can Opus one-shot close `Fib.fib_gcd` at all?
- Round 2: does it reach beyond a Mathlib theorem it may have memorized?

The setup:

- `claude -p` with the R2 flags, Opus 5.5 at `high`, the worker's real `build_prompt` text.
- Up to 4 attempts, with the `/check` verdict fed back as the previous proof's feedback.
- Each reply checked by the deployed worker's `/check` (worker rev 15b8fca), which never writes the tree.

The prompts, replies and verdicts are in `docs/superpowers/specs/2026-12-12-frontier-engine/`.

| Run | Module sent | Result | Cost (list) |
| --- | ----------- | ------ | ----------- |
| `aided/` | `fib/Fib/Basic.lean` at 0a93bcf, with the session's 6 helper statements | `Fib.fib_gcd` closed at attempt 1 (14 s, 1518 output tokens), a 5-line Euclid induction citing `Fib.gcd_fib_mod` | $0.0686 |
| `unaided/` | only the imports and `Fib.fib_gcd` | Attempts 1 and 2 refused `forbidden`: they cited `Nat.fib_gcd`, then `Nat.gcd_fib_add_mul_self`. Attempt 3 refused `build`. Attempt 4 closed: it stated and proved its own coprimality, addition formula, gcd step and k-fold step, then the Euclid induction (about 80 s in all). | $0.2583 |
| `euclid-euler/` | a scratch module with the Euler half of Euclid–Euler: `∀ n, Even n → Nat.Perfect n → ∃ k, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1)`. The result is in Mathlib's `Archive` only, which no project here can import. | closed at attempt 1 (111 s, 13,670 output tokens), an 83-line proof that passed every worker check | $0.2856 |

The same `Fib.fib_gcd` stayed open for qwen4 in 56 attempts, even with the 6 helpers. The probes are evidence of feasibility only: a body still has to arrive through `prove --engine opus --apply` (N5).

## Design

### Components

- **`worker/claude_engine.py`** (new, standard library only). `ClaudeClient` has `ModelClient`'s interface, `complete(job, prompt, number) -> Completion`.
  - It starts `claude` with the argv of R2 in a new session and writes the prompt on stdin.
  - It polls `job.stop` and the deadline every `POLL_S`, killing the process group on either. `Job.cancel()` today only shuts down HTTP sockets, and `sandbox.run` forces `stdin=DEVNULL`, so neither can be reused.
  - The child's environment is the worker's, plus `CLAUDE_CODE_OAUTH_TOKEN` (read from the systemd credential at call time), `CLAUDE_CONFIG_DIR=$STATE_DIRECTORY/claude`, `DISABLE_AUTOUPDATER=1` and `CLAUDE_CODE_MAX_OUTPUT_TOKENS=<frontier_max_output_tokens>`. No other process gets the token.
- **`Completion`** gains `cost_usd` and `stop_reason` (`None` for `qwen4`).
- **`FrontierStop`**, a `ModelError` subclass raised for a token or limit failure. The attempt is recorded as `model_error`, and `ProveRun` then ends the job with status `refused`, step `frontier`. A token `FrontierStop` also sets an in-memory latch that keeps `frontier_ok` false until the worker restarts; a new token only loads at a restart anyway (`LoadCredential`).
- **A reply over the output cap** comes back as an error naming the `output token maximum`; it is an ordinary `no_proof` attempt whose detail asks for a shorter proof.
- **`worker/ledger.py`** (new): append-only `frontier-ledger.jsonl` in `STATE_DIRECTORY`.
  - Each call writes a `start` line before it and an `end` line after it.
  - A `start` with no matching `end` anywhere in the file (a timeout, a cancel, a worker restart or a crash) is charged `UNFINISHED_CALL_USD`, 4.20: a capped call bills at most 4 times 32,000 output tokens (about $2.56 at Opus's list price), and its retries re-send the partial output, up to about 192,000 more cache-write tokens (about $1.54).
  - Before each append, a file that does not end in a newline gets one, so a torn line stays one line. A line that does not parse is charged 4.20 once, to the week of the last parsable line before it (the current week when there is none), and skipped, so the ledger never locks the engine out. A torn `end` line is therefore charged twice, which errs high.
- **The weekly ceiling** is the number in `$STATE_DIRECTORY/frontier-weekly-usd`, read at the start of each frontier job. When the file is missing the ceiling is 25; when it does not parse as a non-negative number the job is refused. The operator changes it on the worker host with one command, with no commit, deploy or restart.
- **`worker/settings.json`** gains the frontier keys of R4.
- **`worker/lean_worker.py`:**
  - `/prove` takes `engine`: `qwen4` (the default) is today's path, unchanged.
  - `opus` or `fable` checks `frontier_ok` and the ceiling, then runs `ProveRun` with `ClaudeClient` and `frontier_attempts`.
  - `/health` adds `frontier_ok`, `frontier_reason`, `frontier_cli`, `frontier_spent_week` and `frontier_ceiling`.
- **`scripts/worker_client.py`**: `prove ... --engine qwen4|opus|fable`. A frontier prove requires `frontier_ok`, not `model_reachable`. `health` prints the frontier fields.
- **Journal and verifier**:
  - Attempt and job lines gain `engine=`; attempt lines gain `model=`.
  - The verifier prints the engine per theorem; a line without `engine=` reads as `unknown`, never `qwen4`.
  - A job that ends `refused`, step `frontier`, is a refused run, as today.
- **Outside this repo** (terraform_ansible, the ansible session):
  - the pinned `claude` CLI on the worker host;
  - the token delivered root-owned as a systemd credential (`LoadCredential=claude-token:<path>`);
  - `ReadWritePaths` covering nothing beyond `StateDirectory`;
  - egress to Anthropic.
  - The operator runs `claude setup-token` once, in his own terminal, and puts the token in the role's vault.

### One frontier job

1. Request validation, preflight, the citation ban and `locate` run as today.
2. If `frontier_ok` is false, the job ends `refused`, step `frontier`.
3. Before every attempt, not only the first: if the ledger's spend for the ISO week is at or above the ceiling, or the ceiling file does not parse, the job ends `refused`, step `budget`, keeping the attempts already made. None of these refusals calls `claude`.
4. Up to `frontier_attempts` attempts, one at a time. Each sends `build_prompt`'s text (unchanged) between a ledger `start` and `end` line, and judges the reply exactly as today, carrying the feedback into the next prompt. `FrontierStop` ends the job `refused`, step `frontier`.

### Failures

| Failure | Outcome |
| ------- | ------- |
| token missing, rejected, revoked or expired (`is_error` with `Not logged in` or `revoked`, or `api_error_status` 401) | `FrontierStop`: attempt `model_error`, job `refused`, step `frontier`, detail `frontier token rejected: run claude setup-token, redeploy the token and restart the worker`; `/health` `frontier_ok` false until the worker restarts |
| usage or rate limit (`api_error_status` 429, or `is_error` with `limit` in `result`) | `FrontierStop`: attempt `model_error`, job `refused`, step `frontier`, detail `frontier usage limit reached` |
| reply over the output cap (`is_error` with `output token maximum` in `result`) | `no_proof`, detail `the reply exceeded the 32000-token cap without a proof; reply with a shorter proof in one ```lean block`; the job continues |
| non-zero exit, unparsable JSON, other `is_error`, or `stop_reason` `refusal` | `model_error` with at most the first 500 bytes of `result` or stderr; the job continues |
| `frontier_timeout_s` passes, or the client disconnects | process group killed; the unfinished call charged 4.20; `model_error` (timeout) or cancel (disconnect) |
| `claude --version`'s first word is not `frontier_cli_version`, or the token credential is missing or empty | `/health` `frontier_ok` false with the reason; frontier jobs refused at step `frontier` |

### The weekly ceiling

The ledger records `total_cost_usd` as claude reports it, a list-price figure. Ultra's meter is not readable by a program, and it is shared with every development session, so no calibration against `/usage` is attempted. The ceiling starts at 25 USD, which bounds the first week's damage. The probes measured $0.07 to $0.29 for a closed theorem. The operator reads `frontier_spent_week` from `worker_client.py health` and raises the ceiling on the host. The worker's week is the ISO week, Monday 00:00 UTC; Ultra's reset moment may differ.

### Rollout

1. **PR0:** the evidence snapshot rename (R1), which unblocks pushing the fib branch.
2. **PR1:** the engine (R2-R13).
3. **Deploy:** the ansible session installs the pinned CLI and the token credential (V1, V2).
4. **Use:** `Fib.fib_gcd` and `Fib.gcd_mathlib_form` with `--engine opus` on the fib branch (V3).

## Requirements

- **R1.** `[PR0]` `scripts/verify_prove_journal.py` reads each run's module snapshot from `<theorem>-<n>.module.lean.txt` (not `<theorem>-<n>.module.lean`), its docstring and the spec `2026-12-11-fib-qwen4-design.md` (by an amendment to R6 and §2.5) name that file, and `tests/test_verify_prove_journal.py` builds its evidence with that name.
- **R2.** `[PR1]` `worker/claude_engine.py`'s `ClaudeClient.complete` runs exactly `claude -p --output-format json --model <model id> --effort <frontier_effort> --tools "" --no-session-persistence --system-prompt <system text> --setting-sources "" --strict-mcp-config --disable-slash-commands`, writes the prompt on stdin, starts the process in a new session with its working directory `<STATE_DIRECTORY>/claude-cwd` (an empty directory the worker creates), passes it `CLAUDE_CODE_OAUTH_TOKEN` (the content of the systemd credential file `$CREDENTIALS_DIRECTORY/claude-token`), `CLAUDE_CONFIG_DIR=<STATE_DIRECTORY>/claude`, `DISABLE_AUTOUPDATER=1` and `CLAUDE_CODE_MAX_OUTPUT_TOKENS=<frontier_max_output_tokens>`, and kills its process group when `job.stop` is set or `frontier_timeout_s` passes, polling both at the worker's `POLL_S`.
- **R3.** `[PR1]` `ClaudeClient.complete` returns `Completion` with the reply text from `result`, `usage.output_tokens` as its token count, `total_cost_usd` as its new `cost_usd` field and `stop_reason` as its new `stop_reason` field; it raises `FrontierStop` (a `ModelError` subclass) with detail `frontier token rejected: run claude setup-token, redeploy the token and restart the worker` when `is_error` is true and `result` contains `Not logged in` or `revoked`, or `api_error_status` is 401, and with detail `frontier usage limit reached` when `api_error_status` is 429, or `is_error` is true and `result` contains `limit`, or, whatever `is_error` says, `result` contains `You've hit your`, `Usage limit reached` or `limit reached`; it returns a `Completion` with empty text, the reported cost and `stop_reason` `output_cap` when `is_error` is true and `result` contains `output token maximum`; it raises `ModelError` with at most the first 500 bytes of `result` or stderr for any other non-zero exit, unparsable stdout, `is_error`, or `stop_reason` `refusal`.
- **R4.** `[PR1]` `worker/settings.json` holds exactly the existing keys plus `frontier_models` = `{"opus": "claude-opus-5-5", "fable": "claude-fable-5-2"}`, `frontier_effort` = `"high"`, `frontier_attempts` = `4`, `frontier_timeout_s` = `1200`, `frontier_max_output_tokens` = `32000` and `frontier_cli_version` = `"2.1.346"`, and `tests/test_worker_service.py` pins those values.
- **R5.** `[PR1]` `/prove` reads an optional `engine` field: absent or `"qwen4"` runs today's path unchanged; `"opus"` or `"fable"` runs `ProveRun` with `ClaudeClient`, the model from `frontier_models` and `frontier_attempts` attempts (a request's `attempts` field caps it), one at a time whatever `parallel_attempts` says; any other value is a 400 naming the allowed values.
- **R6.** `[PR1]` `worker/ledger.py` appends to `frontier-ledger.jsonl` in `STATE_DIRECTORY`, never rewriting it: before each frontier call `{"event": "start", "id": <uuid4 hex>, "ts": <UTC ISO-8601>, "engine": <engine>, "model": <model id>, "target": <theorem>}`, and after it `{"event": "end", "id": <same id>, "ts": <UTC ISO-8601>, "outcome": <"ok"|"error">, "cost_usd": <total_cost_usd, or 4.20 when the output holds no numeric total_cost_usd>}`, and a call whose process group is killed writes no `end` line; before each append it writes a newline when the file is non-empty and does not end in one; `spent_this_week(now)` sums, over lines whose `ts` falls in the ISO week of `now` (Monday 00:00 UTC to the next Monday 00:00 UTC), each `end` line's `cost_usd` and 4.20 for each `start` line with no `end` line of the same `id` anywhere in the file, plus 4.20 for each line that does not parse, charged to the week of the last parsable line before it (the current week when there is none).
- **R7.** `[PR1]` Before each attempt, the first included, a frontier job ends with status `refused` and no further `claude` call, keeping the attempts already made: step `frontier` and detail `frontier engine unavailable: <frontier_reason>` when `frontier_ok` is false; step `budget` and detail `weekly frontier budget spent: <spent> of <ceiling> USD` when `spent_this_week` is at or above the ceiling; step `budget` and detail `frontier ceiling unreadable` when `$STATE_DIRECTORY/frontier-weekly-usd` exists and does not parse as a finite non-negative decimal number; the ceiling is that file's number, or 25 when the file is absent.
- **R8.** `[PR1]` An attempt that raised `FrontierStop` is recorded with outcome `model_error`; `ProveRun` then makes no further attempt and the job ends with status `refused`, step `frontier` and the `FrontierStop` detail, its `prove job` line saying `status=refused`; a token `FrontierStop` sets `frontier_ok` false with `frontier_reason` `token rejected` until the worker process restarts.
- **R9.** `[PR1]` `GET /health` adds `frontier_cli` (the output of `claude --version`, or `null` when it fails or takes over 10 s), `frontier_ok` (true only when the first whitespace-separated word of `frontier_cli` equals `frontier_cli_version`, the credential file is non-empty and no token `FrontierStop` is outstanding), `frontier_reason` (`null` when `frontier_ok`, otherwise one of `cli version`, `no token`, `token rejected`), `frontier_spent_week` and `frontier_ceiling` (the ceiling in USD, or `null` when the ceiling file does not parse); `scripts/worker_client.py health` prints all five.
- **R10.** `[PR1]` Every `prove attempt=` journal line adds `engine=<engine> model=<model id>` (for `qwen4` the model is `settings.model`), every `prove job` line adds `engine=<engine>`, and `scripts/verify_prove_journal.py` prints each `final <theorem>` line as `final <theorem> ok engine=<engine>`, taking `<engine>` from the passing attempt line whose `proof_sha256` matches the body, and reading a line without `engine=` as `engine=unknown`.
- **R11.** `[PR1]` `scripts/worker_client.py prove` takes `--engine` with the choices `qwen4`, `opus` and `fable`, default `qwen4`, sends it as the request's `engine` field, and for `opus` or `fable` requires `/health`'s `frontier_ok` instead of `model_reachable`, printing `frontier engine unavailable: <frontier_reason>` and exiting 8 when it is false; and `worker/lean_worker.py`'s `_judge` never applies the `settings.max_tokens` token-limit detail to a frontier attempt, and gives a frontier attempt whose `stop_reason` is `output_cap` the outcome `no_proof` with detail `the reply exceeded the <frontier_max_output_tokens>-token cap without a proof; reply with a shorter proof in one ```lean block`.
- **R12.** `[PR1]` A new test file, listed in a shard of `tests/ci_shards.json`, puts a fake `claude` on `PATH` that records its argv and environment and returns canned output, and checks: the exact argv and the three environment entries of R2; a passing proof; a reply with no Lean block; `Not logged in`, `revoked` and a 401 (one attempt recorded `model_error`, then `refused` step `frontier`, then `frontier_ok` false on this worker and true again on a new worker instance over the same state directory); a reply over the output cap (`no_proof` with the cap detail, the job continuing); a 429, and each of the three measured limit messages with `is_error` false (one attempt, then `refused`); a refusal; a non-zero exit; unparsable stdout; a timeout and a cancel, with a fake `claude` that forks a grandchild, each of which kills the grandchild too and leaves a `start` line with no `end`, charged 4.20; a non-zero exit with unparsable stdout (an `end` line charged 4.20); spend crossing the ceiling after attempt 1 (attempt 2 makes no call, the job ends `refused`, step `budget`, with attempt 1 kept); a frontier reply of 30,000 output tokens with no Lean block (`no_proof` without the `max_tokens` detail); `parallel_attempts` 2 (frontier attempts still one at a time); the `start` and `end` lines of a returned call; a torn last line followed by a new append (two separate lines, the torn one charged 4.20 to the week of the line before it, no refusal); the ISO-week boundary (Sunday 23:59:59 UTC and Monday 00:00:00 UTC fall in different weeks); the ceiling file absent (25), present, and unparsable (refusal); the refusals of R7; the `/health` fields of R9 for a matching version, `2.1.34` against `2.1.346 (Claude Code)` (not ok), and a missing token; and the journal fields of R10, including a campaign whose theorems closed under different engines.
- **R13.** `[PR1]` `worker/README.md` gains a section "The frontier engine" (engines, the argv and environment, the ledger and ceiling file with the command that sets it (`echo 50 | sudo -u leanworker tee $STATE_DIRECTORY/frontier-weekly-usd`), the failure table); `worker/DEPLOY.md` states the pinned CLI, `claude setup-token`, the token delivered as a systemd credential, `CLAUDE_CONFIG_DIR` under `StateDirectory`, `DISABLE_AUTOUPDATER=1`, `CLAUDE_CODE_MAX_OUTPUT_TOKENS`, egress to Anthropic, that deploying a new token restarts the unit, and that a CLI upgrade changes `frontier_cli_version` and the role's pin together; `docs/adr/0006-*.md` gains an amendment recording the second engine, that the worker now holds one credential, the Ultra token, which it passes only to the `claude` child, and that frontier engines are open to the same LAN as `/prove` with the weekly ceiling as their only bound (operator, 2026-12-13: "Accept the risk").
- **V1.** After the ansible deploy, `worker_client.py health` on the worker host reports `frontier_ok: true` and `worker_rev` equal to PR1's merge commit, and one `prove` with `--engine opus` makes a real call through the deployed unit whose attempt outcome is not in `NO_PROOF_OUTCOMES` (`no_proof`, `model_error`).
- **V2.** Before PR1's deploy, on the worker host, one `claude -p` call under `systemd-run` with the unit's properties (`--uid=leanworker`, `ProtectSystem=strict`, `PrivateTmp=yes`, `NoNewPrivileges=yes`, the state directory, `LoadCredential=claude-token:<path>`), the R2 argv, environment and working directory and the prompt `Reply with the single word ok.` returns `is_error: false` and `result` `ok` with cache-creation tokens at or below 2000; afterwards `grep -rl` for the token's first 16 characters under `STATE_DIRECTORY` finds nothing.
- **V3.** `Fib.fib_gcd` closes through `worker_client.py prove fib Fib.fib_gcd --engine opus --apply`, and `scripts/verify_prove_journal.py` prints `final Fib.fib_gcd ok engine=opus`.
- **N1.** No `ANTHROPIC_API_KEY`, `apiKeyHelper` or `--bare`: the frontier engine runs only on the operator's Ultra subscription.
- **N2.** The `qwen4` path keeps its model, its 8 attempts and its prompt; its journal lines change only by the added `engine=` and `model=` fields.
- **N3.** No third-party Python package in `worker/` or `scripts/worker_client.py`.
- **N4.** The frontier engine gets no tools: `--tools ""` is always passed, and no MCP server, skill or settings source is loaded.
- **N5.** The session never writes a final proof body; frontier proofs arrive through `prove --apply`, as in spec E's N1.
- **N6.** The token never reaches a Lean step: the sandbox's environment allowlist and `--tmpfs /home` stay unchanged.

## Amendments

- R3 -> `ClaudeClient.complete` returns `Completion` with the reply text from `result`, `usage.output_tokens` as its token count, `total_cost_usd` as its new `cost_usd` field (`None` unless it is a finite, non-negative number that is not a boolean) and `stop_reason` as its new `stop_reason` field; it raises `FrontierStop` (a `ModelError` subclass) with detail `frontier token rejected: run claude setup-token, redeploy the token and restart the worker` when `is_error` is true and `result` contains `Not logged in` or `revoked`, or `api_error_status` is 401, and with detail `frontier usage limit reached` when `api_error_status` is 429, or `is_error` is true and `result` contains `limit`, or `is_error` is false and `result`, stripped, starts with `You've hit your`, `Usage limit reached` or `Fable limit reached`; it returns a `Completion` with empty text, the reported cost and `stop_reason` `output_cap` when `is_error` is true and `result` contains `output token maximum`; it raises `ModelError` with at most the first 500 bytes of `result` or stderr for any other non-zero exit, unparsable stdout, `is_error`, or `stop_reason` `refusal`; every `ModelError` it raises after stdout parsed as a JSON object carries that `cost_usd` too. — the PR1 Task 1 code-quality review (2026-12-13) showed a reply whose Lean comment read `limit reached` classified as a usage limit, throwing away a possible proof; the CLI's measured limit messages start with those three strings; and an error reply's reported cost was dropped, so the ledger could not charge it; operator decision "Match at the start".
- R7 -> Before each attempt, the first included, a frontier job ends with status `refused` and no further `claude` call, keeping the attempts already made: step `frontier` and detail `frontier engine unavailable: <frontier_reason>` when `frontier_ok` is false; step `budget` and detail `weekly frontier budget spent: <spent> of <ceiling> USD` when `spent_this_week` is at or above the ceiling; step `budget` and detail `frontier ceiling unreadable` when `$STATE_DIRECTORY/frontier-weekly-usd` exists and does not parse as a finite non-negative decimal number; step `budget` and detail `frontier ledger unreadable` when reading `frontier-ledger.jsonl` fails for any reason other than the file being absent; the ceiling is that file's number, or 25 when the file is absent. — PR1 branch code review (2026-12-13): an unreadable ledger (a directory, a permission error) escaped as an uncaught OSError, turning /health into a 500 and blocking qwen4 jobs too; the refusal and a null frontier_spent_week keep it contained.
- R9 -> `GET /health` adds `frontier_cli` (the output of `claude --version`, or `null` when it fails or takes over 10 s), `frontier_ok` (true only when the first whitespace-separated word of `frontier_cli` equals `frontier_cli_version`, the credential file is non-empty and no token `FrontierStop` is outstanding), `frontier_reason` (`null` when `frontier_ok`, otherwise one of `cli version`, `no token`, `token rejected`), `frontier_spent_week` (`null` when the ledger cannot be read) and `frontier_ceiling` (the ceiling in USD, or `null` when the ceiling file does not parse); `scripts/worker_client.py health` prints all five. — same review: /health must not fail on an unreadable ledger.
- finding R12 (2026-12-13, PR1, reviewer A): DIFFERS — The new tests (test_claude_engine.py, test_frontier_ledger.py, test_worker_frontier.py, sharded in worker-lookup) cover most items, but several are not exercised as stated: `revoked` and the three is_error-false limit messages are only classified at the client level (ClassifyTest), never run through a job asserting one attempt then `refused` (the job-level FrontierStopTest covers only a combined Not-logged-in+401 reply and a 429); the worker-level cancel and timeout tests (CancelledCallTest, TimeoutLedgerTest) use a fake with no forked grandchild and do not assert the unmatched start is charged 4.20, while the grandchild-killing KillTest has no ledger; and no test runs a non-zero exit with unparsable stdout through a job to assert an `end` line charged 4.20 (only ledger.end(None) and the client's cost_usd None are tested separately).
- R12 reviewed: fixed by "fix(review): job-level frontier tests; keep a paid proof" (JobLevelStopTest runs `revoked`, the three limit messages with is_error false, a non-zero exit with unparsable stdout, and a timeout and a cancel that each kill a forked grandchild with the unfinished start charged 4.20, all through a whole job)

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

### Round 2 (reviewed at `e6c2af37df9bd50861e3cd39ccab9b39d295eebb`)

#### Goal-Fit

Finding: V1 and V3 still passed on an engine that returns empty replies: an empty `result` is `no_proof`, which is "an outcome other than `model_error`", and V3 contradicted itself ("judged by the build" while admitting `no_proof`) and still accepted "open". The `fable` entry is near decoration (no rollout step uses it). Premise verified: the probe costs and verdicts match the evidence files; every fib helper is proved, so the aided closure rests on no unproved lemma.
Assumption: option A has a target after fib; the `fib_gcd` probe target is a Mathlib theorem Opus may have memorized. Settled on 2026-12-13 by the Euclid–Euler probe (`euclid-euler/`): closed at attempt 1, a result outside importable Mathlib.
Disposition: Addressed (operator, 2026-12-13: "Addressed, full round 3"): V1 requires an outcome outside `NO_PROOF_OUTCOMES` and V3 requires `Fib.fib_gcd` to close through `prove --engine opus --apply` with `final Fib.fib_gcd ok engine=opus`; the Euclid–Euler probe recorded as a feasibility row; `fable` kept by the operator's decision ("Fable only for the extremely hard").

#### Ergonomics

Finding: Raising the ceiling took a math-proofs PR, a terraform_ansible role PR, a deploy and a worker restart, and the round 1 revision had removed the only view of spend before refusal. The CLI version pin couples two repos and R8's "contains" matched `2.1.34` to `2.1.346`. A cancel was charged 2.00, 8 to 30 times a whole probe job. An expired token stays invisible until a job fails. Premise verified: every R2 flag and `setup-token` exist on CLI 2.1.346; `claude --version` returns at once.
Assumption: a `setup-token` token in `CLAUDE_CODE_OAUTH_TOKEN` runs `claude -p` headless from an empty, never-onboarded `CLAUDE_CONFIG_DIR` with a read-only home; settled only by V2 on the worker host.
Disposition: Addressed (operator, 2026-12-13: "Addressed, full round 3"): the ceiling moved to `$STATE_DIRECTORY/frontier-weekly-usd`, read per job (operator: "File in the state dir"), and `frontier_spent_week` and `frontier_ceiling` restored on `/health` and `worker_client.py health` (R7, R9); unfinished calls charged 0.50, above the costliest probe call (R6); the version check compares the first word for equality (R9); a rejected token makes `frontier_ok` false until a later call succeeds (R8); the token test stays at deploy (operator: "Only at deploy (V2)").

#### Risk

Finding: The torn-line rule failed on its own case: a torn fragment with no newline merges with the next append, is skipped while last, then refuses every job once it is not last, and R11's test pinned that bug. A call killed by a worker restart wrote no ledger line. `FrontierStop`'s end state was unspecified (an `open` job with one `model_error`, or a 500), and `frontier_ok` stayed true after a 401. V1 and V3 passed on empty replies; V2's 2000-token bound did not fix its prompt and left out `LoadCredential`. N6's "not written under STATE_DIRECTORY" was untested. The token-limit detail had no requirement. Premise verified: the CLI binary carries `OAuth token revoked · Please run /login`, which does not contain `Not logged in`.
Assumption: same as Ergonomics.
Disposition: Addressed (operator, 2026-12-13: "Addressed, full round 3"): the ledger writes `start` and `end` lines, guards a missing final newline, and charges and skips an unparsable line instead of refusing (R6); a `start` with no `end` is charged 0.50 (R6); `FrontierStop` ends the job `refused`, step `frontier` (R8); V2 fixes its prompt and result, uses `LoadCredential`, and greps `STATE_DIRECTORY` for the token (V2); the token-limit detail is in R11.

### Round 3 (reviewed at `d6a179d1de00f798adbc92b87bd92b6ade9ad9c3`)

#### Goal-Fit

Finding: Nothing capped frontier output: Opus allows 128,000 output tokens, about 1,040 s at the measured 123 tokens/s, so a long reply was killed at the 900 s timeout (about $2.20 list) rather than stopped, the 0.50 unfinished charge was about 4.5 times low, and the `max_tokens` feedback path could never fire; `_judge` would also print qwen4's 24000 and compare thinking-inclusive token counts against it. R11 put the `_judge` change in the wrong file. Premise verified: all six probe calls ended `end_turn`, and their costs match the spec.
Assumption: frontier calls on harder targets stay near the probe costs; settled in part by the output cap, which bounds a call whatever the target.
Disposition: Addressed (operator, 2026-12-13: "Cap 32000"; "Addressed, then external review"): `CLAUDE_CODE_MAX_OUTPUT_TOKENS=32000` passed to the child (R2, R4), measured to return an `output token maximum` error after 4 internal tries, so a capped call bills at most about 128,000 tokens (about $2.56); `frontier_timeout_s` raised to 1200; the unfinished charge is 2.60; a capped reply is `no_proof` with a cap detail, set in `worker/lean_worker.py`'s `_judge` (R3, R11).

#### Ergonomics

Finding: The round 2 `frontier_ok` latch could never clear: R7 refused every frontier job before any call while it was set, so the "later frontier call" R8 waited for never happened, and the token detail did not say a restart was needed. The client's message on `frontier_ok` false was unspecified; a bad ceiling file was invisible in `health`; `inf` parsed as a ceiling; the ceiling's write command was unnamed. Premise verified: every R2 flag exists on CLI 2.1.346; the probe costs match.
Assumption: a rejected token returns JSON the worker can classify; measured on 2026-12-13 with an invalid token: JSON, `is_error: true`, `api_error_status: 401`.
Disposition: Addressed (operator, 2026-12-13: "Restart clears it"; "Addressed, then external review"): the latch clears only when the worker restarts, the detail says so, and deploying a token restarts the unit (R8, R13); the client prints `frontier engine unavailable: <frontier_reason>` and exits 8 (R11); `frontier_ceiling` is `null` for a bad file (R9); the ceiling must be a finite non-negative decimal (R7); the write command is in R13.

#### Risk

Finding: Same latch defect. V1 could pass with no model output if a `FrontierStop` attempt were journaled as anything but `model_error`. R6 did not say which week an unparsable line, which has no `ts`, is charged to. R11 named the wrong file for `_judge`. The verifier's engine source for mixed-engine campaigns was open. No R contradicts an N. Premise verified: `claude --version` writes nothing with a mode-555 `HOME`.
Assumption: with `CLAUDE_CONFIG_DIR` set, `claude -p` writes nothing outside it; measured on 2026-12-13 for the 401 path under `strace` with a mode-555 `HOME`: no write under `HOME`, no `EROFS`; the success path is V2.
Disposition: Addressed (operator, 2026-12-13: "Addressed, then external review"): a `FrontierStop` attempt is recorded `model_error` (R8); an unparsable line is charged 2.60 once, to the week of the last parsable line before it, and `start`/`end` matching spans the whole file (R6); `_judge` is in `worker/lean_worker.py` (R11); the verifier takes the engine from the passing attempt line whose hash matches (R10).

Stopped: the operator chose the external review loop after round 3 ("Addressed, then external review"); round 3's findings were smaller than round 2's.

## External Review

### Round 1 (reviewed at `f16cb22aea1c0681b12f91c773333fb37062f54b`)

Report: [round1.md](2026-12-12-frontier-engine-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | R6: `end` outcomes are `ok` and `error`; a killed call writes no `end` line; an `end` with no numeric `total_cost_usd` carries the unfinished charge; R12 tests a non-zero exit with unparsable stdout | unjudged | accepted (operator, 2026-12-13: "Accept all as resolved") |
| F1.2 | Fixed | R7 and "One frontier job" step 3: the ceiling is checked before every attempt, and a refusal keeps the earlier attempts; R12 tests spend crossing the ceiling after attempt 1 | unjudged | accepted (operator, 2026-12-13: "Accept all as resolved") |
| F1.3 | Fixed | operator decision 2026-12-13, "Accept the risk": R13's ADR-0006 amendment records that frontier engines are open to the same LAN as `/prove`, bounded only by the weekly ceiling | unjudged | accepted (operator, 2026-12-13: "Accept all as resolved") |
| F1.4 | Fixed | R11: `_judge` never applies the `settings.max_tokens` detail to a frontier attempt; R12 tests a 30,000-token frontier reply with no Lean block | unjudged | accepted (operator, 2026-12-13: "Accept all as resolved") |
| F1.5 | Fixed | R5: frontier attempts run one at a time whatever `parallel_attempts` says; R12 tests `parallel_attempts` 2 | unjudged | accepted (operator, 2026-12-13: "Accept all as resolved") |
| F1.6 | Fixed | measured: `strings` on the CLI 2.1.346 binary shows `You've hit your session limit`, `Usage limit reached`, `Fable limit reached`, `You've hit your fast limit`; R3 now classifies `You've hit your`, `Usage limit reached` or `limit reached` in `result` as a limit stop whatever `is_error` says, and R12 tests each with `is_error` false | unjudged | accepted (operator, 2026-12-13: "Accept all as resolved") |
| F1.7 | Fixed | measured: the Haiku cap probe (`CLAUDE_CODE_MAX_OUTPUT_TOKENS=300`, CLI 2.1.346, session machine) billed 4,566 cache-write tokens over its 4 turns against 383 in the first, so the retries re-send the partial output; the unfinished charge rises to 4.20 (128,000 output tokens plus up to 192,000 re-sent cache-write tokens at Opus list prices) | unjudged | accepted (operator, 2026-12-13: "Accept all as resolved") |
| F1.8 | Fixed | R2: the child runs in an empty `<STATE_DIRECTORY>/claude-cwd`; V2 uses the same working directory | unjudged | accepted (operator, 2026-12-13: "Accept all as resolved") |
| F1.9 | Fixed | R12: the fake `claude` forks a grandchild and the timeout and cancel tests assert it is gone; the limit tests use the three measured messages | unjudged | accepted (operator, 2026-12-13: "Accept all as resolved") |
| F1.10 | Measured | `claude -p --model claude-fable-5-2 --effort low` with the R2 flags, `Reply with the single word ok.`, CLI 2.1.346, session machine: `is_error: false`, `result` `ok`, `total_cost_usd` 0.0604, `modelUsage` key `claude-fable-5-2` | unjudged | accepted (operator, 2026-12-13: "Accept all as resolved") |

Stopped: reviewer recommended stopping in round 1

## Spec alignment (2026-12-13, PR1)

- spec: docs/superpowers/specs/2026-12-12-frontier-engine-design.md
- anchor: f073b998bca6bd0df522c057d8da998d8f1ba84e
- in scope: R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13
- out of scope: R1

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |

### Reviewed

- R12 reviewed: fixed by "fix(review): job-level frontier tests; keep a paid proof" (JobLevelStopTest runs `revoked`, the three limit messages with is_error false, a non-zero exit with unparsable stdout, and a timeout and a cancel that each kill a forked grandchild with the unfinished start charged 4.20, all through a whole job)

### Verifications

- V1: no evidence recorded
- V2: no evidence recorded
- V3: no evidence recorded
