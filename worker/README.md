# worker

The Lean worker: a stdlib-only HTTP service that checks a candidate proof of one theorem, and can ask for proofs from a local model or, per request, a frontier model through `claude -p` (see "The frontier engine"). A `pass` certifies the target theorem only. It is off the merge path: CI never calls a deployed worker, and anything the worker closes still has to pass `make fidelity` and `make check-proofs`.

Design: `docs/superpowers/specs/2026-12-08-euclid-and-lean-worker-design.md`. Decisions: ADR-0006. Deployment: `DEPLOY.md`.

## Files

| File             | Role                                                                            |
| ---------------- | ------------------------------------------------------------------------------- |
| `lean_worker.py` | The service and the `sandbox-probe` entry point                                 |
| `pipeline.py`    | Request validation, pre-flight, and the pre-pass, build, unpack and check steps |
| `sandbox.py`     | The bwrap argv, the sized tmpfs mounts, the tar unpack and the self-test        |
| `claude_engine.py` | The frontier engine's `claude` client                                         |
| `ledger.py`      | The frontier ledger and the weekly ceiling                                      |
| `settings.json`  | Model and timeout settings                                                      |
| `DEPLOY.md`      | The contract the Ansible role follows                                           |

## Running

The unit starts `lean_worker.py` with no arguments. It reads:

| Variable                | Default                 | Meaning                                                                                                                                                                                                                                                                            |
| ----------------------- | ----------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `LEAN_WORKER_BIND`      | `127.0.0.1:8082`        | `<host>:<port>` to listen on                                                                                                                                                                                                                                                       |
| `LEAN_WORKER_MODEL_URL` | `http://127.0.0.1:8081` | The llama-server base URL                                                                                                                                                                                                                                                          |
| `STATE_DIRECTORY`       | none; required          | The only place the worker writes. systemd sets it from `StateDirectory=`, possibly as a colon-separated list, and the worker uses the first entry. When it is unset the worker exits with status 2 and prints `STATE_DIRECTORY is not set (systemd sets it from StateDirectory=)`. |

Before it serves, the worker runs the sandbox self-test once, then the lookup probe once (see "The lookup probe"). It then repeats both every 60 s, each on a background thread of its own. A request is refused at step `request` with `sandbox unavailable:` when the latest self-test result failed or is older than 180 s.

The worst-case delay before the server binds is 150 s: the self-test's 90 s budget plus the probe's 60 s timeout. The Ansible role's `/health` wait is 75 × 2 s, also 150 s, so the role's wait must grow.

## Where the target's body is

Lean locates it, not the worker: `scripts/CheckProofs.lean locate <module> <theorem>` parses the module in the sandbox and prints `locate <theorem> <start> <end> <sorry|other>` (UTF-8 byte offsets of the body term), then `locate-line <theorem> <line>`. The worker splices a candidate into exactly that range, and refuses at `preflight` a target that is not declared once or has a body other than `sorry` or `by sorry`. The worker reads the target module's `\r\n` as `\n` first, as Lean does, so the offsets match the file it writes.

## `settings.json`

| Key                 | Value                                                                  |
| ------------------- | ---------------------------------------------------------------------- |
| `model`             | `qwen4:35b-a3b`                                                        |
| `temperatures`      | `[0.2, 0.4, 0.6, 0.8]`; attempt n uses entry (n-1) mod the list length |
| `max_tokens`        | 24000                                                                  |
| `reasoning_effort`  | `low`                                                                  |
| `model_timeout_s`   | 900                                                                    |
| `compile_timeout_s` | 300                                                                    |
| `parallel_attempts` | 1                                                                      |
| `frontier_models`   | `{"opus": "claude-opus-5-6", "fable": "claude-fable-5-2"}`             |
| `frontier_effort`   | `high`                                                                 |
| `frontier_attempts` | 4                                                                      |
| `frontier_timeout_s` | 1200                                                                  |
| `frontier_max_output_tokens` | 32000                                                         |
| `frontier_cli_version` | `2.1.358`                                                           |

## Endpoints

- `GET /health` returns `worker_rev` (the checkout commit, read once at startup), `mathlib_rev`, `model_reachable`, `sandbox_ok`, `sandbox_detail`, `lookup_ok`, `lookup_detail` and the five frontier fields (see "The frontier engine").
- `POST /check` takes `project`, `files`, `module`, `theorem` and `candidate`. It returns `{"status": "pass"}` or `{"status": "refused", "step": ..., "detail": ...}`. The steps are `request`, `preflight`, `prepass`, `build`, `timeout`, `replay`, `syntax`, `axioms` and `forbidden`. It never runs the lookup and returns only the truncated detail. It queues on the checker lock for `2 × compile_timeout_s` plus 30 s (630 s with the settings above) before it answers 503, and reads the sandbox verdict after it gets the lock, not before.
- `POST /prove` takes the same fields without `candidate`, plus `attempts` (1 to 8, default 8) and `engine` (`qwen4`, `opus` or `fable`; default `qwen4`). Any other `engine` is a 400. It blocks until the job ends and returns `closed` with a proof, or `open`, each with a per-attempt log. A disconnect cancels the job.
- A busy worker answers 503, an oversized body (over 1 MiB) 413, and a bad request 400.

## Client

`scripts/worker_client.py` reads `MATH_PROOFS_WORKER_URL` (default `http://127.0.0.1:8082`) and ignores proxy settings.

```bash
python3 scripts/worker_client.py health
python3 scripts/worker_client.py check <project> <theorem> <candidate-file>
python3 scripts/worker_client.py prove <project> <theorem> [--engine qwen4|opus|fable] [--apply]
python3 scripts/worker_client.py selftest
```

`<project>` is a project directory of this repository, such as `euclid`. The client reads the project's `.lean` files and `forbidden.json` from the working tree, leaves out `challenge/`, and sets the target's body to `sorry` in memory. It never writes the tree, except that `prove --apply` splices a `closed` proof into the module file. Run `prove` in the background: it blocks for the whole job.

`selftest` calls only `/health` and `/check`. It sends a known-good candidate and a direct citation of a fixture-listed constant against `tests/fixtures/worker-fixture/`, then the real proof of `Euclid.exists_prime_gt`. It exits 0 only when all three give the expected answer. After those cases it prints `selftest: lookup: WARN, <lookup_detail>` when `lookup_ok` is not `true`. The WARN never changes the exit status, so a broken lookup does not fail a deploy. `health` prints `lookup_ok` and `lookup_detail` with its other fields, with unchanged exit codes. `prove` waits up to `8 * (900 + 2 * 300) + 600` s (`PROVE_TIMEOUT_S`): the attempts times a model call plus two compile timeouts, plus 600 s.

### Exit codes

| Code | Meaning                                                                                                                      |
| ---- | ---------------------------------------------------------------------------------------------------------------------------- |
| 0    | `pass` or `closed`                                                                                                           |
| 1    | `refused` or `open`                                                                                                          |
| 2    | Usage error, an unreadable file, or a target body that cannot be located                                                     |
| 3    | The worker is busy                                                                                                           |
| 4    | `prove --apply` cannot write the proof                                                                                       |
| 5    | Mathlib rev mismatch or missing, or no readable local manifest                                                               |
| 6    | HTTP 400, 404 or 413                                                                                                         |
| 7    | No worker answers `/health`                                                                                                  |
| 8    | `sandbox_ok: false`, or `model_reachable: false` for `prove`                                                                 |
| 9    | HTTP 5xx, a timeout or lost connection, or an answer the client cannot read                                                  |
| 130  | Interrupted; for `prove`, closing the connection cancels the worker's job; a `check` already running completes on the worker |

## `sandbox-probe`

```bash
python3 worker/lean_worker.py sandbox-probe [--marker <host path>]... [--timeout <s>] <file>
```

Runs one Lean file through the same sandbox the pipeline uses. It prints whether the control write to `/tmp` appeared in the tar stream and whether any outside effect occurred, and exits 0 only when the control appeared and nothing escaped. Each `--marker` names a host path that must not exist afterwards. Run it as the service user, in `systemd-run --wait` with the deployed unit's properties, to check containment on a host.

## The `/prove` prompt

Every attempt's prompt ends its first part with the rules: "Rules: reply with the text that replaces `sorry`, nothing else. Do not repeat the `theorem` line or its signature. A tactic proof starts with `by`."

When the request's `forbidden.json` lists constants, the rules are followed by a line of their own: "Banned in this project: a proof must not cite, or use anything that reaches, any of: `A`, `B`." The names are sorted and each is in backticks. A `forbidden.json` that is absent, malformed (including a `forbidden` value that is not a table of constant to module) or empty adds no line.

A `refused:forbidden` attempt's feedback, as the next prompt carries it, starts with the line "Banned constant reached: the proof uses a constant on the banned list, directly or through a lemma that does; prove it another way." and then the refusal's own feedback or detail.

A reply with no ```lean block whose `completion_tokens` reached the configured `max_tokens` has the `no_proof` detail "the reply reached the <max_tokens>-token limit without a proof; reply with a short proof in one ```lean block" instead of "the reply held no ```lean block". The next prompt carries it as it carries any `no_proof` detail.

Once any attempt has produced a proof, every later prompt adds "Your previous proof (the error positions refer to it spliced in place of `sorry`):", the most recent such proof in a ```lean block, and the feedback of the attempt that produced it. When the attempt just before produced no proof (`no_proof` or `model_error`), the prompt also keeps a "Your previous attempt ended `<outcome>`" line with that attempt's own outcome and detail. The prompt ends with "Fix it."

### The header strip

Before the token check and the build, the worker removes from the reply's proof a leading `theorem` or `lemma` declaration. It does so only when the declaration's name, as a whole token, is the request's `theorem` or a dot-separated suffix of it (`foo` for `Ns.foo`). It removes the text through the first `:=` outside `()`, `[]` and `{}`, and the whitespace after it. A proof that does not start with such a declaration is unchanged. A proof that strips to nothing is the outcome `no_proof` with the detail "the reply held no proof after `:=`"; it is not checked and is not kept as the previous proof. A `/check` candidate is never stripped. The response's `proof` is the stripped text.

### Build feedback

For a `refused:build` attempt, the feedback holds the build's error blocks, not the refusal's detail, which keeps only its last 2000 characters (`DETAIL_KEEP`). A block starts at a line `<path>:<line>:<col>: error:` and ends before the next `<path>:<line>:<col>: (error|warning|information):` line. The blocks are cut to 5000 characters followed by `[detail truncated]`. When the findings hold no error block they pass whole under the same cap, and when there are no findings the refusal's detail does. Other refusals keep their detail, cut to 8000 characters.

## The lookup

After a `refused:build` in a `/prove` attempt, the worker runs `scripts/CheckProofs.lean`'s `signatures` mode in the same job, before the job directory is removed, under the same checker lock and sandbox and with its own `compile_timeout_s` deadline. The mode elaborates the target module's text before the target's declaration and prints what each name the proof used really is. A `/check` never runs it.

Its names are the dotted or underscored identifiers of the proof (comments and `«…»` removed), plus each `X` the build reports as `` Unknown identifier `X` `` or `` Unknown constant `X` ``, minus the names in the request's `forbidden.json`. A name that the build reported unknown is passed as `!X`. The `!` names come first, sorted, then the others, sorted, and the first 24 are kept. An empty list runs no lookup. A name is at most 128 characters. A name without `.` in tactic position (the first token of a line, or right after `by`, `;` or `<;>`) is dropped, so a tactic such as `simp_all` is not looked up; a dotted name at the start of a line is kept.

The mode prints, per name (`!` is not printed):

- `KNOWN <name> -> <constant> : <type>` when the name resolves to a constant.
- `KNOWN <name> -> <P> : <type of P>` for a projection: `P` is a resolved constant and the rest is one component that `P`'s result type has.
- `UNKNOWN <name>; nearest:` followed by up to 6 lines `<constant> : <type>`, the nearest real constants with the name's prefix by edit distance of the last component.
- Nothing, for a local name or a name whose first component is no constant or namespace.

Its last line is `signatures: done <n>`, `<n>` the number of names. The edit-distance search stops after 200000 comparisons per run (`--budget <n>` changes that); a name left over prints `UNKNOWN <name>; nearest: (not searched)`. Lines that name a `forbidden.json` constant are dropped before the output reaches the model. That filter is for the prompt only; it is not the citation ban, which `/check`'s closure walk enforces.

The feedback is the error blocks, then, when the lookup text is not empty, "The real signatures of the names your proof used (UNKNOWN: the name does not exist; the nearest real names follow):" and the lookup output without its `done` line, cut to 3000 characters followed by `[detail truncated]`.

A lookup fails, and the feedback ends `[lookup failed: <reason>]` instead, when it raises, exits non-zero or does not end in the right `done` line. The reason is one of:

| Reason                  | Meaning                                                     |
| ----------------------- | ----------------------------------------------------------- |
| `refused:<step>`        | The sandbox refused the run (for example `refused:timeout`) |
| `exit <rc>`             | The mode exited non-zero                                    |
| `no done line`          | The output has no `signatures: done <n>` line               |
| `done <m> != <n>`       | The `done` line counts `<m>` names, and `<n>` were passed   |
| `error:<ExceptionType>` | Any other exception, logged with its traceback              |

Each failure is logged with its reason: `exit`, `no done line` and `done` failures write a `log.warning` with the last 500 characters of the lookup's stdout and stderr, a `refused:<step>` failure writes the refusal's detail, and an `error:<ExceptionType>` failure writes its traceback through `log.exception`. The attempt's outcome stays `refused:build`. A cancelled job stops the lookup as it stops the build.

## The lookup probe

`/health` reports `lookup_ok` and `lookup_detail`. The worker runs the probe once before the server binds, after the first self-test, then every 60 s on a thread separate from the self-test's. The probe runs the `signatures` mode in the sandbox with a 60 s timeout of its own, on `tests/fixtures/worker-fixture/`'s `WorkerFixture.Main` with target `headline` and the names `Nat.add_zero` and `!Nat.add_zeroo`.

`lookup_ok` is true only when the output has a line starting `KNOWN Nat.add_zero -> Nat.add_zero : `, the line `UNKNOWN Nat.add_zeroo; nearest:` with a line starting `Nat.add_zero : ` among the next 6 lines, and the line `signatures: done 2`. Otherwise `lookup_detail` is the first that applies of `the probe raised <ExceptionType>: <message>`, `refused:<step>`, `exit <rc>`, `no done line`, `no KNOWN line for Nat.add_zero`, `no UNKNOWN block for Nat.add_zeroo` and `Nat.add_zero not among the nearest`. When `lookup_ok` is true, `lookup_detail` is `""`.

What `lookup_ok` certifies: the mode starts, elaborates a module and ranks names in the sandbox, on a module that imports only core (`Init`, `Std`, `Lean`). It does not certify the mode at Mathlib scale: a module that imports Mathlib can still time out or run out of memory under `compile_timeout_s`, and the lookup of such a build refusal then fails with `refused:timeout` or `exit <rc>`.

The probe is advisory. It never changes `sandbox_ok` and never refuses a `/check` or `/prove` request, and a probe that crashes or times out does not stop the server from binding. A change of `lookup_ok` to false (from true, or from the first probe) writes a `log.warning` with the detail and the last 500 characters of the probe's output; a change to true writes a `log.info`.

## The frontier engine

`/prove` has two kinds of engine. `qwen4` is the local model, 8 attempts, today's prompt; the service uses it when a request names no engine. The client sends `opus` unless told otherwise. `opus` and `fable` call the `claude` CLI on the operator's Ultra subscription. A client picks one with `worker_client.py prove <project> <theorem> --engine opus`. For `opus` or `fable` the client needs `/health`'s `frontier_ok` to be true instead of `model_reachable`. When it is false the client prints `frontier engine unavailable: <frontier_reason>` and exits 8.

The worker uses no API key. A frontier job makes at most `frontier_attempts` (4) attempts, one at a time, whatever `parallel_attempts` says. A request's `attempts` field caps that number.

### Choosing an engine

**Since 2026-12-31 every theorem goes to `opus` (operator), which is the client's default.** On `e`, `qwen4` closed 4 of 20 theorems, all small checks, in 29 runs; `opus` closed the other 16, seven headlines included, in one run each, for 4.03 USD. The rest of this section is the record of how that was measured.

The engine is chosen by hand, per `prove` call (operator decision, 2026-12-14). There is no automatic fallback: a job runs on one engine, and a job that ends `open` stays `open`. Moving to another engine is a new `prove` call, made by whoever runs the campaign.

| Theorem | Engine |
| --- | --- |
| A sanity theorem, or a one-step lemma whose statement already names the step | `opus` (until 2026-12-31: `qwen4`) |
| A headline theorem, or any theorem whose proof needs a plan of more than one step | `opus` |
| A theorem `opus` leaves `open` after a run, when splitting it into helper statements is not wanted | `fable` |

When a job ends `open`, the person running the campaign decides the next step by hand: re-run on another engine, or state helper lemmas above the theorem (each one disclosed as a statement by Claude). The session never writes a proof body.

Why there is no fallback: in the fib campaign (`docs/superpowers/specs/2026-12-11-fib-qwen4/`), `qwen4` left `Fib.fib_gcd` open in 7 runs and 56 attempts over several hours, with all four helper lemmas proved. `opus` closed it on its first attempt in 38 s, and closed `Fib.gcd_mathlib_form` too, for about 0.11 USD in all. A `qwen4` run on a theorem it cannot plan costs hours of local compute; an `opus` run costs cents against the weekly ceiling. An `--engine auto` mode (one `qwen4` run, then `opus` on the same job) is in the Backlog; it needs a spec, because the journal, the evidence and `scripts/verify_prove_journal.py` would carry two engines per job.

Every journal line names its engine (`engine=`, `model=`), and the verifier credits each final proof to the engine of the attempt that produced it (`final <theorem> ok engine=<engine>`).

### The call

Each attempt runs this command, with the prompt on stdin:

```text
claude -p --output-format json --model <model id> --effort <frontier_effort> --tools "" --no-session-persistence --system-prompt <system text> --setting-sources "" --strict-mcp-config --disable-slash-commands
```

The model id comes from `frontier_models`. The call gets no tools, no MCP server, no skill and no settings source. The process starts in a new session. Its working directory is `$STATE_DIRECTORY/claude-cwd`, an empty directory the worker creates. The child's environment is the worker's environment with these changes:

| Variable                       | Value                                                                  |
| ------------------------------ | ---------------------------------------------------------------------- |
| `CLAUDE_CODE_OAUTH_TOKEN`      | The content of the systemd credential file `$CREDENTIALS_DIRECTORY/claude-token` |
| `CLAUDE_CONFIG_DIR`            | `$STATE_DIRECTORY/claude`                                              |
| `DISABLE_AUTOUPDATER`          | `1`                                                                    |
| `CLAUDE_CODE_MAX_OUTPUT_TOKENS` | `frontier_max_output_tokens` (32000)                                  |
| `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN` | Removed                                                   |

The token goes only to this child. No Lean step sees it. The worker kills the child's whole process group when the job is cancelled or after `frontier_timeout_s`.

A reply that hits the output cap and holds no proof gets the outcome `no_proof` with the detail "the reply exceeded the 32000-token cap without a proof; reply with a shorter proof in one ```lean block". The job goes on. The `max_tokens` detail of the `qwen4` path never applies to a frontier attempt.

### The ledger and the ceiling

`$STATE_DIRECTORY/frontier-ledger.jsonl` is append-only. Before each call the worker writes a `start` line with `id`, `ts` (UTC ISO-8601), `engine`, `model` and `target`. After the call it writes an `end` line with the same `id`, an `outcome` (`ok` or `error`) and `cost_usd`. `cost_usd` is the CLI's `total_cost_usd`, or 4.20 when the output has no usable number. A call whose process group is killed writes no `end` line.

The worker derives the spend from the file on every read. For the current ISO week (Monday 00:00 UTC to the next Monday 00:00 UTC) it sums each `end` line's `cost_usd`. It adds 4.20 for each `start` line that has no `end` line of the same `id`, and 4.20 for each line that does not parse.

The weekly ceiling is the number in `$STATE_DIRECTORY/frontier-weekly-usd`. When the file is absent the ceiling is 25. To set it:

```bash
echo 50 | sudo -u leanworker tee $STATE_DIRECTORY/frontier-weekly-usd
```

A file that is not a finite, non-negative decimal number makes every frontier job refuse with `frontier ceiling unreadable`. The ceiling is the only bound on frontier use. Any host that can reach `/prove` can spend it.

### `/health`

`/health` adds five fields:

| Field                  | Meaning                                                                                                                  |
| ---------------------- | ------------------------------------------------------------------------------------------------------------------------ |
| `frontier_cli`         | The output of `claude --version`, or `null` when it fails or takes over 10 s. The worker caches it for 60 s.             |
| `frontier_ok`          | True only when the first word of `frontier_cli` equals `frontier_cli_version`, the credential file is not empty and no rejected-token latch is set |
| `frontier_reason`      | `null` when `frontier_ok` is true, otherwise `cli version`, `no token` or `token rejected`                              |
| `frontier_spent_week`  | This ISO week's spend in USD, or `null` when the ledger cannot be read                                                   |
| `frontier_ceiling`     | The ceiling in USD, or `null` when the ceiling file does not parse                                                       |

`worker_client.py health` prints all five.

### Failures

Before each attempt, the first included, the worker checks the engine and the budget. A refusal ends the job with status `refused` and keeps the attempts already made. No further `claude` call happens.

| Case                                                       | Result                                                                                         |
| ---------------------------------------------------------- | ---------------------------------------------------------------------------------------------- |
| `frontier_ok` is false                                     | `refused`, step `frontier`, detail `frontier engine unavailable: <frontier_reason>`            |
| Spend at or above the ceiling                              | `refused`, step `budget`, detail `weekly frontier budget spent: <spent> of <ceiling> USD`      |
| Ceiling file does not parse                                | `refused`, step `budget`, detail `frontier ceiling unreadable`                                 |
| Ledger cannot be read (an I/O error other than a missing file) | `refused`, step `budget`, detail `frontier ledger unreadable`; `/health` shows `frontier_spent_week` as `null` |
| `Not logged in`, `revoked` or HTTP 401                     | Attempt `model_error`, then `refused`, step `frontier`, detail `frontier token rejected: run claude setup-token, redeploy the token and restart the worker`; the latch is set |
| HTTP 429, `is_error` with `limit` in `result`, or a reply starting `You've hit your`, `Usage limit reached` or `Fable limit reached` | Attempt `model_error`, then `refused`, step `frontier`, detail `frontier usage limit reached` |
| Output cap, no proof                                       | Attempt `no_proof` with the cap detail; the job continues                                      |
| Refusal (`stop_reason` `refusal`), non-zero exit, unparsable stdout or any other error | Attempt `model_error` with the first 500 bytes of the reply or stderr; the job continues |
| Timeout or cancel                                          | The process group is killed. The `start` line has no `end` line and costs 4.20                  |

A token rejection sets the latch: `frontier_ok` stays false with reason `token rejected` until the worker process restarts. Only a restart clears it. A new token is deployed together with a restart (see `DEPLOY.md`).

### The journal

Each `prove attempt=` line adds `engine=<engine> model=<model id>`. For `qwen4` the model is `settings.json`'s `model`. Each `prove job` line adds `engine=<engine>`. `scripts/verify_prove_journal.py` prints `final <theorem> ok engine=<engine>`. It takes the engine from the passing attempt line whose `proof_sha256` matches the body, so the first passing engine gets the credit. A line without `engine=` reads as `engine=unknown`.

## The `/prove` log

Each `/prove` log entry has `attempt`, `outcome`, `completion_tokens`, `wall_s` and:

| Field      | Meaning                                                                                                                                               |
| ---------- | ----------------------------------------------------------------------------------------------------------------------------------------------------- |
| `proof`    | The stripped proof, or `null` when the reply held none                                                                                                |
| `feedback` | This attempt's own feedback: the build errors and lookup after a build refusal, the refusal's detail otherwise (after a `forbidden` refusal, preceded by the "Banned constant reached" line), `""` after a pass                     |
| `lookup`   | `none` when no lookup ran (also for `pass`, `no_proof`, `model_error` and refusals other than build), `ok known=<k> unknown=<u>` or `failed:<reason>` |
| `names`    | The names given to the lookup, `!` included, or `[]`                                                                                                  |
| `lookup_s` | The lookup's wall time in seconds, `0` when none ran                                                                                                  |

The worker also writes one journal line per attempt: `prove attempt=<n> outcome=<outcome> completion_tokens=<t> wall_s=<s> target=<theorem> proof_sha256=<hex> lookup=<lookup> names=<comma-separated names> lookup_s=<s>`, with `target`, `lookup` and `names` shell-quoted. `target` is the request's theorem; `proof_sha256` is the sha256 of the entry's `proof` (UTF-8), or `none` when it is `null`.

Every request that reaches `Worker.prove` ends, from a `finally` there, with one more line: `prove job target=<theorem> status=<status> module_sha256=<hex> attempts=<k>`. `status` is the reply's (`closed`, `open`, `refused`, `busy`, `cancelled` when cancelled before the first attempt) or `error` when an exception escaped; `module_sha256` is the sha256 of the request's text for the target's module, or `none` when the request carried none; `attempts` counts the attempt lines the job logged. Before logging, a theorem's text is cut to 200 characters and every non-printable or non-ASCII character escaped (`unicode_escape`), so a request that fails validation cannot split a journal record; hashes encode with `surrogatepass`, and a failure to log the job line is logged instead of replacing the reply.

Together the lines bind, per attempt, the theorem, the model's proof and the module text the model was shown. `scripts/verify_prove_journal.py` checks a prove campaign's evidence against them (spec `docs/superpowers/specs/2026-12-11-fib-qwen4-design.md`, §2.6):

```bash
ssh <worker-host> journalctl -u lean-worker -o short-iso-precise --since '<deploy time>' \
  | python3 scripts/verify_prove_journal.py --evidence <evidence dir> --module <project>/<Lib>/Basic.lean --worker-rev <sha>
```

The evidence directory holds `runs.txt` (`<theorem> <n> rc=<rc>` per `prove` run) and, per run, `<theorem>-<n>.json` (the client's stdout), `.stderr` and `.module.lean.txt` (the module text sent; not `.lean`, which stage 1 refuses outside a library). The script prints one `<theorem> <n> ok|no-request|MISMATCH <reason>` line per run, one `final <theorem> ok engine=<engine>` or `final <theorem> MISMATCH <reason>` line per theorem in the module, and `completeness ok|MISMATCH <reason>`; it exits 0 when every line is `ok` or `no-request`, 1 otherwise, and 2 on unreadable input. A module holding any declaration other than column-0 `theorem`s and the header commands (`module`, `import` or `public import`, `open`, `namespace`, `section` with an optional `public` or `noncomputable`, `variable`, `set_option`, `end` with an optional name), or any `in` or `#` command outside a proof, is `unknown-decl`. In the module a run was sent, the body of the target must be open, and every other body must be open or one that a passing attempt in the journal proved. Open means exactly `sorry` or `by sorry`, with no comment before or inside it and no other tactic; anything else is `planted-body` or `sibling-body`. A comment after a body belongs to the text outside the bodies, which must be the same in the final module, or the run is `snapshot-text`. The journal is not out of reach of root on the worker host, so a clean run binds the evidence to what the worker logged, not to a record nobody could edit.

### Re-running a logged lookup by hand

A logged `names` list re-runs on the module's source. The job directory is gone, so rebuild what the lookup needs. This works as is for a target module whose imports are core or Mathlib. For a module that imports a sibling, build the sibling's `.olean` into `$JOB/root/.lake/build/lib/lean` first, as the pipeline does. Every Lean call runs in bwrap, as the worker runs it: `sandbox.bwrap_argv`'s argv is below. The paths are the worker's: `LEAN_PATH` is the job's build directory, then `lake env`'s `LEAN_PATH` without the checkout's own `.lake/build/lib/lean`, and `LEAN_SRC_PATH` is the job's `src`, then `lake env`'s. With the checkout's copies first, the mode refuses the module as `resolves outside the project`.

```bash
export -n GIT_DIR GIT_WORK_TREE GIT_COMMON_DIR GIT_INDEX_FILE
CHECKOUT=/path/to/math-proofs    # the worker's checkout
TOOLCHAIN=$(cd "$CHECKOUT" && lake env printenv LEAN_SYSROOT)
LP=$(cd "$CHECKOUT" && lake env printenv LEAN_PATH)
LSP=$(cd "$CHECKOUT" && lake env printenv LEAN_SRC_PATH)
JOB=$(mktemp -d)                  # holds src/<Module path>.lean and root/
mkdir -p "$JOB/src" "$JOB/root/.lake/build/lib/lean"   # copy the module's source into $JOB/src first
OWN="$CHECKOUT/.lake/build/lib/lean"
LP="$JOB/root/.lake/build/lib/lean:$(printf '%s' "$LP" | tr ':' '\n' | grep -vxF "$OWN" | paste -sd:)"
LSP="$JOB/src:$LSP"
/usr/bin/bwrap --clearenv --unshare-all --new-session --die-with-parent \
  --ro-bind /usr /usr --symlink usr/lib64 /lib64 \
  --size 67108864 --tmpfs /home \
  --ro-bind "$TOOLCHAIN" "$TOOLCHAIN" --ro-bind "$CHECKOUT" "$CHECKOUT" \
  --size 67108864 --tmpfs /run --size 536870912 --tmpfs /tmp \
  --proc /proc --dev /dev --size 1048576 --tmpfs /dev/shm \
  --ro-bind "$JOB" "$JOB" --remount-ro /dev --remount-ro / \
  --setenv LEAN_SYSROOT "$TOOLCHAIN" --setenv LEAN_PATH "$LP" \
  --setenv LEAN_SRC_PATH "$LSP" --setenv PATH "$TOOLCHAIN/bin:/usr/bin" \
  lean --run "$CHECKOUT/scripts/CheckProofs.lean" --root "$JOB/root" --src "$JOB/src" \
  signatures <Module> <target> [--budget <n>] <names...>
```

Pass the `names` from the log entry as separate arguments, `!` included. If `lake env` puts a `LEAN_PATH` directory outside the toolchain and the checkout, add an `--ro-bind` for it. The Lean program is `lean --run scripts/CheckProofs.lean`; `lake env` only supplies the paths. Compare the output with the logged `feedback`.

## The model as a Lean prover

Before D3 the worker's model had not proved a non-trivial theorem on its own. In D's acceptance run (V6), `/prove` left both of Euclid's non-trivial theorems, `Euclid.exists_prime_gt` and `Euclid.infinite_primes`, `open` after 8 attempts each, and the first proofs merged in `euclid/` were written by a Claude session. Since 2026-12-11 both are the model's own: `prove euclid <theorem> --apply` on the deployed D3 worker closed `exists_prime_gt` on attempt 3 and `infinite_primes` on attempt 2, and those proofs replaced the Claude-written ones (`docs/superpowers/specs/2026-12-11-euclid-qwen4/`). The proof text is the model's, but not unaided: the prompt carries the whole module source, and the module docstring states the proof idea (the least prime factor of `n! + 1` is a prime above `n`).

What the model gets wrong, from the 2026-12-10 runs on Euclid (`qwen4:35b-a3b`, `reasoning_effort: low`):

- **Form.** In the deployed loop's failures, 2 of 4 replies repeated the whole `theorem … :=` line instead of only the text that replaces `sorry`, and 1 left out `by`.
- **Mathlib names and signatures.** With the form fixed, every remaining failure was a Mathlib name or signature. Of 89 build errors logged in the first two comparisons, 58 were argument or type mismatches (`Application type mismatch`, `Type mismatch`, `Function expected`), and 18 were invented names (`Unknown constant`), such as `Nat.dvd_sub'`, `Nat.minFacPrime` and `Set.infinite_of_forall_exists_gt`. It also picked the wrong `.mp`/`.mpr` direction of `Nat.dvd_add_iff_left`/`_right`.
- **Runaway replies.** 10 of 85 attempts spent the whole `max_tokens` of 16384 and returned no proof. In the fib campaign (2026-12-12) every attempt on `Fib.fib_gcd` in its first four runs that returned no proof had spent the whole 16384, so `max_tokens` went to 24000. The model server gives each slot a 32768-token context, which must hold the prompt as well: measured with its tokenizer, a fib prompt is 2161 tokens on the first attempt, 3020 on a typical retry and 8312 with every feedback cap full, which leaves 456 tokens spare.

What it gets right: its proof outline was correct every time, and it never cited a banned lemma.

The fib campaign (2026-12-12 to 2026-12-14, `docs/superpowers/specs/2026-12-11-fib-qwen4/`, indexed in its `INDEX.txt`) tested the model on three Fibonacci results whose Mathlib proofs are banned (`fib/forbidden.json`). Per headline:

- `Fib.sum_add_one`: unaided, closed in run 1, attempt 2, by `qwen4:35b-a3b`.
- `Fib.sum_mathlib_form`: unaided, run 2, attempt 7, `qwen4:35b-a3b`.
- `Fib.coprime_succ`: with 1 helper statement by Claude, to depth 1 (`Fib.coprime_step`, closed in run 1, attempt 3), run 4, attempt 1, `qwen4:35b-a3b`.
- `Fib.coprime_mathlib_form`: unaided, run 1, attempt 1, `qwen4:35b-a3b`.
- `Fib.fib_gcd`: with 4 helper statements by Claude, to depth 2 (`Fib.gcd_add_self`, run 3, attempt 8; `Fib.gcd_add_mul_self`, run 1, attempt 1; `Fib.gcd_fib_mod`, run 1, attempt 3; `Fib.gcd_mul_fib_succ`, depth 2, run 1, attempt 5; all four proved by `qwen4:35b-a3b`), closed in run 8, attempt 1, by `claude-opus-5-5` through the frontier engine. `qwen4:35b-a3b` left it open in runs 1 to 7 (56 attempts, 55 of them `no_proof`, most at the token limit). Depth counts the level at which a helper was stated; the final proofs chain the four helpers 4 deep below `Fib.fib_gcd` (`gcd_fib_mod`, `gcd_add_mul_self`, `gcd_add_self`, `gcd_mul_fib_succ`). Two helper statements match banned Mathlib lemmas up to names: `Fib.gcd_add_self` is `Nat.gcd_fib_add_self` and `Fib.gcd_add_mul_self` is `Nat.gcd_fib_add_mul_self`.
- `Fib.gcd_mathlib_form`: unaided, run 1, attempt 1, `claude-opus-5-5`.

So the model proves single-idea lemmas once their statement is given, and did not find the gcd identity's multi-step route itself, even with every helper proved. Two limits of this attribution: the worker journal is reachable by root through the account sessions use on the worker host, which has passwordless sudo (operator decision, 2026-12-11); and the verifier's completeness check covers only `Fib.` targets, so `/prove` runs on a copy of the module under another name would not be seen.

Part of the failure was the loop, not the model. Before D3 the prompt sent the outcome and the refusal detail but never the model's previous proof, so the error positions pointed into text the model never saw. With a stricter prompt, the previous proof and the build's errors alone, a harness run outside the worker closed `exists_prime_gt` in 7 of 10 runs. Adding a lookup of the real signatures of the names the proof used raised that to 10 of 10 (one-sided Fisher p≈0.10). Those changes are D3 (`docs/superpowers/specs/2026-12-10-worker-prove-loop-grounding-design.md`), deployed at `b0d3a06b` on 2026-12-11. On the deployed worker both Euclid goals closed in 3 of 3 runs each, in 2 to 5 attempts (`docs/superpowers/specs/2026-12-11-d3-verification/`); these are the training goals, so this is a smoke test, not a measure of general proving.

Limits of this evidence: every run used one model on two goals, Euclid's, which is probably among the most-trained theorems there are, and the loop changes were tuned on those same goals. It shows the feedback helps this model on Euclid, not that the model can prove harder theorems. Whether a Lean-specialist model (Goedel-Prover-V3, Leanstral 1.5) does better is D4's model trial.

## Tests

`tests/test_worker_pipeline.py`, `tests/test_worker_faults.py`, `tests/test_worker_service.py`, `tests/test_worker_lookup.py`, `tests/test_worker_sandbox.py`, `tests/test_worker_client.py` and `tests/test_worker_hygiene.py` run in `make test-python`. They use a fake model server and the core-only fixtures `tests/fixtures/worker-probes/` and `tests/fixtures/worker-fixture/`.
