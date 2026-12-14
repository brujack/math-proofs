Tools: Read, Bash, SubagentHandback

The spec rests on measurements, not on guesses about the CLI, and that part should stay as it is. It ran feasibility probes before writing any engine code, including the Euclid–Euler probe, which reaches past what Opus could have memorised. It measured the CLI's exit codes, its 401 JSON, the retry-and-bill-4× behaviour at the output cap, and that nothing is written under `HOME` with a read-only home. It drops `/usage` calibration in favour of a ledger the worker owns. I checked whether the token could leak into a Lean step: `sandbox.py:90` mounts a fresh tmpfs over `/run` and binds only the job directory, so `$CREDENTIALS_DIRECTORY` and the ledger are not visible inside bwrap, and N6 holds. The evidence JSON matches the spec's prices: the Euclid–Euler call's $0.2856 for 13,670 output and 1,523 one-hour-cache-write tokens implies $20/M output and $8/M cache write. The three findings below are each one or two sentences of requirement text, not design changes.

## F1.1 The ledger's `killed` outcome and missing cost undercharge the most expensive calls

R6 lists `"killed"` as an `end` outcome, with `cost_usd` equal to `total_cost_usd`, or 0 when that is absent. The failure table and R12 say something different: a killed call "leaves a `start` line with no `end`, charged 2.60". These cannot both hold.

- **The failure.** An implementer who follows R6 writes `{"event":"end","outcome":"killed","cost_usd":0}` when the process group is killed. The costliest case, a call killed at the 1200 s timeout after up to 128,000 output tokens, is then charged $0 instead of $2.60.
- **The same hole for `error`.** A non-zero exit with unparsable stdout writes an `error` end line with cost 0. Examples are an OOM-killed or crashed CLI after a long generation. Tokens were spent, so unknown cost is treated as zero, which fails open.
- **Fix in R6.** Remove `killed` from the outcome list: a killed call writes no `end` line, as R12 already tests.
- **Second fix in R6.** Make an `end` line with no numeric `total_cost_usd` carry `cost_usd` 2.60, not 0.
- **Test in R12.** Add a case for a non-zero exit with unparsable stdout, charged 2.60.

## F1.2 The "hard weekly ceiling" is checked once per job, so one job can overshoot it by about $10

Step 3 and R7 check the ceiling only before the first call. After that, R5's up to 4 attempts all run.

- **The failure.** With the ceiling at 25 and $24.99 spent, a job starts. Each attempt can hit the cap, which bills up to 4 × 32,000 output tokens (about $2.56, per row 39 of the Measurements table). Four such attempts spend about $10.40, so the week ends near $35 against a $25 ceiling: a 40% overshoot.
- **Why it matters.** The operator's decision says "hard". The per-job check also lets `frontier_attempts` or the cap quietly widen the overshoot later.
- **Fix in R7.** Run the `budget` check before every attempt, not only the first. An attempt refused this way ends the job `refused`, step `budget`, with the earlier attempts kept in the log.
- **Test in R12.** Ledger spend crosses the ceiling after attempt 1, so attempt 2 makes no call.
- **Alternative.** If a once-per-job check is what the operator wants, R7 and the "The weekly ceiling" section should say the ceiling is soft by up to `frontier_attempts` × 2.60.

## F1.3 An unauthenticated LAN endpoint now spends the operator's subscription, and the ADR amendment does not revisit that

- **Current exposure.** ADR-0006 records: "Any host on the LAN can reach `:8082`; the operator chose no firewall restriction (2026-12-08). Containment and the request caps carry that exposure." `worker/DEPLOY.md` binds the unit to `0.0.0.0:8082`.
- **What changes.** Until now, a LAN peer could only use local compute. With `engine: opus`, any LAN peer can send any module text it likes: `build_prompt` places `files[...]` from the request verbatim in the prompt. That module text goes to Opus on the Ultra token.
- **What a peer can do.** It can burn the weekly ceiling, which denies the operator's own frontier jobs for the rest of the week. It can also push the shared Ultra meter towards the usage limit, which hits the operator's development sessions. "Containment" does not apply here, since nothing about this call is sandboxed.
- **Fix.** R13's ADR-0006 amendment should either re-record the LAN-exposure decision for frontier engines as an accepted risk, or require a peer-address allowlist for `engine` ≠ `qwen4`. A loopback-only rule would break the session host's remote use. This is a decision for the operator, not a design defect.

## Smaller items

- **F1.4** `_judge` still applies qwen's limit to frontier replies. A frontier reply that ends `end_turn` with no Lean block and `output_tokens` ≥ 24,000 gets the detail "reached the 24000-token limit". Thinking was 11,832 of 13,670 output tokens in the Euclid–Euler evidence, so such replies are plausible. R11 covers only `output_cap`; it should say the `max_tokens` branch never fires for a frontier attempt, and R12 should test it. Round 3 raised this, and only half of it was fixed.
- **F1.5** `ProveRun.run(attempts, self.settings.parallel_attempts)` (`lean_worker.py:926`) would run frontier attempts in parallel if the operator ever raises `parallel_attempts` for qwen. R5 should fix frontier attempts at parallel 1.
- **F1.6** The usage-limit classification is unmeasured. Only the 401 and output-cap paths were probed. As I recall, the subscription's limit message has at times come back as a normal result with `is_error` false. In that case R3's rule never fires, and the job ends `open` after 4 instant `no_proof` attempts, which reads as "Opus failed". To check without spending, grep the pinned CLI binary for its usage-limit string and the code path that sets `is_error`. Otherwise add it to V2.
- **F1.7** The 2.60 figure counts only the 4 × 32,000 output tokens, and the input those 4 turns send is unmeasured. If the CLI's recovery turns re-send the partial output, the cache writes add about $0.8 at $8/M, so a killed worst case is near $3.4. Record the Haiku cap probe's `usage.iterations` to settle this. Unmeasured.
- **F1.8** R2 does not set the child's working directory. Whether `--setting-sources ""` stops CLAUDE.md from loading out of the cwd is unmeasured. Set `cwd` to a fixed empty directory under `STATE_DIRECTORY`, and run V2 in that same directory.
- **F1.9** Two R12 tests could pass vacuously:
  - The process-group kill test passes even if only the direct child is killed, unless the fake `claude` forks a grandchild and the test asserts that the grandchild is gone.
  - The usage-limit test should use the real CLI message once F1.6 is measured.
- **F1.10** No call has been made with `claude-fable-5-2`. A wrong model id gives 4 `model_error` attempts per fable job, and `/health` stays green.

Fix F1.1 and F1.2 before the plan; they are one-line requirement edits plus tests. F1.3 needs the operator's decision recorded in the ADR amendment before PR1. The rest can be settled by the plan or the first red tests. The design itself did not move in this round, so another review round is not worth its cost.

Recommend: stop
