# D3: grounded feedback for the one-shot `/prove` loop

- **Sub-project:** D3, the follow-up to D (`2026-12-08-euclid-and-lean-worker-design.md`)
- **Scope:** `worker/lean_worker.py`, `worker/pipeline.py`, `worker/sandbox.py`, `scripts/CheckProofs.lean`, `scripts/worker_client.py`, their tests, the CI shard list and docs
- **Path:** the operator delegated the prove-step path to math-proofs and ai-config on 2026-12-10. A first revision (`91a42d8`) made `/prove` a multi-turn agent. Its round-2 review showed the agent did no better than the one-shot loop with a lookup, so the operator agreed to narrow D3 to that loop ("Yes, let's try this path for now"). Round 3 asked whether the lookup earned its place; a 10-run comparison followed, and the operator kept it ("looks like lookup should be added and then back for review"). The agent protocol and a benchmark goal set move to D4. This spec still needs the operator's approval.

## Problem

D's worker is deployed at `9e0b4a06` on `workstation`, and its V2–V6 checks passed. But its model, `qwen4:35b-a3b` at `reasoning_effort: low`, never proved Euclid itself. Both non-trivial theorems, `Euclid.exists_prime_gt` and `Euclid.infinite_primes`, stayed `open` after 8 attempts each in V6. The proofs merged in PR1 were written by a Claude session.

## Evidence (2026-12-10)

**Population.** All of these runs used:

- one model, `qwen4:35b-a3b` at `reasoning_effort: low`;
- one host for checks, the deployed worker's `POST /check` on `workstation`;
- two goals, Euclid's two non-trivial theorems.

Each arm ran outside the worker, in a session-scratchpad harness (`diag/abl/loop2.py`) that reuses the worker's `build_prompt`, settings, `extract_proof` and `candidate_token_findings`. The v6 lookup ran on `claude`, in bwrap, with `lake env lean` on a generated file in the main checkout, not inside a worker job, and with the earlier lookup semantics described below. These figures cover Euclid on this model only. Euclid is probably the most-trained theorem in existence, so they show that the loop's feedback works, not that the model can prove in general.

**How the deployed loop fails.** In its own failures, 2 of 4 replies repeated the whole `theorem … :=` line, and 1 left out `by`. With those fixed, every remaining failure was a Mathlib name or signature: invented names (`Nat.dvd_sub'`, `Nat.minFacPrime`, `Set.infinite_of_forall_exists_gt`), a wrong argument to `Nat.dvd_factorial`, or the `.mp`/`.mpr` direction of `Nat.dvd_add_iff_left`/`_right`. The model's outline was right every time, and it never cited a banned lemma. `build_prompt` sends only the outcome and the refusal detail, never the model's previous proof, so the error positions point into text the model never saw.

**First ablation**, 3 runs per goal per arm, each one-shot run up to 8 attempts, each agent run up to 20 turns. The arms ran concurrently against the one worker, so they competed for its checker lock.

| Arm           | What the model gets                                         | `exists_prime_gt`                               | `infinite_primes`                             |
| ------------- | ----------------------------------------------------------- | ----------------------------------------------- | --------------------------------------------- |
| deployed (V6) | the worker as merged                                        | 0 of 1 runs                                     | 0 of 1 runs                                   |
| v5            | prompt rule, header strip, errors only, its previous proof  | 1 of 3 (attempt 7; two runs open after 8)       | 3 of 3 (attempts 2, 2, 2)                     |
| v6            | v5 plus a name and signature lookup after a failed build    | 3 of 3 (attempts 3, 2, 3)                       | 3 of 3 (attempts 1, 2, 5)                     |
| agent         | multi-turn conversation with `check` and `signatures` tools | 3 of 3 (9, 3, 4 turns; 4689, 2189, 1977 tokens) | 3 of 3 (4, 5, 2 turns; 1206, 721, 562 tokens) |

v6 and the agent both closed 6 of 6. v6 used 16 `/check` runs, the agent 20. The agent's one gain was fewer completion tokens.

**Second ablation**, v5 against v6 only, 10 runs each on `exists_prime_gt` (`infinite_primes` closed 3 of 3 without the lookup, so it cannot separate them). Runs were sequential, v5 and v6 alternating, so neither arm competed with the other.

| Arm | Closed  | Attempts, all runs | Share of attempts passing | `no_proof` at the 16384-token cap |
| --- | ------- | ------------------ | ------------------------- | --------------------------------- |
| v5  | 7 of 10 | 47                 | 15%                       | 6                                 |
| v6  | 10 of 10 | 38                | 26%                       | 4                                 |

Alone this is one-sided Fisher p≈0.10; pooled with the first ablation's `exists_prime_gt` cells it is 13 of 13 against 8 of 13, p≈0.02. The cap runaways do not explain v5's losses: one of its three open runs (s6) hit the cap 0 times. In v6 the lookup ran after all 23 build refusals, failed 0 times, returned 190 `KNOWN` and 5 `UNKNOWN` lines, and took at most 3.1 s. Which half helps, the real signatures or the named non-existent names, is not separated.

**The cap runaway.** 10 of 85 attempts in the second ablation spent the whole `max_tokens` of 16384 and produced no proof. That is a model or settings problem, out of scope here (N2), and has its own Backlog row.

**What v6's lookup did, and its defects.** After a `refused:build`, v6 collected every dotted name with an upper-case first component from the proof, elaborated the module's text before the target plus one `#eval`, and printed for each name `KNOWN` with its signature, or `UNKNOWN` with up to 6 nearest real names. Names both `UNKNOWN` and reported by the build as `Unknown identifier` were listed in every later prompt as names never to use. Reviews found defects that v6's goals did not exercise:

- names in the root namespace, such as `dvd_add` or `mul_le_mul`, were never collected, and a `≥ 2 components` rule would have reported them `UNKNOWN`;
- the longest-prefix rule accepted the invented `Nat.Prime.two` as the real `Nat.Prime`;
- names were looked up raw, ignoring the module's `open` and `namespace` commands;
- a name list holding only local names (`h_pos`, `hp.two_le`) prints nothing, which v6 could not tell from a dead lookup;
- the build's refusal keeps only its last 2000 characters (`pipeline.py`'s `DETAIL_KEEP`), so the first error, and the names it calls unknown, can be lost before the feedback filter sees them.

The design below fixes all five. The fixed semantics are not measured yet; V2 measures them on the deployed worker.

**Lookup cost.** Searching for nearest names in the root namespace walks every root constant. Measured in bwrap on `claude`: with Euclid's imports there are 7233 root constants and one search takes 2542 ms; with `import Mathlib` there are 35569 and one search takes 16593 ms. The design bounds root searches per lookup (R5).

**Why not the agent now.** ai-config's scoping found the 2026 Lean-specialist models are agents with different protocols. Goedel-Prover-V3 was trained on one `bash` tool, and Leanstral 1.5 on "submit a proof, get compiler feedback, refine", which is close to v6's loop. A tool protocol designed now would be designed blind to D4's model, and on Euclid it bought nothing over v6.

## Design

`/prove` stays a loop of independent attempts, each one prompt and one reply. Four things change in what an attempt sends and checks, one in what it reports, and the worker's sandbox self-test gains a lookup check.

### The prompt

`build_prompt` keeps its text and adds:

1. **A rule**, always: "Rules: reply with the text that replaces `sorry`, nothing else. Do not repeat the `theorem` line or its signature. A tactic proof starts with `by`."
2. **The previous proof**, after the first attempt that produced one: "Your previous proof (the error positions refer to it spliced in place of `sorry`):" and the proof in a ```lean block.
3. **The feedback**, replacing today's raw detail: for a `refused:build`, only the build's `error:` blocks, then the lookup's result. A refusal with no `error:` block, such as a warning-only `--wfail` failure, passes its detail through whole.
4. **Names never to use**, when the job has any: "These names do not exist; never use them: `a`, `b`."

The error blocks come from the build's whole output. `_build` keeps raising its refusal with the last `DETAIL_KEEP` characters, which is what `/check` returns; the refusal also carries the untruncated text, which only the `/prove` path reads.

### The header strip

Before anything checks a proof, the worker removes a leading `theorem` or `lemma` declaration of the target itself, through the first `:=` outside brackets. The declared name may be the request's fully qualified name or any dot-separated suffix of it, so `theorem exists_prime_gt` inside `namespace Euclid` is stripped too. Everything downstream, `candidate_token_findings`, `/check` and the response's `proof`, sees the stripped text.

### The lookup

The lookup runs inside the same job as the build that refused, before the job directory is removed, under the same checker lock and sandbox. It gets a fresh `compile_timeout_s` deadline of its own. Only the `/prove` path calls it.

A new `CheckProofs.lean` mode, `signatures`, elaborates the module's text that precedes the target's declaration and its docstring. Each name argument is parsed with `String.toName` and never elaborated as a term. For each name it resolves the name in the module's scope, so the module's `namespace` and `open` commands apply:

- **Resolved:** `KNOWN <name> -> <constant> : <type>`, at any number of components.
- **Projection:** a name whose longest resolved prefix `P` is followed by exactly one component `s` resolves when the conclusion of `P`'s type, after its `∀` binders, is an application of a constant `C` and `C.s` is a constant, or `s` is a numeral `k` and `C` is a structure with at least `k` fields. So `Nat.dvd_one.mp` resolves through `Iff.mp`, and `Nat.Prime.two` does not resolve: `Nat.Prime`'s conclusion is `Prop`.
- **Unknown:** `UNKNOWN <name>; nearest:` and up to 6 lines `<constant> : <type>`: non-internal constants with the same prefix as the name, the root namespace included, ordered by edit distance of the last component, then by name. At most 4 names per run search the root namespace, in argument order; a later root-namespace name prints `UNKNOWN <name>; nearest: (not searched)`. On full Mathlib that bounds root searching near 66 s, inside the 300 s deadline.
- **Local:** an unresolved name is printed only when the build reported it unknown, or its first component is a constant or a namespace. Otherwise it is a local name, such as `hp.two_le`, and prints nothing.

Every run ends with the line `signatures: done <n>`, where `<n>` is the number of name arguments. That line is what tells an all-local lookup from a dead one.

`signatures` joins the existing modes in `CheckProofs.lean`'s guard tables: the mode allow-lists, the initializer scan, and the `requireInProject` list of modes for which the target's `.olean` may be absent, since the lookup runs after a failed build.

The worker collects the names from the stripped proof, after removing `--` and nested `/- … -/` comments and `«…»`-quoted names. A name is a maximal match of `[A-Za-z_][A-Za-z0-9_'.]*` with any trailing `.` removed, kept when it contains `.` or `_`. Each name the build's errors call unknown is added with a `!`. Names listed in the request's `forbidden.json` are dropped. The `!` names come first, in sorted order, then the rest in sorted order, and the first 24 are kept. Any output line that names a listed constant as a whole token is dropped. The forbidden filter is a courtesy, not part of the ban; the ban is `/check`'s forbidden-closure walk. An empty name list runs no lookup.

A lookup that raises any refusal (sandbox error, timeout, output overflow), exits non-zero, or lacks a `signatures: done <n>` line matching its name count is a failure. The model's feedback then says `[lookup failed: <reason>]`, and the journal gets a warning. The attempt's verdict stays `refused:build`. A cancellation during the lookup cancels the job as it does today.

### The self-test

The sandbox self-test that feeds `/health`'s `sandbox_ok` already compiles and replays the worker fixture's module in the sandbox. It also runs `signatures` on that module for target `headline` with names `Nat.add_zero` and `!Nat.add_zeroo`, and requires three lines: one starting `KNOWN Nat.add_zero -> Nat.add_zero : `, then `UNKNOWN Nat.add_zeroo; nearest:` with a line starting `Nat.add_zero : ` among the next 6, and `signatures: done 2`. A broken lookup on the deployed host then shows as `sandbox_ok: false`, which `worker_client.py health` already turns into exit 8.

### Timeouts and the lock

An attempt now holds the checker lock for up to two `compile_timeout_s` deadlines: the check and the lookup. `/check` therefore waits `2 × compile_timeout_s` plus the existing slack before its 503. That changes how long `/check` waits for the lock, not its stages or verdicts. `worker_client.py`'s `PROVE_TIMEOUT_S` becomes `8 × (900 + 2 × 300) + 600 = 12600` s, and a test ties it to `worker/settings.json`.

### What a caller sees

Each `/prove` log entry keeps `attempt`, `outcome`, `completion_tokens` and `wall_s`, and adds:

- `proof`: the stripped proof, or `null`;
- `feedback`: the feedback text the next prompt carries, `""` after a pass;
- `lookup`: `none`, `ok known=<k> unknown=<u>` or `failed:<reason>`;
- `lookup_s`.

The worker journal gets one `log.info` line per attempt with the same fields except `proof` and `feedback`. With `proof` and `feedback`, a failed job can be diagnosed from its response alone. A job's response grows by roughly 8–15 KB.

### Moved to D4

- the multi-turn agent protocol and its tools;
- a benchmark goal set and runner, with a difficulty floor and repeated runs;
- the model trial (Goedel-Prover-V3 on the R9700, or Leanstral 1.5), and the terraform_ansible role change a second model needs.

## Testing

TDD with the existing fake model server:

- the prompt rule, the previous proof and the never-use list in the second attempt's prompt;
- the header strip on the target's own declaration, on its namespace-relative name, and no strip for a different name;
- the errors-only filter, with and without parseable blocks, a warning-only refusal passed through, and a first error that lies beyond the last `DETAIL_KEEP` characters;
- name collection: comments, `«…»` names, `!` names ordered first, the 24-name cap, and an empty list that runs no lookup;
- a lookup success, an all-local success, and failures from a non-zero exit, a timeout, a sandbox error and a missing `signatures: done` line, each reported in the log entry with `refused:build` kept;
- the new log fields and the journal line;
- a `/check` whose build fails runs no lookup and returns no lookup text;
- `/check` waiting `2 × compile_timeout_s` plus slack;
- the self-test failing when the `signatures` lines are wrong.

The `signatures` mode is tested on `tests/fixtures/worker-probes/` for: an exact name, a root-namespace name, a name declared earlier in the same module, a name reached through `open`, a projection, an invented projection (`Nat.Prime.two`-shaped), an unknown name with nearest names, a fifth root-namespace name reported `(not searched)`, a local name, a forbidden name, and the `signatures: done <n>` line.

`worker-pipeline` measured 7m58s and `tooling-lean` 9m54s, so neither takes a new file. The new test files go in a new shard, `worker-lookup`. Every shard stays under 10 minutes on 2 CPUs.

## Requirements

- **R1.** `[PR1]` `build_prompt` appends, on every attempt, "Rules: reply with the text that replaces `sorry`, nothing else. Do not repeat the `theorem` line or its signature. A tactic proof starts with `by`."
- **R2.** `[PR1]` After an attempt that produced a proof, the next prompt contains "Your previous proof (the error positions refer to it spliced in place of `sorry`):" followed by that stripped proof in a ```lean block.
- **R3.** `[PR1]` Before `candidate_token_findings` and `/check` run, the worker removes from the proof a leading `theorem` or `lemma` declaration whose name, as a whole token, is the request's `theorem` or a dot-separated suffix of it, through the first `:=` outside `()`, `[]` and `{}` and the whitespace after it. A proof that does not start with such a declaration is unchanged. The response's `proof` is the stripped text.
- **R4.** `[PR1]` `pipeline._build`'s refusal carries the build's untruncated output alongside its `DETAIL_KEEP`-truncated detail, and `/check` returns only the truncated detail. For a `refused:build` `/prove` attempt, the feedback holds only the untruncated output's error blocks, in order, cut at 5000 characters. A block starts at a line matching `<path>:<line>:<col>: error:` and ends before the next line matching `<path>:<line>:<col>: (error|warning|info):`. When the output has no error block, it is passed through whole under the same cap. Other refusals keep today's detail and `PROMPT_DETAIL_CAP`.
- **R5.** `[PR1]` `scripts/CheckProofs.lean` has a mode `signatures <module> <target> <name>...`, where a name may carry a leading `!` meaning the build reported it unknown; each name is parsed with `String.toName`, never elaborated. It elaborates the module's text that precedes the target's declaration and its docstring and, for each name in that scope (its `namespace` and `open` commands applied), prints: `KNOWN <name> -> <constant> : <type>` when the name resolves to a constant, at any number of components; the same line when the name is a resolved constant `P` followed by one component `s`, the conclusion of `P`'s type after its `∀` binders is an application of a constant `C`, and `C.s` is a constant or `s` is a numeral `k` and `C` is a structure with at least `k` fields; otherwise, when the name has a `!` or its first component is a constant or a namespace, `UNKNOWN <name>; nearest:` followed by up to 6 lines `<constant> : <type>` of non-internal constants with the name's prefix (the root namespace for a one-component name), ordered by edit distance of the last component, then by name, except that after 4 root-namespace searches in one run a root-namespace name prints `UNKNOWN <name>; nearest: (not searched)`; otherwise nothing. Its last line is `signatures: done <n>`, `<n>` the number of name arguments, and it exits 0. The mode is in `CheckProofs.lean`'s mode allow-lists, its initializer scan, and the `requireInProject` list of modes that accept an absent target `.olean`.
- **R6.** `[PR1]` After a `refused:build` in a `/prove` attempt, `pipeline.check` runs the R5 mode in the same job, before the job directory is removed, under the same checker lock and sandbox, with its own `compile_timeout_s` deadline. Its names come from the stripped proof with `--` comments, nested `/- … -/` comments and `«…»` names removed: each maximal match of `[A-Za-z_][A-Za-z0-9_'.]*`, trailing `.` removed, that contains `.` or `_`; plus each name the build's errors quote after `Unknown identifier` or `Unknown constant` (matched case-insensitively), marked `!`; minus names listed in the request's `forbidden.json`. The `!` names come first in sorted order, then the others in sorted order, and the first 24 are kept. An empty list runs no lookup and records `lookup` as `"none"`. Every output line containing a listed constant as a whole token is removed. A `/check` request never runs the lookup.
- **R7.** `[PR1]` The feedback after a looked-up build refusal is the R4 error blocks, then "The real signatures of the names your proof used (UNKNOWN: the name does not exist; the nearest real names follow):" and the lookup output without its `signatures: done` line, cut at 3000 characters. A lookup that raises `Refused` (a sandbox error, a timeout or an output overflow), exits non-zero, or lacks a `signatures: done <n>` line whose `<n>` equals the number of names it was given appends `[lookup failed: <reason>]` instead and writes a `log.warning`; the attempt's outcome stays `refused:build`. A `Cancelled` raised during the lookup propagates as it does from the build.
- **R8.** `[PR1]` A name the lookup reports `UNKNOWN` that the same build also quoted as unknown is added to the job's never-use list. Every later prompt of the job contains "These names do not exist; never use them: " followed by the list, each name in backticks, comma-separated, ending with ".".
- **R9.** `[PR1]` Each `/prove` log entry keeps `attempt`, `outcome`, `completion_tokens` and `wall_s` and adds `"proof"` (the stripped proof or `null`), `"feedback"` (the text the next prompt carries, `""` after a pass), `"lookup"` (`"none"`, `"ok known=<k> unknown=<u>"` or `"failed:<reason>"`) and `"lookup_s"`. The worker writes one `log.info` line per attempt with `attempt`, `outcome`, `completion_tokens`, `wall_s`, `lookup` and `lookup_s`.
- **R10.** `[PR1]` `/check` waits on the checker lock for `2 × compile_timeout_s` plus `LOCK_SLACK_S` before answering 503. `scripts/worker_client.py`'s `PROVE_TIMEOUT_S` is `8 * (900.0 + 2 * 300.0) + 600.0`, and a test asserts it equals `MAX_ATTEMPTS × (model_timeout_s + 2 × compile_timeout_s) + 600` from `worker/settings.json`.
- **R11.** `[PR1]` `sandbox.self_test` also runs the R5 mode in the sandbox on the worker fixture's module with target `headline` and names `Nat.add_zero` and `!Nat.add_zeroo`, and fails unless its output has a line starting `KNOWN Nat.add_zero -> Nat.add_zero : `, the line `UNKNOWN Nat.add_zeroo; nearest:` followed, within the next 6 lines, by a line starting `Nat.add_zero : `, and the line `signatures: done 2`.
- **R12.** `[PR1]` Tests cover R1–R11 with the fake model server: R1, R2 and R8 in a second attempt's prompt; R3 on the target's own declaration, on its namespace-relative name and on a different name; R4 with blocks, without blocks, on a warning-only refusal, and on a first error beyond the last `DETAIL_KEEP` characters; R6's comment and `«…»` removal, `!` ordering, 24-name cap and empty list; R7's success, all-local success, non-zero exit, timeout, sandbox error and missing `signatures: done` line, each with `refused:build` kept; R9's fields and journal line; a `/check` of a candidate whose build fails, whose response has no lookup text and whose job ran no `signatures` mode; R10's wait; and R11's failure on wrong output. The R5 mode is tested on `tests/fixtures/worker-probes/` for an exact name, a root-namespace name, a name declared earlier in the same module, a name reached through `open`, a projection, an invented projection whose prefix's conclusion is `Prop`, an unknown name with nearest names, a fifth root-namespace name printing `(not searched)`, a local name that prints nothing, a forbidden name absent from the result, and the `signatures: done <n>` line. The new test files form a new shard `worker-lookup` in `tests/ci_shards.json` and in `scripts.yml`'s matrix.
- **R13.** `[PR1]` `worker/README.md` documents the prompt additions, the header strip, the lookup, its failure report, the self-test addition, the log fields and the lock wait. `docs/adr/0006-lean-worker.md` records the lookup and that its forbidden filter is not part of the ban. `CLAUDE.md` names the `signatures` mode and the `worker-lookup` shard.
- **V1.** After the merge, the ansible session redeploys `lean_worker` at the merge SHA. `worker_client.py health` from `claude` shows that SHA with `sandbox_ok: true` and `model_reachable: true`, and `worker_client.py selftest` exits 0.
- **V2.** On the deployed worker, `worker_client.py prove euclid Euclid.exists_prime_gt` and `worker_client.py prove euclid Euclid.infinite_primes` run 3 times each, one at a time in the background, and close in at least 2 of 3 runs per goal. The PR body records every run's status, attempts, completion tokens, wall time and each attempt's `lookup` field.
- **V3.** Each proof closed in V2, spliced into `euclid/Euclid/Basic.lean`, passes `make fidelity LIB=Euclid`, `make build LIB=Euclid` and `make check-proofs LIB=Euclid` locally. The PR body records the output lines.
- **V4.** Across V2, every `refused:build` attempt with a non-empty name list has `lookup` `ok known=<k> unknown=<u>`, none is `failed:`, and at least one has `k ≥ 1`. The PR body records the largest `lookup_s`.
- **V5.** The PR's `scripts.yml` run shows every test shard under 10 minutes.
- **N1.** No change to `/check`'s stages, verdicts or response fields for any request, and `/check` never runs the lookup; only its lock wait changes (R10).
- **N2.** No new Python dependency; no change to the model, its endpoint, its hardware, `reasoning_effort` or `worker/settings.json`'s values.
- **N3.** No multi-turn conversation or model tool call: each attempt is one prompt and one reply.
- **N4.** No goal-specific hint: nothing in `worker/` names `Euclid` or a Euclid lemma.
- **N5.** CI never calls the worker.

## Multi-Lens Review

Rounds 1–3 reviewed earlier revisions. They are history: the findings below are what shaped this revision, and each needs an operator disposition at Step 9.

### Round 1, at `49d0c67` (one-shot loop with a lookup run from imports only)

| Lens       | Finding                                                                                                                                     | Author response                                                                                      | Operator (Step 9) |
| ---------- | ------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------- | ----------------- |
| goal-fit   | The lookup loaded only imports, so it reported the sibling `Euclid.exists_prime_gt` and `.mp`/`.mpr` projections `UNKNOWN` and banned them. | Lookup elaborates the module text before the target, resolves projections through a real field (R5). |                   |
| goal-fit   | n=1 per cell could not separate the design from sampling noise; the previous proof was never sent.                                          | Re-measured 3 runs per arm (v5, v6); previous proof added (R2).                                      |                   |
| ergonomics | A dead lookup is invisible: the log and journal show nothing on success.                                                                    | Per-attempt `lookup`, `lookup_s`, `feedback` and a journal line (R7, R9).                            |                   |
| ergonomics | The job directory is removed before the worker sees `refused:build`, so a separate lookup job must rebuild sibling modules.                 | Lookup runs inside the same job, before removal (R6).                                                |                   |
| ergonomics | `tooling-lean` is at 9m54s; the new test needs a named shard.                                                                               | `worker-pipeline` (R11), checked by V5.                                                              |                   |
| risk       | The ban list made the lookup's false `UNKNOWN`s permanent for the job.                                                                      | A name is banned only when the lookup and the build both call it unknown (R8).                       |                   |
| risk       | The lookup's lock, timeout and plumbing were unstated.                                                                                      | Same lock and sandbox, own deadline, `/check` wait doubled (R6, R10).                                |                   |

### Round 2, at `91a42d8` (multi-turn agent with `check` and `signatures` tools)

| Lens       | Finding                                                                                                                  | Author response                                                                                  | Operator (Step 9) |
| ---------- | ------------------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------ | ----------------- |
| goal-fit   | The agent did no better than v6 (6 of 6 each; v6 used fewer checks).                                                     | D3 narrowed to v6's shape; agent moved to D4.                                                    |                   |
| goal-fit   | Goedel-Prover-V3 is bash-trained, contradicting the design's no-shell rule; the protocol would be designed blind.        | Protocol decided in D4 with the candidate model.                                                 |                   |
| goal-fit   | The goal set could not tell two models apart: no difficulty floor, one run each, checks that cannot fail.                | Goal set moved to D4.                                                                            |                   |
| goal-fit   | The context budget plus `max_tokens` exceeded the server's 32768-token context; the per-turn trimming was decoration.    | Gone with the agent (N3).                                                                        |                   |
| ergonomics | No transcript, so a failed job could not be diagnosed.                                                                   | `proof` and `feedback` per attempt (R9).                                                         |                   |
| ergonomics | The job deadline could overrun the client timeout.                                                                       | Client timeout derived from settings and tested (R10).                                           |                   |
| ergonomics | V2's runs must be sequential; the new tests need a shard.                                                                | V2 says one at a time; R11 names the shard.                                                      |                   |
| risk       | The lookup reported root-namespace names `UNKNOWN`, accepted `Nat.Prime.two` as `Nat.Prime`, and ignored `open`.         | Fixed semantics in R5; tested in R11.                                                            |                   |
| risk       | A failed lookup returned "(no output)" silently.                                                                         | Reported in the feedback, the log and the journal (R7).                                          |                   |
| risk       | The errors-only filter hid warning-only refusals.                                                                        | Passed through whole (R4).                                                                       |                   |
| risk       | N1 was false as worded: the strip changes what is checked, and `candidate_token_findings` must run on the stripped text. | R3 and N1 restated.                                                                              |                   |
| risk       | Tool calls from the model needed input validation; several calls in one reply could starve `/check`.                     | Gone with the agent (N3); the lookup's lock hold is bounded and `/check`'s wait covers it (R10). |                   |

### Round 3, at `df3bf7d` (this design before the round-3 fixes)

| Lens        | Finding | Author response | Operator (Step 9) |
| ----------- | ------- | --------------- | ----------------- |
| all four    | The lookup's benefit rested on 3 runs on one goal (Fisher p≈0.2), and v5's losses were confounded by `max_tokens` runaways. | Measured 10 v 10 sequentially: v6 10 of 10, v5 7 of 10, one v5 loss with no runaway; pooled p≈0.02. The operator kept the lookup. | |
| all four    | V2 and V4 pass with a dead lookup. | V4 requires `ok` on every looked-up refusal and one `known ≥ 1`; the sandbox self-test checks fixed lookup output, so `/health` shows a broken lookup (R11). | |
| risk        | An all-local name list prints nothing, yet counted as a failure. | `signatures: done <n>` ends every run; failure is its absence or a wrong count (R5, R7). | |
| risk        | The failure list missed sandbox errors and overflow, and did not say `Cancelled` propagates. | Any `Refused` is a failure; `refused:build` is kept; `Cancelled` propagates (R7). | |
| risk        | `_build` keeps only the last 2000 characters, so R4's 5000 cap was dead and the first error and its unknown names could be lost. | The refusal carries the untruncated output for the `/prove` path; `/check` unchanged (R4). | |
| goal-fit    | The header strip missed a target declared inside `namespace`. | A dot-separated suffix of the target's name also matches (R3). | |
| ergonomics  | The 24-name cap could drop the build's unknown names; "identifier" was undefined. | `!` names first; the token rule, comment and `«…»` removal stated (R6). | |
| risk        | Root-namespace searches cost 2.5 s per name on Euclid's imports and 16.6 s on all of Mathlib, under the lock. | At most 4 root searches per run, about 66 s on full Mathlib, inside the 300 s deadline (R5). | |
| risk        | `signatures` was missing from `CheckProofs.lean`'s guard tables; names could be elaborated as terms. | Added to the allow-lists, initializer scan and optional-`.olean` list; names parsed with `String.toName` (R5). | |
| adversarial | N1 contradicted R10's longer wait. | N1 restated as stages, verdicts and response fields. | |
| ergonomics  | `worker-pipeline` is at 7m58s. | New shard `worker-lookup` (R12). | |
| goal-fit    | The `max_tokens` runaway was unnamed. | Named in Evidence as out of scope; Backlog row. | |
| goal-fit    | The first ablation's arms ran concurrently; the journal's `UNKNOWN` names had no consumer. | Concurrency stated in Evidence; the names dropped from the journal line (R9). | |
| ergonomics  | A job's response grows 8–15 KB. | Stated; no `--brief` flag in D3. | |
