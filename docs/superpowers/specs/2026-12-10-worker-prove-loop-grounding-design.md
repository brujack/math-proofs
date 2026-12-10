# D3: grounded feedback for the one-shot `/prove` loop

- **Sub-project:** D3, the follow-up to D (`2026-12-08-euclid-and-lean-worker-design.md`)
- **Scope:** `worker/lean_worker.py`, `worker/pipeline.py`, `scripts/CheckProofs.lean`, `scripts/worker_client.py`, their tests and docs
- **Path:** the operator delegated the prove-step path to math-proofs and ai-config on 2026-12-10. A first revision (`91a42d8`) made `/prove` a multi-turn agent. Its round-2 review showed the agent did no better than the one-shot loop with a lookup, so on 2026-12-10 the operator agreed to narrow D3 to that loop ("Yes, let's try this path for now"). The agent protocol and a benchmark goal set move to D4. This spec still needs the operator's approval.

## Problem

D's worker is deployed at `9e0b4a06` on `workstation`, and its V2–V6 checks passed. But its model, `qwen4:35b-a3b` at `reasoning_effort: low`, never proved Euclid itself. Both non-trivial theorems, `Euclid.exists_prime_gt` and `Euclid.infinite_primes`, stayed `open` after 8 attempts each in V6. The proofs merged in PR1 were written by a Claude session.

## Evidence (2026-12-10)

**Population.** All of these runs used:

- one model, `qwen4:35b-a3b` at `reasoning_effort: low`;
- one host for checks, the deployed worker's `POST /check` on `workstation`;
- two goals, Euclid's two non-trivial theorems.

Each arm ran outside the worker, in a session-scratchpad harness (`diag/abl/loop2.py`) that reuses the worker's `build_prompt`, settings, `extract_proof` and `candidate_token_findings`. The v6 lookup ran on `claude`, in bwrap, with `lake env lean` on a generated file in the main checkout, not inside a worker job. These figures cover Euclid on this model only. Euclid is probably the most-trained theorem in existence, so they show that the loop's feedback works, not that the model can prove in general.

**How the deployed loop fails.** In its own failures, 2 of 4 replies repeated the whole `theorem … :=` line, and 1 left out `by`. With those fixed, every remaining failure was a Mathlib name or signature: invented names (`Nat.dvd_sub'`, `Nat.minFacPrime`, `Set.infinite_of_forall_exists_gt`), a wrong argument to `Nat.dvd_factorial`, or the `.mp`/`.mpr` direction of `Nat.dvd_add_iff_left`/`_right`. The model's outline was right every time, and it never cited a banned lemma. `build_prompt` sends only the outcome and the refusal detail, never the model's previous proof, so the error positions point into text the model never saw.

**Ablation**, 3 runs per goal per arm, each one-shot run up to 8 attempts, each agent run up to 20 turns.

| Arm           | What the model gets                                         | `exists_prime_gt`                               | `infinite_primes`                             |
| ------------- | ----------------------------------------------------------- | ----------------------------------------------- | --------------------------------------------- |
| deployed (V6) | the worker as merged                                        | 0 of 1 runs                                     | 0 of 1 runs                                   |
| v5            | prompt rule, header strip, errors only, its previous proof  | 1 of 3 (attempt 7; two runs open after 8)       | 3 of 3 (attempts 2, 2, 2)                     |
| v6            | v5 plus a name and signature lookup after a failed build    | 3 of 3 (attempts 3, 2, 3)                       | 3 of 3 (attempts 1, 2, 5)                     |
| agent         | multi-turn conversation with `check` and `signatures` tools | 3 of 3 (9, 3, 4 turns; 4689, 2189, 1977 tokens) | 3 of 3 (4, 5, 2 turns; 1206, 721, 562 tokens) |

v6 and the agent both closed 6 of 6. v6 used 16 `/check` runs, the agent 20. The agent's one gain was fewer completion tokens. Each v6 lookup took 2–3 s.

**What v6's lookup did, and its defects.** After a `refused:build`, v6 collected every dotted name with an upper-case first component from the proof, elaborated the module's text before the target plus one `#eval`, and printed for each name `KNOWN` with its signature, or `UNKNOWN` with up to 6 nearest real names. Names both `UNKNOWN` and reported by the build as `Unknown identifier` were listed in every later prompt as names never to use. A round-2 review found three defects that v6's goals did not exercise:

- names in the root namespace, such as `dvd_add` or `mul_le_mul`, were never collected, and the specified `≥ 2 components` rule would have reported them `UNKNOWN`;
- the longest-prefix rule accepted the invented `Nat.Prime.two` as the real `Nat.Prime`;
- names were looked up raw, ignoring the module's `open` and `namespace` commands.

The design below fixes all three. The fixed semantics are not measured yet; V2 measures them on the deployed worker.

**Why not the agent now.** ai-config's scoping found the 2026 Lean-specialist models are agents with different protocols. Goedel-Prover-V3 was trained on one `bash` tool, and Leanstral 1.5 on "submit a proof, get compiler feedback, refine", which is close to v6's loop. A tool protocol designed now would be designed blind to D4's model, and on Euclid it bought nothing over v6.

## Design

`/prove` stays a loop of independent attempts, each one prompt and one reply. Four things change in what an attempt sends and checks, and one in what it reports.

### The prompt

`build_prompt` keeps its text and adds:

1. **A rule**, always: "Rules: reply with the text that replaces `sorry`, nothing else. Do not repeat the `theorem` line or its signature. A tactic proof starts with `by`."
2. **The previous proof**, after the first attempt that produced one: "Your previous proof (the error positions refer to it spliced in place of `sorry`):" and the proof in a ```lean block.
3. **The feedback**, replacing today's raw detail: for a `refused:build`, only the build's `error:` blocks, then the lookup's result. A refusal with no `error:` block, such as a warning-only `--wfail` failure, passes its detail through whole.
4. **Names never to use**, when the job has any: "These names do not exist; never use them: `a`, `b`."

### The header strip

Before anything checks a proof, the worker removes a leading `theorem` or `lemma` declaration of the target itself, through the first `:=` outside brackets. Everything downstream, `candidate_token_findings`, `/check` and the response's `proof`, sees the stripped text.

### The lookup

The lookup runs inside the same `/check` job as the build that refused, before the job directory is removed, under the same checker lock and sandbox. It gets a fresh `compile_timeout_s` deadline of its own. `/check` requests never carry lookup names, so `/check` itself is unchanged.

A new `CheckProofs.lean` mode, `signatures`, elaborates the module's text that precedes the target's declaration and its docstring. For each name it resolves the name in that scope, so the module's `namespace` and `open` commands apply:

- **Resolved:** `KNOWN <name> -> <constant> : <type>`, at any number of components.
- **Projection:** a name whose longest resolved prefix `P` is followed by exactly one component `s` resolves when the conclusion of `P`'s type, after its `∀` binders, is an application of a constant `C` and `C.s` is a constant, or `s` is a numeral `k` and `C` is a structure with at least `k` fields. So `Nat.dvd_one.mp` resolves through `Iff.mp`, and `Nat.Prime.two` does not resolve: `Nat.Prime`'s conclusion is `Prop`.
- **Unknown:** `UNKNOWN <name>; nearest:` and up to 6 lines `<constant> : <type>`: non-internal constants with the same prefix as the name, the root namespace included, ordered by edit distance of the last component, then by name.
- **Local:** an unresolved name is printed only when the build reported it unknown, or its first component is a constant or a namespace. Otherwise it is a local name, such as `hp.two_le`, and prints nothing.

The worker collects the names from the stripped proof: every identifier that contains `.` or `_`, plus every name the build's errors call unknown. It drops names listed in the request's `forbidden.json`, keeps the first 24 in sorted order, and drops any output line that names a listed constant as a whole token. The forbidden filter is a courtesy, not part of the ban; the ban is `/check`'s forbidden-closure walk.

A lookup that exits non-zero, times out, or prints no `KNOWN` or `UNKNOWN` line for a non-empty name list is a failure. The model's feedback then says `[lookup failed: <reason>]`, and the journal gets a warning. The attempt's verdict stays `refused:build`.

### Timeouts and the lock

An attempt now holds the checker lock for up to two `compile_timeout_s` deadlines: the check and the lookup. `/check` therefore waits `2 × compile_timeout_s` plus the existing slack before its 503. `worker_client.py`'s `PROVE_TIMEOUT_S` becomes `8 × (900 + 2 × 300) + 600 = 12600` s, and a test ties it to `worker/settings.json`.

### What a caller sees

Each `/prove` log entry keeps `attempt`, `outcome`, `completion_tokens` and `wall_s`, and adds:

- `proof`: the stripped proof, or `null`;
- `feedback`: the feedback text the next prompt carries, `""` after a pass;
- `lookup`: `none`, `ok known=<k> unknown=<u>` or `failed:<reason>`;
- `lookup_s`.

The worker journal gets one `log.info` line per attempt with the same fields except `proof` and `feedback`, plus the `UNKNOWN` names. With `proof` and `feedback`, a failed job can be diagnosed from its response alone.

### Moved to D4

- the multi-turn agent protocol and its tools;
- a benchmark goal set and runner, with a difficulty floor and repeated runs;
- the model trial (Goedel-Prover-V3 on the R9700, or Leanstral 1.5), and the terraform_ansible role change a second model needs.

## Testing

TDD with the existing fake model server:

- the prompt rule, the previous proof and the never-use list in the second attempt's prompt;
- the header strip on the target's own declaration, and no strip for a different name;
- the errors-only filter, with and without parseable blocks, and a warning-only refusal passed through;
- a lookup success, a lookup failure and a lookup timeout, each reported in the log entry;
- the new log fields and the journal line;
- a `/check` whose build fails runs no lookup and returns no lookup text;
- `/check` waiting `2 × compile_timeout_s` plus slack.

The `signatures` mode is tested on `tests/fixtures/worker-probes/` for: an exact name, a root-namespace name, a name declared earlier in the same module, a name reached through `open`, a projection, an invented projection (`Nat.Prime.two`-shaped), an unknown name with nearest names, a local name, and a forbidden name.

The new tests go in the `worker-pipeline` shard. `tooling-lean` measured 9m54s and takes no new file. Every shard stays under 10 minutes on 2 CPUs.

## Requirements

- **R1.** `[PR1]` `build_prompt` appends, on every attempt, "Rules: reply with the text that replaces `sorry`, nothing else. Do not repeat the `theorem` line or its signature. A tactic proof starts with `by`."
- **R2.** `[PR1]` After an attempt that produced a proof, the next prompt contains "Your previous proof (the error positions refer to it spliced in place of `sorry`):" followed by that stripped proof in a ```lean block.
- **R3.** `[PR1]` Before `candidate_token_findings` and `/check` run, the worker removes from the proof a leading `theorem` or `lemma` declaration whose name is exactly the request's `theorem` as a whole token, through the first `:=` outside `()`, `[]` and `{}` and the whitespace after it. A proof that does not start with such a declaration is unchanged. The response's `proof` is the stripped text.
- **R4.** `[PR1]` For a `refused:build` attempt, the feedback holds only the detail's error blocks, capped at 5000 characters. A block starts at a line matching `<path>:<line>:<col>: error:` and ends before the next line matching `<path>:<line>:<col>: (error|warning|info):`. When the detail has no error block, it is passed through whole under the same cap. Other refusals keep today's detail and `PROMPT_DETAIL_CAP`.
- **R5.** `[PR1]` `scripts/CheckProofs.lean` has a mode `signatures <module> <target> <name>...`, where a name may carry a leading `!` meaning the build reported it unknown. It elaborates the module's text that precedes the target's declaration and its docstring and, for each name in that scope (its `namespace` and `open` commands applied), prints: `KNOWN <name> -> <constant> : <type>` when the name resolves to a constant, at any number of components; the same line when the name is a resolved constant `P` followed by one component `s`, the conclusion of `P`'s type after its `∀` binders is an application of a constant `C`, and `C.s` is a constant or `s` is a numeral `k` and `C` is a structure with at least `k` fields; otherwise, when the name has a `!` or its first component is a constant or a namespace, `UNKNOWN <name>; nearest:` followed by up to 6 lines `<constant> : <type>` of non-internal constants with the name's prefix (the root namespace for a one-component name), ordered by edit distance of the last component, then by name; otherwise nothing. It exits 0.
- **R6.** `[PR1]` After a `refused:build` in a `/prove` attempt, `pipeline.check` runs the R5 mode in the same job, before the job directory is removed, under the same checker lock and sandbox, with its own `compile_timeout_s` deadline. Its names are the identifiers of the stripped proof that contain `.` or `_`, plus each name the build's errors quote after `Unknown identifier` or `Unknown constant` (matched case-insensitively, marked `!`), minus names listed in the request's `forbidden.json`, the first 24 in sorted order. Every output line containing a listed constant as a whole token is removed. A `/check` request never runs the lookup.
- **R7.** `[PR1]` The feedback after a looked-up build refusal is the R4 error blocks, then "The real signatures of the names your proof used (UNKNOWN: the name does not exist; the nearest real names follow):" and the lookup output, capped at 3000 characters. A lookup that exits non-zero, times out, or prints no `KNOWN` or `UNKNOWN` line for a non-empty name list appends `[lookup failed: <reason>]` instead and writes a `log.warning`. The attempt's outcome stays `refused:build`.
- **R8.** `[PR1]` A name the lookup reports `UNKNOWN` that the same build also quoted as unknown is added to the job's never-use list. Every later prompt of the job contains "These names do not exist; never use them: " followed by the list, each name in backticks, comma-separated, ending with ".".
- **R9.** `[PR1]` Each `/prove` log entry keeps `attempt`, `outcome`, `completion_tokens` and `wall_s` and adds `"proof"` (the stripped proof or `null`), `"feedback"` (the text the next prompt carries, `""` after a pass), `"lookup"` (`"none"`, `"ok known=<k> unknown=<u>"` or `"failed:<reason>"`) and `"lookup_s"`. The worker writes one `log.info` line per attempt with `attempt`, `outcome`, `completion_tokens`, `wall_s`, `lookup`, `lookup_s` and the `UNKNOWN` names.
- **R10.** `[PR1]` `/check` waits on the checker lock for `2 × compile_timeout_s` plus `LOCK_SLACK_S` before answering 503. `scripts/worker_client.py`'s `PROVE_TIMEOUT_S` is `8 * (900.0 + 2 * 300.0) + 600.0`, and a test asserts it equals `MAX_ATTEMPTS × (model_timeout_s + 2 × compile_timeout_s) + 600` from `worker/settings.json`.
- **R11.** `[PR1]` Tests cover R1–R10 with the fake model server: R1, R2 and R8 in a second attempt's prompt; R3 on the target's own declaration and on a different name; R4 with blocks, without blocks, and on a warning-only refusal; R7's success, non-zero exit and timeout; R9's fields and journal line; a `/check` of a candidate whose build fails, whose response has no lookup text and whose job ran no `signatures` mode; and R10's wait. The R5 mode is tested on `tests/fixtures/worker-probes/` for an exact name, a root-namespace name, a name declared earlier in the same module, a name reached through `open`, a projection, an invented projection whose prefix's conclusion is `Prop`, an unknown name with nearest names, a local name that prints nothing, and a forbidden name absent from the result. The new test files are assigned to the `worker-pipeline` shard in `tests/ci_shards.json`.
- **R12.** `[PR1]` `worker/README.md` documents the prompt additions, the header strip, the lookup, its failure report, the log fields and the lock wait. `docs/adr/0006-lean-worker.md` records the lookup and that its forbidden filter is not part of the ban. `CLAUDE.md` names the `signatures` mode.
- **V1.** After the merge, the ansible session redeploys `lean_worker` at the merge SHA. `worker_client.py health` from `claude` shows that SHA with `sandbox_ok: true` and `model_reachable: true`, and `worker_client.py selftest` exits 0.
- **V2.** On the deployed worker, `worker_client.py prove euclid Euclid.exists_prime_gt` and `worker_client.py prove euclid Euclid.infinite_primes` run 3 times each, one at a time in the background, and close in at least 2 of 3 runs per goal. The PR body records every run's status, attempts, completion tokens, wall time and each attempt's `lookup` field.
- **V3.** Each proof closed in V2, spliced into `euclid/Euclid/Basic.lean`, passes `make fidelity LIB=Euclid`, `make build LIB=Euclid` and `make check-proofs LIB=Euclid` locally. The PR body records the output lines.
- **V4.** The PR body records the largest `lookup_s` seen in V2 and the count of `lookup failed` journal warnings across V2.
- **V5.** The PR's `scripts.yml` run shows every test shard under 10 minutes.
- **N1.** No change to `/check`: its request handling, stages and verdicts are the same for every request, and it never runs the lookup.
- **N2.** No new Python dependency; no change to the model, its endpoint, its hardware, `reasoning_effort` or `worker/settings.json`'s values.
- **N3.** No multi-turn conversation or model tool call: each attempt is one prompt and one reply.
- **N4.** No goal-specific hint: nothing in `worker/` names `Euclid` or a Euclid lemma.
- **N5.** CI never calls the worker.

## Multi-Lens Review

Rounds 1 and 2 reviewed earlier designs. They are history: the findings below are what shaped this revision, and each needs an operator disposition at Step 9.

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
