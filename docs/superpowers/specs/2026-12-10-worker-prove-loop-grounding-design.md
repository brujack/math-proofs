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

Each arm ran outside the worker, in a session-scratchpad harness (`diag/abl/loop2.py`) that reuses the worker's `build_prompt`, settings, `extract_proof` and `candidate_token_findings`. The v6 lookup ran on `claude`, in bwrap, with `lake env lean` on a generated file in the main checkout, not inside a worker job, and with the earlier lookup semantics described below. The feedback it saw was `/check`'s truncated detail. These figures cover Euclid on this model only. Euclid is probably the most-trained theorem in existence, and the design was tuned on the same two goals V2 checks, so they show that the loop's feedback works, not that the model can prove in general.

**How the deployed loop fails.** In its own failures, 2 of 4 replies repeated the whole `theorem … :=` line, and 1 left out `by`. With those fixed, every remaining failure was a Mathlib name or signature: invented names (`Nat.dvd_sub'`, `Nat.minFacPrime`, `Set.infinite_of_forall_exists_gt`), a wrong argument to `Nat.dvd_factorial`, or the `.mp`/`.mpr` direction of `Nat.dvd_add_iff_left`/`_right`. The model's outline was right every time, and it never cited a banned lemma. `build_prompt` sends only the outcome and the refusal detail, never the model's previous proof, so the error positions point into text the model never saw.

**First ablation**, 3 runs per goal per arm, each one-shot run up to 8 attempts, each agent run up to 20 turns. The arms ran concurrently against the one worker, so they competed for its checker lock.

| Arm           | What the model gets                                         | `exists_prime_gt`                               | `infinite_primes`                             |
| ------------- | ----------------------------------------------------------- | ----------------------------------------------- | --------------------------------------------- |
| deployed (V6) | the worker as merged                                        | 0 of 1 runs                                     | 0 of 1 runs                                   |
| v5            | prompt rule, header strip, errors only, its previous proof  | 1 of 3 (attempt 7; two runs open after 8)       | 3 of 3 (attempts 2, 2, 2)                     |
| v6            | v5 plus a name and signature lookup after a failed build    | 3 of 3 (attempts 3, 2, 3)                       | 3 of 3 (attempts 1, 2, 5)                     |
| agent         | multi-turn conversation with `check` and `signatures` tools | 3 of 3 (9, 3, 4 turns; 4689, 2189, 1977 tokens) | 3 of 3 (4, 5, 2 turns; 1206, 721, 562 tokens) |

v6 and the agent both closed 6 of 6. v6 used 16 `/check` runs, the agent 20. The agent's one gain was fewer completion tokens.

**Second ablation**, v5 against v6 only, 10 runs each on `exists_prime_gt`, the goal chosen because the first ablation separated the arms on it (`infinite_primes` closed 3 of 3 without the lookup). Runs were sequential, v5 and v6 alternating, so neither arm competed with the other.

| Arm | Closed   | Attempts, all runs | Attempts passing | `no_proof` at the 16384-token cap |
| --- | -------- | ------------------ | ---------------- | --------------------------------- |
| v5  | 7 of 10  | 47                 | 7                | 6                                 |
| v6  | 10 of 10 | 38                 | 10               | 4                                 |

The confirmatory figure is this ablation alone: one-sided Fisher p≈0.10. Pooling it with the first ablation's `exists_prime_gt` cells gives p≈0.02, but that pooling counts the data that chose the goal, so it is not confirmatory. The cap runaways do not explain v5's losses: one of its three open runs (s6) hit the cap 0 times. In v6 the lookup ran after all 23 build refusals, failed 0 times, returned 190 `KNOWN` and 5 `UNKNOWN` lines, and took at most 3.1 s.

**Which half of the lookup helps.** Both arms handle invented names without it: in the second ablation the next proof dropped every name the build called unknown, 7 of 7 in v5 and 5 of 5 in v6. Of the 91 build errors logged across both ablations, 57 are argument or type mismatches (`Application type mismatch`, `Type mismatch`, `Function expected`) and 18 are `Unknown constant`; no invented name produced any other message. So the gain most plausibly comes from the `KNOWN` signatures, which address the mismatches. The samples are small, and this is a reading, not a measurement. It is why this revision drops the never-use list: the model already stops using a name the build calls unknown.

**The cap runaway.** 10 of 85 attempts in the second ablation spent the whole `max_tokens` of 16384 and produced no proof. That is a model or settings problem, out of scope here (N2), and has its own Backlog row.

**What v6's lookup did, and its defects.** After a `refused:build`, v6 collected every dotted name with an upper-case first component from the proof, elaborated the module's text before the target plus one `#eval`, and printed for each name `KNOWN` with its signature, or `UNKNOWN` with up to 6 nearest real names. Reviews found defects that v6's goals did not exercise:

- names in the root namespace, such as `dvd_add` or `mul_le_mul`, were never collected, and a `≥ 2 components` rule would have reported them `UNKNOWN`;
- the longest-prefix rule accepted the invented `Nat.Prime.two` as the real `Nat.Prime`;
- names were looked up raw, ignoring the module's `open` and `namespace` commands;
- a name list holding only local names (`h_pos`, `hp.two_le`) prints nothing, which v6 could not tell from a dead lookup;
- the build's refusal keeps only its last 2000 characters (`pipeline.py`'s `DETAIL_KEEP`), so the first error, and the names it calls unknown, can be lost before the feedback filter sees them;
- it walked the whole environment once per unknown name.

The design below fixes all six. The fixed semantics are not measured on the model yet; V2 and V4 measure them on the deployed worker.

**Lookup cost.** Measured in bwrap on `claude` with `import Mathlib`, the harness's `#eval` interpreted as `CheckProofs.lean` is: one walk of the environment's 807066 constants takes 8.4 s. Ranking candidates by edit distance costs about 0.3 ms per comparison. A root-namespace name has 35569 candidates (about 14 s); a namespaced name 118–5756 (0.5–2 s). One pass over the environment for 22 names, 4 of them root-namespace, took 71.7 s in all; the harness's one walk per name would have spent the walk 22 times. With Euclid's three imports, root has 7233 constants and one root search took 2.5 s. So the mode walks the environment once and bounds the comparisons (R5).

**Why not the agent now.** ai-config's scoping found the 2026 Lean-specialist models are agents with different protocols. Goedel-Prover-V3 was trained on one `bash` tool, and Leanstral 1.5 on "submit a proof, get compiler feedback, refine", which is close to v6's loop. A tool protocol designed now would be designed blind to D4's model, and on Euclid it bought nothing over v6.

## Design

`/prove` stays a loop of independent attempts, each one prompt and one reply. Three things change in what an attempt sends and checks, one in what it reports, and `/health` gains a lookup probe.

### The prompt

`build_prompt` keeps its text and adds:

1. **A rule**, always: "Rules: reply with the text that replaces `sorry`, nothing else. Do not repeat the `theorem` line or its signature. A tactic proof starts with `by`."
2. **The previous proof**, after the first attempt that produced one: "Your previous proof (the error positions refer to it spliced in place of `sorry`):" and the proof in a ```lean block.
3. **The feedback**, replacing today's raw detail: for a `refused:build`, only the build's error findings, then the lookup's result. A refusal with no error finding, such as one from an in-region warning, passes its findings through whole.

The build's findings are the `<path>:<line>:<col>: <severity>: <text>` lines `_build_findings` already renders from `lean --json`: errors, plus warnings inside the target's region. `_build` keeps raising its refusal with the last `DETAIL_KEEP` characters of them, which is what `/check` returns; the refusal also carries them untruncated, which only the `/prove` path reads.

### The header strip

In the `/prove` loop, before anything checks a proof, the worker removes a leading `theorem` or `lemma` declaration of the target itself, through the first `:=` outside brackets. The declared name may be the request's fully qualified name or any dot-separated suffix of it, so `theorem exists_prime_gt` inside `namespace Euclid` is stripped too. Everything downstream, `candidate_token_findings`, the check and the response's `proof`, sees the stripped text. A `/check` candidate is never stripped.

### The lookup

The lookup runs inside the same job as the build that refused, before the job directory is removed, under the same checker lock and sandbox. It gets a fresh `compile_timeout_s` deadline of its own. Only the `/prove` path calls it.

A new `CheckProofs.lean` mode, `signatures`, elaborates the module's text that precedes the target's declaration and its docstring. Each name argument is parsed with `String.toName` and never elaborated as a term. For each name it resolves the name in the module's scope, so the module's `namespace` and `open` commands apply:

- **Resolved:** `KNOWN <name> -> <constant> : <type>`, at any number of components.
- **Projection:** a name whose longest resolved prefix `P` is followed by exactly one component `s` resolves when the conclusion of `P`'s type, after its `∀` binders, is an application of a constant `C` and `C.s` is a constant, or `s` is a numeral `k` and `C` is a structure with at least `k` fields. So `Nat.dvd_one.mp` resolves through `Iff.mp`, and `Nat.Prime.two` does not resolve: `Nat.Prime`'s conclusion is `Prop`.
- **Unknown:** `UNKNOWN <name>; nearest:` and up to 6 lines `<constant> : <type>`: non-internal constants with the same prefix as the name, the root namespace included, ordered by edit distance of the last component, then by name.
- **Local:** an unresolved name is printed only when the build reported it unknown, or its first component is a constant or a namespace. Otherwise it is a local name, such as `hp.two_le`, and prints nothing.

The mode walks the environment once, collecting candidates for every unknown name's prefix in that one pass. It then ranks names in argument order under a budget of 200000 edit-distance comparisons per run. A name whose candidates exceed what is left of the budget prints `UNKNOWN <name>; nearest: (not searched)`. From the measurements, a full-Mathlib run then costs about 8 s for the walk plus at most about 60 s of ranking, inside the 300 s deadline.

Every run ends with the line `signatures: done <n>`, where `<n>` is the number of name arguments. That line is what tells an all-local lookup from a dead one. A missing module source prints `signatures: <module>: <reason>` and exits 1, like the `candidate` modes.

`signatures` joins the existing modes in `CheckProofs.lean`'s guard tables: the mode allow-lists, the initializer scan, and the `requireInProject` list of modes for which the target's `.olean` may be absent, since the lookup runs after a failed build.

The worker collects the names from the stripped proof, after removing `--` and nested `/- … -/` comments and `«…»`-quoted names. A name is a maximal match of `[A-Za-z_][A-Za-z0-9_'.]*` with any trailing `.` removed, kept when it contains `.` or `_` and does not stand in tactic position: the first token of a line after its indentation and an optional `·`, or the token right after `by`, `;` or `<;>`. That drops tactic names such as `by_contra`, `norm_num` and `simp_all`, which are not lemmas the proof cites even where Mathlib has a constant of that name. Each name the build's errors quote as `` Unknown identifier `X` `` or `` Unknown constant `X` `` is added as `!X`. Names listed in the request's `forbidden.json` are dropped. The `!` names come first, in sorted order, then the rest in sorted order, and the first 24 are kept. Any output line that names a listed constant as a whole token is dropped. The forbidden filter is a courtesy, not part of the ban; the ban is `/check`'s forbidden-closure walk. An empty name list runs no lookup.

A lookup fails when it raises a refusal, exits non-zero, or lacks a matching `signatures: done <n>` line. The reason is one of `refused:<step>` (a sandbox error, `timeout` or an output overflow), `exit <rc>`, `no done line` or `done <m> != <n>`. The model's feedback then says `[lookup failed: <reason>]`, and the journal gets a warning with the reason and the last 500 characters of the output. The attempt's verdict stays `refused:build`. A cancellation during the lookup cancels the job as it does today.

### The lookup probe

`/health` gains `lookup_ok` and `lookup_detail`, kept apart from `sandbox_ok`: a broken lookup must not refuse `/check` or `/prove` jobs, since the lookup only advises the model. Each sandbox refresh, after the self-test, the worker runs `signatures` in the sandbox on the worker fixture's module for target `headline` with names `Nat.add_zero` and `!Nat.add_zeroo`, with its own 60 s budget. The probe passes when the output has a line starting `KNOWN Nat.add_zero -> Nat.add_zero : `, the line `UNKNOWN Nat.add_zeroo; nearest:` with a line starting `Nat.add_zero : ` among the next 6, and the line `signatures: done 2`. `worker_client.py health` prints the field and keeps its exit codes; `worker_client.py selftest` fails when `lookup_ok` is false.

### Timeouts and the lock

An attempt now holds the checker lock for up to two `compile_timeout_s` deadlines: the check and the lookup. `/check` therefore waits `2 × compile_timeout_s` plus the existing slack before its 503. That changes how long `/check` waits for the lock, not its stages or verdicts. `worker_client.py`'s `PROVE_TIMEOUT_S` becomes `8 × (900 + 2 × 300) + 600 = 12600` s, and a test ties it to `worker/settings.json`.

### What a caller sees

Each `/prove` log entry keeps `attempt`, `outcome`, `completion_tokens` and `wall_s`, and adds:

- `proof`: the stripped proof, or `null`;
- `feedback`: the feedback text the next prompt carries, `""` after a pass;
- `lookup`: `none`, `ok known=<k> unknown=<u>` or `failed:<reason>`;
- `lookup_s`.

The worker journal gets one `log.info` line per attempt with the same fields except `proof` and `feedback`. It is what remains when the client gives up before the job ends. With `proof` and `feedback`, a failed job can be diagnosed from its response alone, and V4 can tell whether the model acted on the lookup.

### Moved to D4

- the multi-turn agent protocol and its tools;
- a benchmark goal set and runner, with a difficulty floor and repeated runs;
- the model trial (Goedel-Prover-V3 on the R9700, or Leanstral 1.5), and the terraform_ansible role change a second model needs.

## Testing

TDD with the existing fake model server:

- the prompt rule and the previous proof in the second attempt's prompt;
- the header strip in `/prove` on the target's own declaration, on its namespace-relative name, and no strip for a different name or for a `/check` candidate;
- the errors-only filter, with and without error findings, an in-region warning passed through, and a first error beyond the last `DETAIL_KEEP` characters;
- name collection: comments, `«…»` names, tactic-position names dropped, `!` names ordered first, the 24-name cap, and an empty list that runs no lookup;
- a lookup success, an all-local success, and each failure reason, each reported in the log entry with `refused:build` kept;
- the new log fields and the journal line;
- a `/check` whose build fails runs no lookup and returns no lookup text;
- `/check` waiting `2 × compile_timeout_s` plus slack;
- the probe setting `lookup_ok` false on wrong output while `sandbox_ok` and job handling stay unaffected, and `selftest` failing on it.

The `signatures` mode is tested on `tests/fixtures/worker-probes/` for: an exact name, a root-namespace name, a name declared earlier in the same module, a name reached through `open`, a projection, an invented projection (`Nat.Prime.two`-shaped), an unknown name with nearest names, a name past the comparison budget reported `(not searched)`, a local name, a forbidden name, a missing module source, and the `signatures: done <n>` line.

`worker-pipeline` measured 7m58s, and `tooling-lean` 413–594 s across recent runs, so neither takes a new test. All the new tests, the `signatures` mode's included, go in one new file, `tests/test_worker_lookup.py`, in a new shard, `worker-lookup`.

## Requirements

- **R1.** `[PR1]` `build_prompt` appends, on every attempt, "Rules: reply with the text that replaces `sorry`, nothing else. Do not repeat the `theorem` line or its signature. A tactic proof starts with `by`."
- **R2.** `[PR1]` After an attempt that produced a proof, the next prompt contains "Your previous proof (the error positions refer to it spliced in place of `sorry`):" followed by that stripped proof in a ```lean block.
- **R3.** `[PR1]` In the `/prove` loop, before `candidate_token_findings` and the check run, the worker removes from the proof a leading `theorem` or `lemma` declaration whose name, as a whole token, is the request's `theorem` or a dot-separated suffix of it, through the first `:=` outside `()`, `[]` and `{}` and the whitespace after it. A proof that does not start with such a declaration is unchanged, a `/check` candidate is never changed, and the response's `proof` is the stripped text.
- **R4.** `[PR1]` `pipeline._build`'s refusal carries the joined `_build_findings` lines untruncated alongside its `DETAIL_KEEP`-truncated detail, and `/check` returns only the truncated detail. For a `refused:build` `/prove` attempt, the feedback holds only the error blocks of the untruncated findings, in order, cut at 5000 characters. A block starts at a line matching `<path>:<line>:<col>: error:` and ends before the next line matching `<path>:<line>:<col>: (error|warning|info):`. When the findings have no error block, they are passed through whole under the same cap. Other refusals keep today's detail and `PROMPT_DETAIL_CAP`.
- **R5.** `[PR1]` `scripts/CheckProofs.lean` has a mode `signatures <module> <target> <name>...`, where a name may carry a leading `!` meaning the build reported it unknown; each name is parsed with `String.toName`, never elaborated. It elaborates the module's text that precedes the target's declaration and its docstring and, for each name in that scope (its `namespace` and `open` commands applied), prints: `KNOWN <name> -> <constant> : <type>` when the name resolves to a constant, at any number of components; the same line when the name is a resolved constant `P` followed by one component `s`, the conclusion of `P`'s type after its `∀` binders is an application of a constant `C`, and `C.s` is a constant or `s` is a numeral `k` and `C` is a structure with at least `k` fields; otherwise, when the name has a `!` or its first component is a constant or a namespace, `UNKNOWN <name>; nearest:` followed by up to 6 lines `<constant> : <type>` of non-internal constants with the name's prefix (the root namespace for a one-component name), ordered by edit distance of the last component, then by name; otherwise nothing. It walks the environment once for all names and ranks them in argument order under a budget of 200000 edit-distance comparisons per run; a name whose candidates exceed the remaining budget prints `UNKNOWN <name>; nearest: (not searched)`. Its last line is `signatures: done <n>`, `<n>` the number of name arguments, and it exits 0; a missing module source prints `signatures: <module>: <reason>` and exits 1. The mode is in `CheckProofs.lean`'s mode allow-lists, its initializer scan, and the `requireInProject` list of modes that accept an absent target `.olean`.
- **R6.** `[PR1]` After a `refused:build` in a `/prove` attempt, `pipeline.check` runs the R5 mode in the same job, before the job directory is removed, under the same checker lock and sandbox, with its own `compile_timeout_s` deadline. Its names come from the stripped proof with `--` comments, nested `/- … -/` comments and `«…»` names removed: each maximal match of `[A-Za-z_][A-Za-z0-9_'.]*`, trailing `.` removed, that contains `.` or `_` and is not in tactic position (the first token of a line after indentation and an optional `·`, or the token right after `by`, `;` or `<;>`); plus each `X` the build's findings quote as `` Unknown identifier `X` `` or `` Unknown constant `X` `` (matched case-insensitively), passed as `!X`; minus names listed in the request's `forbidden.json`. The `!` names come first in sorted order, then the others in sorted order, and the first 24 are kept. An empty list runs no lookup and records `lookup` as `"none"`. Every output line containing a listed constant as a whole token is removed. A `/check` request never runs the lookup.
- **R7.** `[PR1]` The feedback after a looked-up build refusal is the R4 error blocks, then "The real signatures of the names your proof used (UNKNOWN: the name does not exist; the nearest real names follow):" and the lookup output without its `signatures: done` line, cut at 3000 characters. A lookup that raises `Refused`, exits non-zero, or lacks a `signatures: done <n>` line whose `<n>` equals the number of names it was given appends `[lookup failed: <reason>]` instead, with `<reason>` one of `refused:<step>`, `exit <rc>`, `no done line` or `done <m> != <n>`, and writes a `log.warning` with that reason and the last 500 characters of the lookup's output; the attempt's outcome stays `refused:build`. A `Cancelled` raised during the lookup propagates as it does from the build.
- **R8.** `[PR1]` Each `/prove` log entry keeps `attempt`, `outcome`, `completion_tokens` and `wall_s` and adds `"proof"` (the stripped proof or `null`), `"feedback"` (the text the next prompt carries, `""` after a pass), `"lookup"` (`"none"`, `"ok known=<k> unknown=<u>"` or `"failed:<reason>"`) and `"lookup_s"`. The worker writes one `log.info` line per attempt with `attempt`, `outcome`, `completion_tokens`, `wall_s`, `lookup` and `lookup_s`.
- **R9.** `[PR1]` `/check` waits on the checker lock for `2 × compile_timeout_s` plus `LOCK_SLACK_S` before answering 503. `scripts/worker_client.py`'s `PROVE_TIMEOUT_S` is `8 * (900.0 + 2 * 300.0) + 600.0`, and a test asserts it equals `MAX_ATTEMPTS × (model_timeout_s + 2 × compile_timeout_s) + 600` from `worker/settings.json`.
- **R10.** `[PR1]` `/health` reports `lookup_ok` and `lookup_detail`, set on each sandbox refresh by running the R5 mode in the sandbox, with a 60 s budget of its own, on the worker fixture's module with target `headline` and names `Nat.add_zero` and `!Nat.add_zeroo`. `lookup_ok` is true only when the output has a line starting `KNOWN Nat.add_zero -> Nat.add_zero : `, the line `UNKNOWN Nat.add_zeroo; nearest:` with a line starting `Nat.add_zero : ` among the next 6 lines, and the line `signatures: done 2`. `lookup_ok` never changes `sandbox_ok` and never refuses a `/check` or `/prove` request. `worker_client.py health` prints both fields with unchanged exit codes, and `worker_client.py selftest` exits non-zero when `lookup_ok` is not `true`.
- **R11.** `[PR1]` Tests cover R1–R10 with the fake model server: R1 and R2 in a second attempt's prompt; R3 on the target's own declaration, on its namespace-relative name, on a different name, and on a `/check` candidate left unchanged; R4 with error blocks, without, on an in-region warning, and on a first error beyond the last `DETAIL_KEEP` characters; R6's comment and `«…»` removal, tactic-position names dropped, `!` ordering, 24-name cap and empty list; R7's success, all-local success and each failure reason, each with `refused:build` kept; R8's fields and journal line; a `/check` of a candidate whose build fails, whose response has no lookup text and whose job ran no `signatures` mode; R9's wait; and R10's probe failing on wrong output with `sandbox_ok` and job handling unaffected, and `selftest` failing on it. The R5 mode is tested on `tests/fixtures/worker-probes/` for an exact name, a root-namespace name, a name declared earlier in the same module, a name reached through `open`, a projection, an invented projection whose prefix's conclusion is `Prop`, an unknown name with nearest names, a name past the comparison budget printing `(not searched)`, a local name that prints nothing, a forbidden name absent from the result, a missing module source, and the `signatures: done <n>` line. All these tests are in `tests/test_worker_lookup.py`, which forms a new shard `worker-lookup` in `tests/ci_shards.json` and in `scripts.yml`'s matrix.
- **R12.** `[PR1]` `worker/README.md` documents the prompt additions, the header strip, the lookup, its failure reasons, the lookup probe and its `/health` fields, the log fields and the lock wait. `docs/adr/0006-lean-worker.md` records the lookup, that its forbidden filter is not part of the ban, and that the lookup probe never gates jobs. `CLAUDE.md` names the `signatures` mode and the `worker-lookup` shard.
- **V1.** After the merge, the ansible session redeploys `lean_worker` at the merge SHA. `worker_client.py health` from `claude` shows that SHA with `sandbox_ok: true`, `lookup_ok: true` and `model_reachable: true`, and `worker_client.py selftest` exits 0.
- **V2.** A smoke test on the training goals, not a measure of general proving: on the deployed worker, `worker_client.py prove euclid Euclid.exists_prime_gt` and `worker_client.py prove euclid Euclid.infinite_primes` run 3 times each, one at a time in the background, and close in at least 2 of 3 runs per goal. The PR body records every run's status, attempts, completion tokens, wall time and each attempt's `lookup` field.
- **V3.** Each proof closed in V2, spliced into `euclid/Euclid/Basic.lean`, passes `make fidelity LIB=Euclid`, `make build LIB=Euclid` and `make check-proofs LIB=Euclid` locally. The PR body records the output lines.
- **V4.** Across V2: every `refused:build` attempt with a non-empty name list has `lookup` `ok known=<k> unknown=<u>` and none is `failed:`; no name passed with `!` appears in a `KNOWN` line of any `feedback`; at least one `KNOWN` line names a constant the next attempt's `proof` uses; and the largest `lookup_s` is at most 60. The PR body records those counts, the largest `lookup_s`, how many `UNKNOWN` names the next proof dropped or replaced by a listed nearest name, and one quoted `UNKNOWN` block if any occurred.
- **V5.** The PR's `scripts.yml` run shows the `worker-lookup` shard and every shard whose test files the PR changes under 10 minutes.
- **N1.** No change to `/check`'s stages, verdicts or response fields for any request, and `/check` never runs the lookup; only its lock wait changes (R9).
- **N2.** No new Python dependency; no change to the model, its endpoint, its hardware, `reasoning_effort` or `worker/settings.json`'s values.
- **N3.** No multi-turn conversation or model tool call: each attempt is one prompt and one reply.
- **N4.** No goal-specific hint: nothing in `worker/` names `Euclid` or a Euclid lemma.
- **N5.** CI never calls the worker.

## Multi-Lens Review

Rounds 1–4 reviewed earlier revisions. They are history: the findings below are what shaped this revision, and each needs an operator disposition at Step 9. Requirement numbers in each table are those of the commit it reviewed.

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

### Round 4, at `f1ebadd` (the round-3 revision)

| Lens        | Finding | Author response | Operator (Step 9) |
| ----------- | ------- | --------------- | ----------------- |
| goal-fit, risk | R11 put the lookup check in the sandbox self-test, whose failure refuses every `/check` and `/prove` job: an advisory feature could take the worker down, against N1. | Separate `lookup_ok` and `lookup_detail` on `/health`, never gating jobs; `selftest` fails on it (R10). | |
| risk        | The root-search cap left namespaced searches unbounded; nobody had measured them on full Mathlib. | Measured: one environment walk 8.4 s, about 0.3 ms per comparison, 22 names 71.7 s in one pass. One walk for all names and a 200000-comparison budget (R5). | |
| goal-fit, ergonomics, risk | R4's "untruncated output" read as raw `lean --json` stderr, where its block pattern never matches. | R4 names the joined `_build_findings` lines; "warning-only `--wfail`" reworded to an in-region warning. | |
| risk        | R3 did not limit the strip to `/prove`; stripping in `pipeline.check` would turn a `/check` refusal into a pass. | R3 is `/prove`-only; a `/check` candidate is never changed, and a test pins it. | |
| ergonomics  | The `.`-or-`_` rule collects tactic names; `by_contra` is a Mathlib constant, so it would be shown as a cited lemma and satisfy V4's `k ≥ 1` alone. | Tactic-position names are dropped (R6); V4 now needs a `KNOWN` name the next proof uses. | |
| ergonomics  | Failure reasons and the warning text were undefined; R6 left the unknown-name quote form to guesswork; a missing module source went to stderr. | Reasons pinned, the warning carries the output tail (R7); the quote form written out (R6); a missing source prints `signatures: <module>: <reason>` and exits 1 (R5). | |
| adversarial, goal-fit, ergonomics, risk | V2 passes with a dead lookup (about 0.67–0.78 from v5's rates); V4 passed a wrong lookup; the self-test covered only the trivial path. | V2 called a smoke test on the training goals. V4 adds: no `!` name comes back `KNOWN`, a `KNOWN` name is used next, `lookup_s` at most 60, and it reports adoption counts. Scope and projection paths stay covered in CI only. | |
| adversarial | The pooled p≈0.02 counts the data that chose the goal; the first ablation's arms competed for the lock. | Evidence states 0.10 as the confirmatory figure and the pooled one as not confirmatory. | |
| adversarial, goal-fit | Which half of the lookup helps was unknown. | Checked the logs: both arms drop every build-unknown name (7/7, 5/5), and 57 of 91 errors are type or argument mismatches. The never-use list was dropped as unmeasured and redundant. | |
| goal-fit    | `lookup_s` and the journal line had no consumer. | `lookup_s` has V4's bound; the journal line is what remains when the client times out. | |
| ergonomics  | `tooling-lean` ran 413–594 s, so V5 could fail on a shard the PR never touches; new tests could land in `test_check_proofs_lean.py`. | All new tests in `tests/test_worker_lookup.py` (R11); V5 covers only the new shard and the shards the PR changes. | |
| ergonomics  | Lean may report invented field names as something other than `Unknown constant`. | Checked the logs: all 18 invented names produced `Unknown constant`; nothing else appeared. | |
