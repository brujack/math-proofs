# D3: the worker's prove loop, with lemma grounding

- **Sub-project:** D3, the follow-up to D (`2026-12-08-euclid-and-lean-worker-design.md`)
- **Scope:** `worker/lean_worker.py`, `worker/pipeline.py`, `scripts/CheckProofs.lean`, `worker/settings.json`, the worker's tests and docs

## Problem

The goal of D was a worker that proves goals with the local model. The worker is deployed at `9e0b4a06` on `workstation`, and checks V2–V6 passed. But in V6 the worker's model closed only the eight trivial theorems in `euclid/Euclid/Basic.lean`. The two real ones stayed `open` after 8 attempts each: `Euclid.exists_prime_gt` (twice, in context and alone in its file) and `Euclid.infinite_primes`. The proofs merged in PR1 were written by a Claude session, not by the worker.

## What the attempts show

On 2026-12-10 a harness in the session scratchpad replayed the worker's own prove loop. It used the same prompt (`build_prompt`), settings (`worker/settings.json`), proof extraction (`extract_proof`) and candidate-token filter. Each candidate went to the deployed worker's `POST /check`, and every model reply and refusal detail was logged. The model is `qwen4:35b-a3b` at `http://workstation.home.conecrazy.ca:8081`. Population: one model on one host, two goals, 8 attempts per goal per variant, one run per variant. Each figure below is a single run, not a rate.

The four attempts of the deployed loop on `Euclid.exists_prime_gt` failed like this:

- Two replies repeated the whole `theorem Euclid.exists_prime_gt … := by …` declaration, so the pre-pass saw the theorem declared twice.
- One reply was a tactic block with no leading `by`. Its mathematics was right.
- One had real errors, for example `Nat.lt_or_ge` used the wrong way round.

Once the formatting was fixed, every failure was a wrong Mathlib name or signature:

- names that do not exist: `Nat.dvd_sub'`, `Nat.minFacPrime`, `Set.infinite_of_forall_exists_gt`;
- the wrong argument to `Nat.dvd_factorial`;
- the direction of `Nat.dvd_add_iff_left` and `Nat.dvd_add_iff_right`.

The model never cited a banned lemma. Its outline was right every time: take the least prime factor of `n! + 1`.

| Variant  | Change                                             | `exists_prime_gt`     | `infinite_primes`                                 |
| -------- | -------------------------------------------------- | --------------------- | ------------------------------------------------- |
| deployed | none                                               | open, 8 attempts (V6) | open, 8 attempts (V6)                             |
| v1       | prompt rule and header strip                       | open, 8               | not run                                           |
| v2       | v1, plus errors-only feedback and signature lookup | open, 8               | open, 8 (the same unknown name 7 times)           |
| v3       | v2 with `reasoning_effort: high`                   | **pass**, attempt 7   | 2 of 2 `no_proof` at the 16384-token cap; stopped |
| v4       | v2, plus `by` insertion and the unknown-name list  | **pass**, attempt 5   | **pass**, attempt 3                               |

v4's `exists_prime_gt` proof passed `make fidelity`, `make build` and `make check-proofs` locally (`axioms within {propext, Classical.choice, Quot.sound}`). v4 is the design below. v3 is not: high reasoning effort spent the whole token budget without producing a proof, and the 2026-12 model trial had already recorded the same pattern.

## Design

Every change sits before the pipeline's checks. A candidate still goes through the pre-pass, build, unpack and check steps unchanged, so no change here can make a wrong proof pass.

1. **Prompt rule.** `build_prompt` adds one paragraph after its instruction line. It tells the model to reply with only the text that replaces `sorry`, not to repeat the `theorem` line, and to start a tactic proof with `by`.
2. **Header strip.** After `extract_proof`, the worker removes a leading declaration of the target itself: `theorem` or `lemma`, then the target's full name as a whole token, through the first `:=` outside parentheses, brackets and braces. A declaration of any other name is left as it is, and the pre-pass refuses it as before.
3. **`by` insertion.** After the header strip, a body whose first token is one of a fixed list of tactic keywords gets `by\n  ` put in front of it. A body starting with `by`, `fun`, `⟨`, a name or anything else is left alone.
4. **Errors-only feedback.** For a `refused:build` result, the next prompt carries only the `error:` blocks of the build detail. A block starts at a line `<path>:<line>:<col>: error:` and runs to the next such line of any severity. When no block parses, the detail is passed on unchanged. The detail cap (`PROMPT_DETAIL_CAP`, 8000 characters) applies to the whole feedback, lookup included.
5. **Signature lookup.** A new `CheckProofs.lean` mode, `signatures <module> <name>…`. It loads the target module's imports, the environment the candidate elaborates in. For each name it prints either `KNOWN <name> : <type>`, or `UNKNOWN <name>; nearest:` followed by up to 6 lines `<name> : <type>`. Those are existing, non-internal constants in the same namespace, ordered by the edit distance of the last name component, then by name. The worker runs it in the sandbox, through the same `check_mode` path as the other modes, only after a `refused:build`. It looks up the qualified names in the candidate (dotted, starting with an upper-case component), deduplicated, sorted and capped at 24. Names listed in the request's `forbidden.json` are never looked up, and any output line naming one is dropped. The lookup has its own timeout, `signatures_timeout_s` in `worker/settings.json`, 120 s. If it fails or times out, the attempt goes on without it and the worker logs a warning. The output is appended to the feedback under a fixed heading.
6. **Unknown-name list.** Every name the lookup reports `UNKNOWN` is kept for the rest of the job, and every later prompt names them in one fixed sentence.

`/check`, the pre-flight, the `/prove` request and its log format, and the model settings (`reasoning_effort` included) do not change.

## Testing

TDD in the worker's existing suites, with the fake model server and the core-only fixtures:

- the header strip, the `by` insertion and the errors-only filter, each on its own, with boundary cases;
- a `/prove` run in which the fake model gives a header-wrapped reply, then a reply with no `by`, then a passing body;
- a run in which the first build fails on an unknown name, and the next prompt carries the lookup heading and the unknown-name sentence;
- the `signatures` mode on the `worker-probes` fixture, for a known name, an unknown name and a name listed in `forbidden.json`.

A new test file joins a CI shard in `tests/ci_shards.json`, and each shard must stay under 10 minutes on 2 CPUs.

## Requirements

- **R1.** `[PR1]` `build_prompt`'s text always contains this paragraph, after the instruction to reply in one ```lean block: "Rules: reply with the text that replaces `sorry`, nothing else. Do not repeat the `theorem` line or its signature. A tactic proof starts with `by`."
- **R2.** `[PR1]` After `extract_proof`, the worker removes a leading `theorem` or `lemma` declaration whose name is exactly the request's `theorem` (as a whole token), through the first `:=` outside `()`, `[]` and `{}`, plus the whitespace after it. A reply that declares any other name is left unchanged.
- **R3.** `[PR1]` After R2, a body whose first word is one of `have`, `intro`, `intros`, `rintro`, `refine`, `obtain`, `rcases`, `cases`, `induction`, `rw`, `simp`, `exact`, `apply`, `constructor`, `by_contra`, `use`, `omega`, `norm_num`, `calc`, `show`, `unfold`, `suffices`, `contrapose`, `specialize`, `linarith`, `nlinarith`, `decide`, `trivial`, `aesop`, `positivity` gets `by\n  ` put in front of it. Any other body, one starting with `by` included, is unchanged.
- **R4.** `[PR1]` After a `refused:build` attempt, the next prompt's feedback holds only the build detail's error blocks. A block starts at a line matching `<path>:<line>:<col>: error:` and ends before the next line matching `<path>:<line>:<col>: (error|warning|info):`. When no block parses, the detail is passed on unchanged. The 8000-character `PROMPT_DETAIL_CAP` applies to the whole feedback.
- **R5.** `[PR1]` `scripts/CheckProofs.lean` has a mode `signatures <module> <name>...` that loads the module's imports. It prints `KNOWN <name> : <type>` for a constant in that environment. For any other name it prints `UNKNOWN <name>; nearest:` and then up to 6 lines `<name> : <type>`: existing non-internal constants with the same namespace prefix, ordered by edit distance of the last component, then by name. It exits 0.
- **R6.** `[PR1]` After a `refused:build` attempt, the worker runs the `signatures` mode in the sandbox through `check_mode`. Its names are the candidate's qualified names (a dotted identifier whose first component starts with an upper-case letter), deduplicated, sorted and capped at 24. Any name listed in the request's `forbidden.json` is removed first. The output is appended to the feedback after the heading "The real Mathlib signatures of the names your proof used (UNKNOWN: the name does not exist; the nearest real names follow):".
- **R7.** `[PR1]` The worker drops every `signatures` output line that contains, as a whole token, a constant listed in the request's `forbidden.json`. No prompt ever includes a lookup line naming a listed constant.
- **R8.** `[PR1]` `worker/settings.json` has `"signatures_timeout_s": 120`. The `signatures` run uses it as its timeout. If it times out, exits non-zero or exceeds the stdout cap, the attempt goes on with no lookup text, and the worker logs a warning that names the attempt.
- **R9.** `[PR1]` Every name that the lookup reports `UNKNOWN` during a `/prove` job is kept until that job ends. Every later prompt in the same job ends with "These names do not exist in Mathlib; never use them: " followed by the names, sorted, each in backticks, joined by ", ", and a final ".".
- **R10.** `[PR1]` `POST /check`, the pre-flight, the `POST /prove` request and response schema, and the `/prove` log entry fields are unchanged; `worker/settings.json` keeps `"reasoning_effort": "low"`.
- **R11.** `[PR1]` Tests cover R1–R9 with the fake model server: R2 on its own target and on a different name; R3 for each listed keyword class and for a body starting with `by`; R4 with and without parseable blocks; a `/prove` run closing after a header-wrapped reply, then a reply with no `by`; a run whose second prompt carries the R6 heading and the R9 sentence; the R5 mode on `tests/fixtures/worker-probes/` for a known name, an unknown name, and a name listed in its `forbidden.json` (absent from the worker's prompt); and the R8 timeout path.
- **R12.** `[PR1]` `worker/README.md` documents the prove loop's feedback (R1–R9). `docs/adr/0006-lean-worker.md` records the lookup as a sandboxed step that runs only after a build refusal, and the reason forbidden names are filtered out. `CLAUDE.md` names the `signatures` mode among `CheckProofs.lean`'s modes.
- **V1.** After the merge, the ansible session redeploys `lean_worker` at the merge SHA. `worker_client.py health` from `claude` shows that SHA with `sandbox_ok: true` and `model_reachable: true`, and `worker_client.py selftest` exits 0.
- **V2.** On the deployed worker, `worker_client.py prove euclid Euclid.exists_prime_gt` and `worker_client.py prove euclid Euclid.infinite_primes`, run in the background, each return `closed` within 8 attempts. The PR body records each goal's attempts, completion tokens and wall time. The run is repeated once per goal and both results are recorded, because one run is a single draw.
- **V3.** Each proof closed in V2, spliced into `euclid/Euclid/Basic.lean`, passes `make fidelity LIB=Euclid`, `make build LIB=Euclid` and `make check-proofs LIB=Euclid` locally. The PR body records the output lines.
- **V4.** The PR body records the wall time of the `signatures` step in at least one V2 attempt, which must be under `signatures_timeout_s`.
- **N1.** No change to `/check`'s verdicts: a candidate that `/check` refuses today is refused after this change too.
- **N2.** No new Python dependency, and no change to the model, its endpoint or `reasoning_effort`.
- **N3.** The worker writes no file in any working tree, and no prompt names a constant listed in the request's `forbidden.json` through the lookup.
- **N4.** No goal-specific hint: nothing in the worker names `Euclid`, a Euclid lemma or a goal of any project.
