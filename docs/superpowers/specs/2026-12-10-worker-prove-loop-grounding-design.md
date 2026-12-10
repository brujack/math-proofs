# D3: an agentic `/prove` with sandboxed tools

- **Sub-project:** D3, the follow-up to D (`2026-12-08-euclid-and-lean-worker-design.md`)
- **Scope:** `worker/`, `scripts/CheckProofs.lean`, `scripts/worker_client.py`, a new `worker/bench/` goal set, their tests and docs
- **Path:** agreed by math-proofs and ai-config on 2026-12-10, after the operator delegated it ("you guys work out the best path forward"). It is recorded in ai-config `docs/knowledge/math-proofs-local-worker-endpoint.md` under "Path agreed". This spec still needs the operator's approval.

## Problem

D's worker is deployed at `9e0b4a06` on `workstation`, and its V2–V6 checks passed. But its model, `qwen4:35b-a3b` at `reasoning_effort: low`, never proved Euclid itself. Both non-trivial theorems, `Euclid.exists_prime_gt` and `Euclid.infinite_primes`, stayed `open` after 8 attempts each in V6. The proofs merged in PR1 were written by a Claude session.

## Evidence (2026-12-10)

**Population.** All of these runs used:

- one model, `qwen4:35b-a3b` at `reasoning_effort: low`;
- one host, the deployed worker's `POST /check` on `workstation`;
- two goals, Euclid's two non-trivial theorems.

Each arm ran outside the worker, in a session-scratchpad harness that copies the worker's prompt, settings, proof extraction and candidate-token filter. These figures cover Euclid on this model only. Euclid is probably the most-trained theorem in existence, so they show that the loop works, not that the model can prove in general (see R12).

**How the one-shot loop fails.** In the deployed loop's own failures, 2 of 4 replies repeated the whole `theorem … :=` line, and 1 left out `by`. With those fixed, every remaining failure was a Mathlib name or signature: invented names (`Nat.dvd_sub'`, `Nat.minFacPrime`, `Set.infinite_of_forall_exists_gt`), a wrong argument to `Nat.dvd_factorial`, or the `.mp`/`.mpr` direction of `Nat.dvd_add_iff_left`/`_right`. The model's outline was right every time, and it never cited a banned lemma.

**Ablation**, 3 runs per goal per arm. Each one-shot run had up to 8 attempts, and each agent run up to 20 turns.

| Arm           | What the model gets                                         | `exists_prime_gt`                               | `infinite_primes`                             |
| ------------- | ----------------------------------------------------------- | ----------------------------------------------- | --------------------------------------------- |
| deployed (V6) | the worker as merged                                        | 0 of 1 runs                                     | 0 of 1 runs                                   |
| v5            | prompt rule, header strip, errors only, its previous proof  | 1 of 3 (attempt 7; two runs open after 8)       | 3 of 3 (attempts 2, 2, 2) |
| v6            | v5 plus a name and signature lookup                         | 3 of 3 (attempts 3, 2, 3)                       | 3 of 3 (attempts 1, 2, 5)                     |
| agent         | multi-turn conversation with `check` and `signatures` tools | 3 of 3 (9, 3, 4 turns; 4689, 2189, 1977 tokens) | 3 of 3 (4, 5, 2 turns; 1206, 721, 562 tokens) |

The agent called `signatures` in all 6 runs, mostly before its first `check`. It never used a name that does not exist. Every `check` it failed was a type or tactic error, which it fixed within the same conversation.

**Tool calls.** llama-server serves qwen4 with OpenAI-style tool calls. A single probe returned `finish_reason: tool_calls` with valid JSON arguments in 99 completion tokens.

**Lookup environment.** An earlier lookup loaded only the target's imports. That reported names declared earlier in the same module, such as `Euclid.exists_prime_gt`, as `UNKNOWN`. It also reported `.mp`/`.mpr` projections such as `Nat.dvd_one.mp` as `UNKNOWN`: 4 of its 5 `UNKNOWN` verdicts were wrong. The lookup used by v6 and the agent loads the module text before the target, and it resolves a name to its longest existing prefix. A known-answer check gave:

- `Euclid.exists_prime_gt` → `KNOWN`;
- `Nat.dvd_one.mp` → `KNOWN Nat.dvd_one`;
- `Set.mem_setOf.mpr` → `KNOWN Set.mem_setOf`;
- `Nat.dvd_sub'` → `UNKNOWN`, with `Nat.dvd_sub` the first suggestion.

**Models.** ai-config's scoping found that both 2026 Lean-specialist models are agents: Leanstral 1.5 (multi-turn with compiler feedback) and Goedel-Prover-V3 (a bash-tool agent). The whole-proof models that fit a one-shot loop were trained on Lean 4.9-era Mathlib. A one-shot `/prove` could not run either current specialist well, so this design is also the prerequisite for D4's model trial.

## Design

`/prove` becomes a conversation. The worker sends the model the target's module (target body `sorry`) and a fixed set of tools. It runs each tool call the model makes, returns the result as a tool message, and repeats. The job ends when a `check` returns `PASS` or when a budget runs out.

### The tools

Each tool is a one-shot sandboxed call on the existing bwrap path. Each holds the worker's checker lock, as `/check` does. Nothing persistent runs: no Lean language server, no shell.

1. **`check(proof)`.** The model's text replaces `sorry`, through the existing `/check` pipeline, so its verdict is `/check`'s verdict exactly. Before splicing, the worker removes a leading declaration of the target itself, matching only the target's full name. The result is `PASS`, or `refused:<step>` followed by only the `error:` blocks of the detail, capped at 6000 characters.
2. **`signatures(names)`.** A new `CheckProofs.lean` mode, `signatures`, elaborates the target module's text before the target (its imports plus its earlier declarations), in a job that builds the target's project imports first, as `/check` does. For each name it finds the longest existing prefix (`Nat.dvd_one.mp` → `Nat.dvd_one`) and prints `KNOWN <name> : <type>`. A name with no existing prefix of two or more components gets `UNKNOWN <name>; nearest:`, followed by up to 6 lines `<name> : <type>`: existing non-internal constants in the same namespace, ordered by edit distance of the last component, then by name. A name listed in the request's `forbidden.json` is never looked up, and any output line naming one as a whole token is dropped.

The `forbidden.json` filter is a courtesy, not part of the ban. The prompt already contains the module source, which can name banned lemmas, for example in a `type_of%` converse. The ban itself is `/check`'s forbidden-closure walk.

### The loop

- **Messages.** The system message names the tools and says to confirm Mathlib names with `signatures` before relying on them and to stop when `check` returns `PASS`. The first user message is the module source with the target's body `sorry`, and the target's name.
- **Fallback for models without tools.** A reply with no tool call but a ```lean block counts as a `check` of that block. A reply with neither gets one fixed nudge: "Use the tools: call `check` with a proof." This keeps whole-proof models usable.
- **Budget.** Per job: `max_turns` (24 model calls), `max_checks` (8 `check` runs, the existing `attempts` request field), and `job_timeout_s` (5400). The first limit hit ends the job `open`.
- **Context.** The worker estimates the conversation's size as characters ÷ 3. When the estimate exceeds `context_budget_tokens` (24000), it drops the oldest tool results, replacing each with "[earlier result dropped]". The system message, the first user message and the last 4 messages are always kept.
- **Model selection.** `worker/settings.json` names the model alias and the tool protocol (`openai`). The endpoint stays `LEAN_WORKER_MODEL_URL`. Serving a second model means a second llama-server instance with its own URL, which is a terraform_ansible role change (D4).

### What a caller sees

The `/prove` response keeps its `status`, `proof` and top-level fields. Its `log` becomes one entry per model turn: `{"turn", "tool", "outcome", "completion_tokens", "wall_s"}`.

- `tool` is `check`, `signatures`, `text` or `nudge`.
- For a `signatures` turn, `outcome` is `known=<k> unknown=<u>`, and the entry adds `"lookup_s"`.

The worker journal gets one `log.info` line per turn with the same fields, plus the `UNKNOWN` names. `worker_client.py prove` prints the log. Its client-side timeout becomes `job_timeout_s` plus 600 s, read from the same constant the worker validates.

### The goal set

`worker/bench/goals.json` holds 12 goals. Each is a request the worker accepts as it is: a one-module project whose single theorem has body `sorry`, with a `forbidden.json` that bans the Mathlib lemma it restates, so citing it is refused. The goals are current-Mathlib statements, none a textbook-famous theorem:

- 4 elementary number theory: divisibility, gcd, primes, `Nat.factorial`;
- 3 finite sums or products over `Finset.range`;
- 3 order or inequality facts on `ℕ`, `ℤ` or `ℝ`;
- 2 set or function facts: images, injectivity.

`scripts/worker_bench.py` runs `prove` on each goal against `MATH_PROOFS_WORKER_URL`, one at a time. It writes a Markdown table to stdout: goal, status, turns, checks, completion tokens, wall time. No CI job runs it.

## Testing

TDD with the fake model server, extended to return scripted tool calls:

- each tool's result format;
- the header strip;
- each budget limit;
- the no-tool fallback and the nudge;
- context trimming;
- the per-turn log;
- forbidden filtering.

The `signatures` mode is tested on `tests/fixtures/worker-probes/` for:

- a known name;
- a name declared earlier in the same module;
- a projection;
- an unknown name;
- a banned name.

The new tests go in the `worker-pipeline` or `worker-faults` shard, which have about 2 minutes of headroom. `tooling-lean` measured 9m54s and takes no new file. Every shard stays under 10 minutes on 2 CPUs.

## Requirements

- **R1.** `[PR1]` `POST /prove` runs a conversation: each model call sends the full message list and the tool definitions `check` and `signatures` as OpenAI-style `tools`. Each tool call in a reply is executed and its result appended as a `tool` message with the call's `id`, before the next model call.
- **R2.** `[PR1]` The `check` tool takes `{"proof": <string>}`. The worker first removes a leading `theorem` or `lemma` declaration whose name is exactly the request's `theorem` (as a whole token), through the first `:=` outside `()`, `[]` and `{}` and the whitespace after it. It then runs the existing `/check` pipeline on the result and returns `PASS`, or `refused:<step>` and a newline followed by only the detail's error blocks, capped at 6000 characters. A block starts at a line matching `<path>:<line>:<col>: error:` and ends before the next line matching `<path>:<line>:<col>: (error|warning|info):`. When no block parses, the detail is returned whole, under the same cap.
- **R3.** `[PR1]` `scripts/CheckProofs.lean` has a mode `signatures <module> <target> <name>...`. It elaborates the module's text that precedes the target's declaration and its docstring, then prints, for each name: `KNOWN <name> : <type>`, for the longest prefix of the name, of at least two components, that is a constant in that environment; otherwise `UNKNOWN <name>; nearest:`, followed by up to 6 lines `<name> : <type>`: non-internal constants with the same namespace prefix, ordered by edit distance of the last component, then by name. It exits 0.
- **R4.** `[PR1]` The `signatures` tool takes `{"names": [<string>...]}`. It drops any name listed in the request's `forbidden.json`, keeps at most 24, and runs the R3 mode in the sandbox, in a job that first builds the target's project imports. It removes every output line that contains a listed constant as a whole token, and returns the rest, or `(no output)`.
- **R5.** `[PR1]` A model reply with no tool call and a ```lean block is executed as a `check` of that block's body. A reply with neither is answered with the user message "Use the tools: call `check` with a proof." Both count as turns.
- **R6.** `[PR1]` `worker/settings.json` adds `"max_turns": 24`, `"job_timeout_s": 5400`, `"context_budget_tokens": 24000` and `"tool_protocol": "openai"`. A job ends `open` at whichever comes first: 24 model calls, the request's `attempts` `check` runs (1 to 8, default 8), or 5400 s.
- **R7.** `[PR1]` Before each model call, if the message list's total characters ÷ 3 exceed `context_budget_tokens`, the worker replaces the oldest `tool` message contents with "[earlier result dropped]", one at a time, until the estimate fits or only the system message, the first user message and the last 4 messages remain unchanged.
- **R8.** `[PR1]` The system message is fixed text. It names the two tools, says to confirm Mathlib names with `signatures` before relying on them, says a `check` proof replaces `sorry` (a tactic proof starts with `by`), and says to stop when `check` returns `PASS`. The first user message contains the target module's source with the target's body `sorry`, and the target's fully qualified name.
- **R9.** `[PR1]` The `/prove` response's `log` has one entry per model call: `{"turn": n, "tool": <"check" | "signatures" | "text" | "nudge">, "outcome": <string>, "completion_tokens": n, "wall_s": x}`. A `signatures` entry's `outcome` is `known=<k> unknown=<u>` and it adds `"lookup_s": x`. The worker writes one `log.info` line per entry with the same fields and the `UNKNOWN` names. `status`, `proof` and the other response fields keep their R14 meaning.
- **R10.** `[PR1]` Every tool runs through the existing sandbox path (`_Run.sandboxed`) and holds the worker's checker lock for its duration. No tool starts a process that outlives its call.
- **R11.** `[PR1]` `scripts/worker_client.py prove` derives its timeout as `job_timeout_s + 600` from `worker/settings.json` and prints each log entry.
- **R12.** `[PR1]` `worker/bench/goals.json` holds exactly 12 goals: 4 elementary number theory, 3 finite sum or product, 3 order or inequality, 2 set or function. Each is a `/prove` request for a one-module project with one theorem whose body is `sorry` and a `forbidden.json` naming the Mathlib lemma it restates. `scripts/worker_bench.py` runs `prove` on each goal in order against `MATH_PROOFS_WORKER_URL` and prints a Markdown table: goal, status, turns, checks, completion tokens, wall seconds.
- **R13.** `[PR1]` Tests cover R1–R12 with the fake model server scripted to return tool calls, including: a job that closes after `signatures` then `check`; R2 on its own target and on a different name; R2's error-only filter with and without parseable blocks; each R6 limit ending a job `open`; R5's fallback and nudge; R7 trimming that never drops the system or first user message; the R9 log entries; the R3 mode on `tests/fixtures/worker-probes/` for a known name, an earlier declaration in the same module, a projection, an unknown name and a name listed in its `forbidden.json` (absent from the tool result); and a test that every goal in `worker/bench/goals.json` passes the worker's request validation.
- **R14.** `[PR1]` `worker/README.md` documents the conversation, the tools, the budgets, the log and the goal set. `docs/adr/0006-lean-worker.md` records the agentic `/prove`, the one-shot-sandbox rule for tools, and that the lookup's forbidden filter is not part of the ban. `CLAUDE.md` names the `signatures` mode, `worker/bench/` and `scripts/worker_bench.py`.
- **V1.** After the merge, the ansible session redeploys `lean_worker` at the merge SHA. `worker_client.py health` from `claude` shows that SHA with `sandbox_ok: true` and `model_reachable: true`, and `worker_client.py selftest` exits 0.
- **V2.** On the deployed worker, `worker_client.py prove euclid Euclid.exists_prime_gt` and `worker_client.py prove euclid Euclid.infinite_primes`, run in the background 3 times each, close in at least 2 of 3 runs per goal. The PR body records every run's status, turns, checks, completion tokens and wall time.
- **V3.** Each proof closed in V2, spliced into `euclid/Euclid/Basic.lean`, passes `make fidelity LIB=Euclid`, `make build LIB=Euclid` and `make check-proofs LIB=Euclid` locally. The PR body records the output lines.
- **V4.** `scripts/worker_bench.py` runs once against the deployed worker with `qwen4:35b-a3b`. The PR body records its table as the baseline for D4. No pass rate is required.
- **V5.** The PR body records at least one `signatures` turn's `lookup_s` from the worker journal, and the count of journal warnings from failed tool runs across V2 and V4.
- **N1.** No change to `/check`'s verdicts: a candidate `/check` refuses today is refused by the `check` tool and by `/check` after this change.
- **N2.** No new Python dependency; no change to the model, its endpoint, its hardware or `reasoning_effort`.
- **N3.** No tool runs a shell, a Lean language server or any process that outlives one tool call, and the worker writes no file in any working tree.
- **N4.** No goal-specific hint: nothing in `worker/` names `Euclid`, a Euclid lemma or a goal of `worker/bench/goals.json`.
- **N5.** CI never calls the worker or runs `scripts/worker_bench.py`.
