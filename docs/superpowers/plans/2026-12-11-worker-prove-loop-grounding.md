# D3: Grounded Feedback for the One-Shot `/prove` Loop — Implementation Plan

> **Status: DONE**

spec: docs/superpowers/specs/2026-12-10-worker-prove-loop-grounding-design.md

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Ground each `/prove` retry in the build's real errors, the previous proof and the real Mathlib signatures of the names the proof used, without changing `/check`.

**Architecture:**

- **Lean.** `scripts/CheckProofs.lean` gains a `signatures` mode (R5): it elaborates the target module's text before the target and resolves each name in that scope.
- **Pipeline.** `worker/pipeline.py` keeps the untruncated build findings on `Refused`, and gains `check_with_lookup` (the `/prove` path: check, then the lookup in the same job) and `run_signatures` (a standalone run of the mode in a fresh job, used by tests and the `/health` probe).
- **Pure helpers.** A new `worker/lookup.py`, stdlib only, holds name collection (R6), the error-block filter (R4), the feedback text (R7) and the probe's output check (R10).
- **Worker.** `worker/lean_worker.py` changes the prompt (R1, R2), strips the header (R3), adds the log fields and journal line (R8), the `/check` lock wait (R9) and the lookup probe and its `/health` fields (R10).
- **Client.** `scripts/worker_client.py` changes `PROVE_TIMEOUT_S` and `selftest`'s WARN line.

**Tech Stack:** Lean 4.36.0, Mathlib `fc4f59e5`, bubblewrap, Python 3 stdlib (unittest), ruff 0.17.4, pyright 1.1.411.

## Global Constraints

- **Location.** All work happens in `.worktrees/d3-prove-grounding` on branch `feat/d3-prove-grounding`, created from `origin/master` at or after `41590b2`. Create `.venv` there from `requirements-dev.txt`, and put `.venv/bin` first on `PATH`.
- **Spec is source of truth.** Each task builds its spec R items verbatim, strings and values included. Print them with `python3 ~/.claude/scripts/spec_contract.py docs/superpowers/specs/2026-12-10-worker-prove-loop-grounding-design.md`. The Design section explains them; where the two differ, the R item wins.
- **Git variables.** Every `lake`, `lean` and `git` call from Python or shell strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE`.
- **Lean only in bwrap.** No test or command runs `lean` or `lake env lean` outside `/usr/bin/bwrap`. Tests use `tests/worker_support.py`'s `PipelineCase`, whose context runs every step through the sandbox.
- **Thread pools.** Any thread pool in a test is sized by `lean_pool.workers` (`tests/test_lean_pool.py` enforces it).
- **Stdlib only.** Nothing in `worker/` or `scripts/worker_client.py` imports a third-party package (`tests/test_worker_hygiene.py`).
- **No Euclid hint (N4).** Nothing in `worker/` names `Euclid` or a Euclid lemma.
- **`/check` unchanged (N1).** `run_check`'s stages, verdicts and response fields stay as they are; only its lock wait and the point where it reads the sandbox verdict change.
- **Suite length.** `make test-python` takes about 13 minutes, past the Bash tool's 600 s cap. Task gates run their own shard or test modules; the orchestrator runs the full `make test` once after the last task.
- **New test file.** Every new test goes in `tests/test_worker_lookup.py` (R11), in the `worker-lookup` shard. Existing test files change only where a change here breaks an assertion they make.

---

### Task 1: The `signatures` mode and its shard

```yaml-task
id: 1
description: Add CheckProofs.lean's signatures mode, pipeline.run_signatures, its fixture tests and the worker-lookup CI shard
role: executor
model: sonnet
tdd: required
requirements: [R5]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-lookup
    exit_code: 0
    stderr_match: 'Ran [1-9][0-9]* tests'
  - cmd: python3 -m unittest tests.test_ci_shards tests.test_workflows
    exit_code: 0
  - cmd: pyright
    exit_code: 0
max_retries: 3
files_touched: [scripts/CheckProofs.lean, worker/pipeline.py, tests/test_worker_lookup.py, tests/ci_shards.json, .github/workflows/scripts.yml]
depends_on: []
```

**Files:** `scripts/CheckProofs.lean`, `worker/pipeline.py`, `tests/test_worker_lookup.py` (new), `tests/ci_shards.json`, `.github/workflows/scripts.yml`.

Build R5 exactly. Notes from the measured harness (`docs/superpowers/specs/2026-12-10-d3-ablation/gen3.py.txt` is a working `#eval` version of the resolution; port its logic, not its file-generation approach):

- **Mode wiring.** Add `signatures` to `main`'s takes-options list and mode list, to the usage string, to the initializer-scan list, and to all three `requireInProject` lists (`isCandidate`, `optional`, the source-path list). Arguments: `signatures <Module> <target> [--budget <n>] <name>...`.
- **Prefix.** Locate the target command with `parseWithoutElab` (as `checkLocate` does) and take the source text before the command's first byte (its docstring is part of the command). Drop a `module` line and `public section` lines and read `public import` as `import` (R5; measured: the header as written gives 159711 constants, rewritten 239727). Elaborate the prefix the way `elaborateInput` does, but on any error-severity message print `signatures: <module>: <first error text>` and exit 1; warnings are allowed.
- **Resolution.** Run in the elaborated command state, so `namespace` and `open` apply: `resolveGlobalName`; one trailing field resolves against the conclusion after `forallTelescope` (syntactic, NOT `forallTelescopeReducing`: measured, the reducing form turns `1 ≠ 0` into `False`), retrying with the head unfolded one step until it no longer unfolds; a numeric last component is a `.num` name component that `resolveGlobalName` never splits, so resolve the prefix directly. Print `<name>` without its `!`, types with `ppExpr` under default options.
- **Ranking.** One walk of `env.constants` collecting candidates for every unresolved printable name's prefix; then rank in argument order under the budget (default 200000, `--budget <n>`), Levenshtein on the last component, ties by name, top 6.

`pipeline.run_signatures(ctx, request, names, budget=None, timeout_s=None) -> sandbox.RunResult`: a fresh job (as `_execute` makes one, deleted after), the request's files written unspliced, then `check_mode("lookup", "signatures", module, theorem, *budget_args, *names)` under a deadline of `timeout_s` or `ctx.compile_timeout_s`. It does not build siblings; fixtures import only core.

Tests (R11's mode list, on `request(...)` files from `tests/worker_support.py` with a custom `WorkerProbes/Main.lean` text; core Lean only): exact name; root-namespace name (`id`); a name declared earlier in the module; a name reached through `open`; `Nat.add_zero.symm` printing `P` (`Nat.add_zero`; the fixture's `forbidden.json` bans `Nat.add_comm`, so avoid it in mode tests); a numeric projection (`.1` on an `Iff` constant, e.g. `Nat.lt_iff_add_one_le.1`); `Nat.succ_ne_zero.symm` printing `KNOWN` through `Ne.symm`; an invented projection on a `Prop`-valued definition; an unknown `!` name with nearest names and printed without `!`; `--budget 5` printing `(not searched)`; a local name printing nothing; a missing module source; a broken import printing `signatures: <module>: …` with exit 1; the `signatures: done <n>` line. Add the file to a new shard `worker-lookup` in `tests/ci_shards.json` and to `scripts.yml`'s `matrix.shard` list.

**Interfaces — Produces:** `pipeline.run_signatures(ctx, request, names, budget=None, timeout_s=None) -> sandbox.RunResult`; the mode's output format exactly as R5.

### Task 2: Untruncated findings, name collection and the lookup in the check job

```yaml-task
id: 2
description: Keep untruncated build findings, add worker/lookup.py (names, error blocks, feedback) and pipeline.check_with_lookup
role: executor
model: sonnet
tdd: required
requirements: [R4, R6, R7]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-lookup
    exit_code: 0
    stderr_match: 'Ran [1-9][0-9]* tests'
  - cmd: make test-python PY_SHARD=worker-pipeline
    exit_code: 0
  - cmd: python3 -m unittest tests.test_worker_hygiene
    exit_code: 0
  - cmd: pyright
    exit_code: 0
max_retries: 3
files_touched: [worker/pipeline.py, worker/lookup.py, tests/test_worker_lookup.py]
depends_on: [1]
```

**Files:** `worker/pipeline.py`, `worker/lookup.py` (new), `tests/test_worker_lookup.py`.

- `Refused` gains `findings: str | None = None`. `_build` passes `"\n".join(findings)` untruncated beside today's truncated detail. `check` and `run_check` are unchanged: `/check` returns only the truncated detail (R4, N1).
- `worker/lookup.py`, pure functions, stdlib only:
  - `error_blocks(findings: str) -> str`: R4's block filter, pass-through when no block, head cut at 5000 with `PROMPT_TRUNCATION_MARKER` (`"\n[detail truncated]"`, defined here and imported by `lean_worker`).
  - `collect_names(proof: str, findings: str, forbidden: Iterable[str]) -> list[str]`: R6 exactly (comments, `«…»`, regex, trailing `.`, `.`-or-`_`, not `_`, at most 128 characters, undotted names in tactic position dropped, `!X` in place of `X` from case-insensitive `` Unknown identifier `X` `` / `` Unknown constant `X` ``, forbidden dropped, `!` names sorted first then the rest sorted, first 24). Port `collect()` from `docs/superpowers/specs/2026-12-10-d3-ablation/loop3.py.txt` and add the `_` and length rules.
  - `parse_lookup(stdout: str, n: int, forbidden) -> tuple[str, str]`: `("ok known=<k> unknown=<u>", text)` or `("failed:<reason>", "")` per R7's reasons; forbidden lines removed.
  - `feedback(errors: str, status: str, text: str) -> str`: R7's layout; no header when `text` is empty; text cut at 3000 with the marker; `[lookup failed: <reason>]` on failure.
- `pipeline.check_with_lookup(ctx, request, candidate, type_hash, forbidden) -> CheckOutcome` (dataclass: `result: dict[str, str]`, `feedback: str | None`, `lookup: str`, `names: list[str]`, `lookup_s: float`). It runs `_execute`'s stages; on a `refused:build` with names, it runs the mode in the same job directory before `rmtree`, under a fresh `compile_timeout_s` deadline (a new `_Run` on the same `_Job`). A refusal with no findings uses its detail as the errors (R4). `Cancelled` propagates. A failed lookup writes `log.warning` with the reason and the last 500 characters of output (R7).

Tests: every R4, R6 and R7 case R11 lists, the pure ones as plain unit tests and the job ones on worker-probes files (a candidate with a type error naming `Nat.add_zero` and an invented `!` name; a candidate citing the fixture-forbidden `Nat.add_comm` for the forbidden-name case).

**Interfaces — Consumes:** Task 1's mode. **Produces:** `lookup.collect_names`, `lookup.error_blocks`, `lookup.feedback`, `lookup.PROMPT_TRUNCATION_MARKER`, `pipeline.check_with_lookup`, `pipeline.CheckOutcome`.

### Task 3: The prompt, the header strip and the log fields

```yaml-task
id: 3
description: Prompt rule and sticky previous proof, /prove header strip, log entry fields and the per-attempt journal line
role: executor
model: sonnet
tdd: required
requirements: [R1, R2, R3, R8]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-lookup
    exit_code: 0
    stderr_match: 'Ran [1-9][0-9]* tests'
  - cmd: make test-python PY_SHARD=worker-service
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-faults
    exit_code: 0
  - cmd: pyright
    exit_code: 0
max_retries: 3
files_touched: [worker/lean_worker.py, tests/test_worker_lookup.py, tests/test_worker_service.py, tests/test_worker_faults.py]
depends_on: [2]
```

**Files:** `worker/lean_worker.py`, `tests/test_worker_lookup.py`, and `tests/test_worker_service.py` / `tests/test_worker_faults.py` only where an existing assertion on the prompt or the log entry's keys breaks.

- `build_prompt(request, previous, last_proof)`: R1's rule always; R2's previous-proof block with the most recent proof and its feedback; today's "Your previous attempt ended `<outcome>`" line keeps the immediately previous attempt's own outcome and detail. `PROMPT_TRUNCATION_MARKER` comes from `worker/lookup.py`.
- `ProveRun` keeps `_previous` (last attempt's outcome and detail) and a new `_last_proof` (proof, feedback), updated only by attempts that produced a proof.
- `strip_header(proof, theorem) -> str` (R3), applied in `ProveRun._judge` before `candidate_token_findings`; `/check` never calls it.
- `_judge` calls `pipeline.check_with_lookup` (Task 2) with the request's `forbidden.json` names.
- Log entry: R8's fields, `lookup` `"none"` and `lookup_s` `0` when no lookup ran, `feedback` the attempt's own. One `log.info` per attempt with R8's fields, `names` included.

Tests: R11's R1, R2 (including after a `no_proof`), R3 and R8 cases, with `FakeModel` from `tests/worker_support.py` and `ServiceCase.stub_pipeline` where a real build is not needed.

**Interfaces — Consumes:** Task 2's `check_with_lookup`, `CheckOutcome`, `PROMPT_TRUNCATION_MARKER`.

### Task 4: Lock wait, lookup probe and client

```yaml-task
id: 4
description: /check post-lock verdict and doubled wait, the lookup probe with /health fields, PROVE_TIMEOUT_S and selftest's WARN line
role: executor
model: sonnet
tdd: required
requirements: [R9, R10, R11]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: make test-python PY_SHARD=worker-lookup
    exit_code: 0
    stderr_match: 'Ran [1-9][0-9]* tests'
  - cmd: make test-python PY_SHARD=worker-service
    exit_code: 0
  - cmd: python3 -m unittest tests.test_worker_client tests.test_worker_hygiene
    exit_code: 0
  - cmd: pyright
    exit_code: 0
max_retries: 3
files_touched: [worker/lean_worker.py, worker/lookup.py, scripts/worker_client.py, tests/test_worker_lookup.py, tests/test_worker_service.py, tests/test_worker_client.py]
depends_on: [3]
```

**Files:** `worker/lean_worker.py`, `worker/lookup.py`, `scripts/worker_client.py`, `tests/test_worker_lookup.py`, and `tests/test_worker_service.py` (its exact `/health` key set at about line 280) and `tests/test_worker_client.py` where they pin today's values.

- `Worker.check`: wait `2 * compile_timeout_s + lock_slack_s`; call `_unavailable()` after `acquire` (R9).
- `Worker` gains `lookup_probe: Callable[[], tuple[bool, str]]`, `probe_timeout_s: float = 60.0`, and `_lookup: tuple[bool, str] | None`. `refresh_lookup()` runs the probe, maps exceptions to a failure, logs a warning with the detail and output tail on a true-to-false change. `serve()` calls it after the first `refresh_sandbox()` and before `make_server`; a second daemon thread repeats it every `refresh_interval_s`; `close()` stops both. `health()` adds `lookup_ok` and `lookup_detail` (R10).
- `lookup.probe_detail(stdout: str, rc: int, refused: str | None) -> str`: `""` or the first of R10's detail strings, process failures first.
- `build_worker` wires the probe: `pipeline.run_signatures` on `tests/fixtures/worker-fixture` (`WorkerFixture.Main`, target `headline`, names `Nat.add_zero` and `!Nat.add_zeroo`) with `timeout_s=probe_timeout_s`.
- `worker_client.py`: `PROVE_TIMEOUT_S = 8 * (900.0 + 2 * 300.0) + 600.0`; `selftest` prints `selftest: lookup: WARN, <lookup_detail>` after its `/check` cases when `lookup_ok` is not `true`, exit status unchanged.

Tests: R11's R9 and R10 cases, including the probe run before bind (assert `serve`'s order with stubs), a probe held to a short `probe_timeout_s` leaving `_unavailable()` at `None`, one detail per failure class with its warning, and the `PROVE_TIMEOUT_S` equality with `worker/settings.json` and `lean_worker.MAX_ATTEMPTS`.

**Interfaces — Consumes:** Task 1's `run_signatures`.

### Task 5: Docs

```yaml-task
id: 5
description: worker README, DEPLOY.md, ADR-0006 and CLAUDE.md for the lookup, probe, shard and lock wait (docs-only, no behaviour change, so TDD does not apply)
role: executor
model: sonnet
tdd: not-applicable
requirements: [R12]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: python3 scripts/check_project_readmes.py
    exit_code: 0
  - cmd: 'test "$(wc -c < CLAUDE.md)" -le 30000'
    exit_code: 0
  - cmd: 'grep -q "signatures" CLAUDE.md && grep -q "worker-lookup" CLAUDE.md && grep -q "lookup_ok" worker/DEPLOY.md && grep -q "150 s" worker/DEPLOY.md'
    exit_code: 0
max_retries: 3
files_touched: [worker/README.md, worker/DEPLOY.md, docs/adr/0006-lean-worker.md, CLAUDE.md]
depends_on: [4]
```

**Files:** `worker/README.md`, `worker/DEPLOY.md`, `docs/adr/0006-lean-worker.md`, `CLAUDE.md`.

Write R12 exactly: README sections for the prompt additions, header strip, lookup and its failure reasons, the probe and what `lookup_ok` certifies (the mode runs in the sandbox on a core-only module), `selftest`'s WARN line, the log fields, the lock wait, and the exact command to re-run a logged lookup by hand (`bwrap` argv as `sandbox.bwrap_argv` builds it, then `lean --run scripts/CheckProofs.lean --root <job>/root --src <job>/src signatures <Module> <target> [--budget <n>] <names>`). `DEPLOY.md`: acceptance checks `lookup_ok: true`; the worst-case bind delay is 150 s (90 s self-test plus 60 s probe timeout), equal to the role's 75 × 2 s `/health` wait, so the role's wait must grow. ADR-0006: the lookup, its forbidden filter is not part of the ban, the probe gates neither jobs nor deploys. `CLAUDE.md`: add `signatures` to the CheckProofs mode list and `worker-lookup` to the CI shard list.

---

## Orchestrator steps after Task 5

- [ ] `make test` in the worktree, stdin from `/dev/null`; record `Ran N tests ... OK` and the `make build` line.
- [ ] Phase 3 (`finishing-a-development-branch`), draft PR, `gh pr checks --watch` until green; V5 from the run's shard timings.
- [ ] After merge: V6 (replay the archived v7 attempts through the merged collection and mode in bwrap on `claude`; a scratch script, not committed), then ask the ansible session to redeploy at the merge SHA with the role's `/health` wait raised, then V1, V2 (in the background), V3 and V4. Record each in the PR.

## Non-goal check

Reviewer run 2026-12-11 on this plan against N1–N5: 5 CLEAR, 0 CONFLICT, 0 UNCLEAR. No plan revision or amendment needed.

- N1 CLEAR: "`check` and `run_check` are unchanged and `/check` still returns only the truncated detail"; Task 4 changes only the lock wait and when the verdict is read, which R9 allows.
- N2 CLEAR: `probe_timeout_s=60.0` is a code default and `PROVE_TIMEOUT_S` is the client's; neither touches `worker/settings.json`.
- N3 CLEAR: each attempt stays one prompt and one reply.
- N4 CLEAR: nothing in `worker/` names Euclid.
- N5 CLEAR: the `worker-lookup` shard calls `pipeline.run_signatures` in-process, as the existing worker shards do; V1–V6 run after merge, outside CI.
