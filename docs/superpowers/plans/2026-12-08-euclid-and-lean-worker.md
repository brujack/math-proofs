# D: Euclid and the Deployed Lean Worker — Implementation Plan (PR1)

> **Status: DONE**

spec: docs/superpowers/specs/2026-12-08-euclid-and-lean-worker-design.md
scope: PR1

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Ship the `euclid` project and the mechanical citation ban, plus the Lean worker service and its client. The worker's `pass` certifies that the target theorem is clean under the merge gate's checks, run in bwrap on a request-supplied project.

**Architecture:**

- **Citation ban.** `scripts/CheckProofs.lean` gains `forbidden` and `forbidden-names` modes, used by `check-proofs`.
- **Worker modes.** It also gains `candidate-pre` and `candidate` modes, used by the worker.
- **Worker modules.** `worker/sandbox.py` builds and runs the bwrap sandbox and unpacks the allow-listed artifacts. `worker/pipeline.py` validates a request, pre-flights it and checks one candidate. `worker/lean_worker.py` is the HTTP service and the model loop.
- **Client.** `scripts/worker_client.py` is the client.

PR2 (the live V items) and the terraform_ansible role are out of this plan.

**Tech Stack:** Lean 4.36.0, Mathlib `fc4f59e5`, bubblewrap 0.11.1, Python 3 stdlib (unittest, http.server, tarfile, subprocess), ruff 0.17.4, pyright 1.1.411, bats.

## Global Constraints

- **Location.** All work happens in `.worktrees/d-euclid-worker` on branch `feat/d-euclid-worker`. Create `.venv` there from `requirements-dev.txt`, and put `.venv/bin` first on `PATH`.
- **Spec is source of truth.** Each task builds the spec's R items verbatim; read them with `python3 ~/.claude/scripts/spec_contract.py docs/superpowers/specs/2026-12-08-euclid-and-lean-worker-design.md`. Do not paraphrase exact strings, flags, byte sizes or exit codes.
- **Git variables.** Every `lake`, `lean` and `git` call from Python or shell strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE`.
- **Lean tests.**
  - No Lean test writes under the main checkout's `.lake`.
  - Lean tests run on temporary copies of fixtures.
  - Every thread pool is sized by `lean_pool.workers` (the `tests/test_lean_pool.py` guard enforces it).
- **Permitted axioms,** exactly and in this order: `["propext", "Quot.sound", "Classical.choice"]`.
- **Python dependencies.** The worker and client use the standard library plus math-proofs' own `scripts/` and `worker/` modules (R23 as amended below). `requirements-dev.txt` is unchanged.
- **Sandboxing.**
  - bwrap is only ever `/usr/bin/bwrap`.
  - No sandbox gets a writable bind.
  - No test sandboxes with `--ro-bind / /`.
- **Shell.** Shell follows `~/.claude/standards/shell.md`.
- **Gate timing.** `make test` ran 136 s on `claude` at `32145d4`. The worker suites add Lean processes, sized by `lean_pool.workers`. Every task gate must stay under the 600 s Bash cap. If `make test` passes 450 s, the task reports it rather than trimming tests.

## Verification (session level)

- `make test` in the worktree: rc 0, `Ran N tests ... OK`, no skips. This covers the `euclid` build, `make fidelity LIB=Euclid` and `make check-proofs LIB=Euclid` (V1, with wall time and the peak MemAvailable drop recorded in the PR body).
- `python3 -m unittest tests.test_worker -v`: every R21 case runs, including the containment probes and both runs of each (through the pipeline and direct).
- `python3 scripts/worker_client.py selftest` against a worker started locally on `claude` (`LEAN_WORKER_BIND=127.0.0.1:18082`, a temp `STATE_DIRECTORY`): exit 0.
- Edge cases:
  - a sibling `sorry` alongside a proved target gives `closed`;
  - project `mathlib` is refused;
  - an `@[init]` sibling never gives `pass`;
  - a tar member outside the allow-list is refused.

---

### Task 1: Move the token filter to `scripts/forbidden_tokens.py`

```yaml-task
id: 1
description: Extract FORBIDDEN_RE and its word lists into scripts/forbidden_tokens.py; the checker imports it with no behaviour change (R30)
role: executor
model: sonnet
tdd: required
requirements: [R30]
acceptance:
  - cmd: python3 -m unittest discover -s tests -p 'test_forbidden_tokens.py' -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/forbidden_tokens.py
  - scripts/check_project_readmes.py
  - tests/test_forbidden_tokens.py
  - tests/test_pre_push_plan.py
  - scripts/pre_push_plan.py
  - scripts/templates/project.yml
  - tests/test_render_project_files.py
  - CLAUDE.md
  - AGENTS.md
depends_on: []
```

Move `FORBIDDEN_WORDS`, `FORBIDDEN_QUERY_TACTICS`, `LEFT_EDGE` and `FORBIDDEN_RE` with their comment. `check_project_readmes.py` imports them under the same names, and every existing test passes unmodified.

Write the test RED first. `tests/test_forbidden_tokens.py` freezes 0972eaa's pattern, word list and query-tactic list as literals, and adds a golden corpus of `(text, expected_hit)` pairs (every word and tactic in its edge forms, plus clean text). It reads no git ref, so it passes in CI's shallow checkout and stays valid after merge. *Corrected in Phase 2: the first version read `origin/master`, which CI lacks and which goes stale on merge (Task 1 review, both stages).*

Every trigger on `scripts/check_project_readmes.py` also names `scripts/forbidden_tokens.py`: `pre_push_plan.py`, the `project.yml` template and its render test, and the CLAUDE.md pre-push prose. The pre-push hook-integration fixture copies the new module.

**Interfaces:** Produces `scripts/forbidden_tokens.py` exporting `FORBIDDEN_RE`. Task 7 consumes it.

### Task 2: `forbidden` and `forbidden-names` modes, wired into `check-proofs`

```yaml-task
id: 2
description: CheckProofs.lean gains forbidden (private-level transitive closure) and forbidden-names modes; check-proofs.sh runs them; integrity-probe fixtures prove both fail (R5, R6, R27)
role: executor
model: sonnet
tdd: required
requirements: [R5, R6, R27]
acceptance:
  - cmd: python3 -m unittest discover -s tests -p 'test_check_proofs.py' -q && python3 -m unittest discover -s tests -p 'test_check_proofs_lean.py' -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/CheckProofs.lean
  - scripts/check-proofs.sh
  - tests/test_check_proofs.py
  - tests/test_check_proofs_lean.py
  - tests/fixtures/integrity-probes
depends_on: []
```

Build R5 and R6 verbatim:

- `forbidden` imports with `level := .private`, with initializers **not** enabled. It reads values with `allowOpaque := true` and skips names that are absent from the environment.
- `forbidden-names <name> <module>...` checks that each name is declared in its module.
- `check-proofs.sh` reads `<project>/forbidden.json` (a JSON object `forbidden` mapping names to modules). It runs `forbidden-names` once per library, then `forbidden` on each built module after `axioms`.

Write the tests RED first:

- **A positive control.** A core-only fixture with a `module` helper file proved via `Nat.add_comm`, a `forbidden.json` mapping `Nat.add_comm` to `Init.Data.Nat.Basic`, and a target citing only the helper. `forbidden` prints `reaches Nat.add_comm` and exits 1. **Mutant:** set `allowOpaque := false`; this case must go green-to-red. Report it.
- **Alias.** A local `alias` cited through the alias name is refused.
- **Absent name.** A name absent from the environment is skipped (exit 0).
- **Unknown constant.** `forbidden-names` with `Nat.no_such_constant` prints `unknown constant` and exits 1.
- **R27.** Two integrity-probe cases fail `make check-proofs`. The output contains `reaches` for one and `unknown constant` for the other.

Every pool in these tests is sized by `lean_pool.workers`.

**Interfaces:** Produces the modes `forbidden <module> <name>...` and `forbidden-names <name> <module>...` (exit 0 or 1, one finding per line). Task 5 consumes the closure walk.

### Task 3: `forbidden.json` in stage 1, fidelity and pre-push

```yaml-task
id: 3
description: Stage 1 requires and validates <project>/forbidden.json in every project (fixtures included); fidelity.sh reviews it; pre_push_plan treats it like comparator.json (R4 stage-1 rule, R7)
role: executor
model: sonnet
tdd: required
requirements: [R4, R7]
acceptance:
  - cmd: python3 -m unittest discover -s tests -p 'test_check_project_readmes.py' -q && python3 -m unittest discover -s tests -p 'test_fidelity.py' -q && python3 -m unittest discover -s tests -p 'test_pre_push_plan.py' -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/check_project_readmes.py
  - scripts/fidelity.sh
  - scripts/pre_push_plan.py
  - tests/test_check_project_readmes.py
  - tests/test_fidelity.py
  - tests/test_pre_push_plan.py
  - tests/fixtures/fidelity-probes/probe/forbidden.json
  - tests/fixtures/integrity-probes/probe/forbidden.json
  - scripts/check-proofs.sh
  - tests/test_check_proofs.py
depends_on: [1, 2]
```

Build R4's stage-1 rule verbatim. The finding must name the file when `forbidden.json` is missing, is not an object, has a key other than `forbidden`, or maps to anything but strings.

Give every probe fixture project a `forbidden.json` (`{"forbidden": {}}` unless a test needs entries). R7: add `<project>/forbidden.json` to `fidelity.sh`'s reviewed-file guard and to `pre_push_plan.py`'s comparator handling.

Write the tests RED first, one per shape error and one valid file. Add a fidelity case where `forbidden.json` differs from `HEAD` and the run refuses. Add a planner case where a `forbidden.json` change yields `stage1`, `fidelity <project>` and `check-proofs`.

**Interfaces:** Consumes Task 2's file format.

### Task 4: The `euclid` project

```yaml-task
id: 4
description: Add euclid (libraries, challenge, comparator.json, forbidden.json, proof and sanity theorems, README, rendered workflow, root README entry) passing every gate against Mathlib (R1-R4, R8-R10)
role: executor
model: sonnet
tdd: required
requirements: [R1, R2, R3, R4, R8, R9, R10]
acceptance:
  - cmd: make fidelity LIB=Euclid
    exit_code: 0
  - cmd: make check-proofs LIB=Euclid
    exit_code: 0
  - cmd: python3 scripts/render_project_files.py
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - lakefile.toml
  - euclid
  - .github/workflows/euclid.yml
  - README.md
depends_on: [2, 3]
```

Copy the exact strings of R1–R3, R4's file and R8 from the spec. The proof is the n!+1 argument: `p := Nat.minFac (n ! + 1)`, `Nat.minFac_prime`, `Nat.dvd_factorial`, and `Nat.Prime.not_dvd_one`. `infinite_primes` and `mathlib_form` are derived from `exists_prime_gt`. Import named Mathlib modules only (no bare `import Mathlib`), and pass `--wfail`.

**RED means the gates fail before the proof exists.** Commit the challenge, `comparator.json` and `forbidden.json` first; fidelity's reviewed-file guard needs them at `HEAD`. Then show `make fidelity LIB=Euclid` failing with the proof still `sorry`, then green.

**Citation-ban control.** Temporarily cite `Nat.exists_infinite_primes` in `mathlib_form`, show that `make check-proofs LIB=Euclid` prints `reaches`, then revert.

Record the wall time and the peak MemAvailable drop of `make check-proofs LIB=Euclid` in the task report (V1).

**Interfaces:** Produces `euclid/Euclid/Basic.lean`, whose real `Euclid.exists_prime_gt` proof Task 9's `selftest` sends.

### Task 5: `candidate-pre` and `candidate` modes

```yaml-task
id: 5
description: CheckProofs.lean gains candidate-pre (parse+expand, no elaboration; metaprogramming incl. attribute forms; single-term target; command-sequence equality) and candidate (target type hash, axioms, forbidden closure; initializers off) with R28 output (R28)
role: executor
model: sonnet
tdd: required
requirements: [R28]
acceptance:
  - cmd: python3 -m unittest discover -s tests -p 'test_check_proofs_lean.py' -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/CheckProofs.lean
  - tests/test_check_proofs_lean.py
depends_on: [2]
```

**`candidate-pre <module> [--target <theorem> --original <path>]`** reuses `challenge-pre`'s parse and expand path. It refuses everything listed in Design §3 step 2:

- the metaprogramming kinds and commands;
- the attribute forms `@[init]`, `@[builtin_init]`, `@[tactic]`, `@[term_elab]`, `@[command_elab]` and `@[macro]`, and their `builtin_` variants;
- with `--target`, a target proof that is not a single term;
- a command sequence that differs from `--original`'s.

**`candidate <module> <theorem> <name> <module>...`** imports with initializers disabled. It prints `candidate: type-hash <n>`, where `<n>` is the hash of the `repr` of the target type (it sees binder info; `Expr.hash` does not), then checks the target's axioms against the permitted three and walks the target's forbidden closure, reusing Task 2's walk.

Output is one line per refusal, `<mode>: <constant or module>: <reason>`, exit 1. On success it prints `candidate-pre <module> ok` or `candidate <theorem> ok`, exit 0.

Write each refusal as a RED test, with a clean positive control.

**Interfaces:** Produces both modes and the success lines `candidate-pre <module> ok` and `candidate <theorem> ok`. Task 7 consumes the success lines and `type-hash`.

### Task 6: Sandbox layer `worker/sandbox.py`

```yaml-task
id: 6
description: bwrap argv builder (R16 flags, env), runner with RLIMIT_FSIZE, timeout and SIGKILL of bwrap (R17, R15 kill), allow-listed tar unpack with caps, sandbox self-test (R29), and sandbox-probe entry (R16, R17, R29)
role: executor
model: sonnet
tdd: required
requirements: [R16, R17, R29]
acceptance:
  - cmd: python3 -m unittest discover -s tests -p 'test_worker_sandbox.py' -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - worker/sandbox.py
  - worker/__init__.py
  - tests/test_worker_sandbox.py
depends_on: []
```

The API:

- `bwrap_argv(toolchain, checkout, inputs, env)` returns R16's exact flag list in R16's order, with the `/dev/shm` and `--remount-ro` additions. Pin the order in a test.
- `run(argv, timeout_s)` returns `(rc, stdout, stderr)`. It sets `RLIMIT_FSIZE` to 268435456 in `preexec_fn`, and on timeout or cancel sends SIGKILL to the bwrap pid.
- `unpack(stream, module_path, dest, budget)` accepts only R16's seven artifact names, as regular files that do not already exist. It raises `UnpackRefused(reason)` on anything else, or when the stream exceeds 536870912 bytes, or the candidate exceeds 1073741824 bytes or 512 files.
- `self_test(state_dir)` follows R29. The oracle is that the canary is absent on the host, with an unsandboxed control write to a sibling path.

Write the tests RED first:

- `unpack` refusals: a symlink, a hardlink, `../x`, `Mathlib/X.olean`, an overwrite, an over-cap stream;
- a sandboxed write to `/` and the canary fails while `/tmp` succeeds; `/dev/shm` is writable within its 1 MiB tmpfs (R16 mounts a sized tmpfs there) and only a write past the cap fails;
- a `setsid sleep` survivor is gone after SIGKILL;
- the self-test is false when bwrap is replaced by `false` (inject via a parameter).

**Interfaces:** Produces `bwrap_argv`, `run`, `unpack`, `UnpackRefused` and `self_test`. Tasks 7 and 8 consume them.

### Task 7: Request validation and the check pipeline `worker/pipeline.py`

```yaml-task
id: 7
description: validate (R13 request rules incl. reserved names and LEAN_PATH roots, fullmatch paths, FORBIDDEN_RE, sorry body, 64 files), preflight, splice, per-module prepass/build/unpack, check (replay, syntax on every module; candidate on target with type-hash equality and success-line acceptance), job-dir deletion (R13, R18, R21)
role: executor
model: sonnet
tdd: required
requirements: [R13, R18, R21]
acceptance:
  - cmd: python3 -m unittest discover -s tests -p 'test_worker.py' -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - worker/pipeline.py
  - tests/test_worker.py
  - tests/fixtures/worker-probes
depends_on: [1, 5, 6]
```

`check(request, settings) -> {"status": "pass"} | {"status": "refused", "step", "detail"}` follows Design §3 steps 0–4 exactly. A check counts only on its success line on stdout (`replayed <module>`, `candidate-pre <module> ok`, `candidate <theorem> ok`); exit 0 alone is not enough. `preflight` records the type hash, and `candidate` must match it.

Build the R21 fixture: a core-only project `tests/fixtures/worker-probes/`, with `forbidden.json` mapping `Nat.add_comm` to `Init.Data.Nat.Basic` and a `module` helper file.

Write every non-model R21 case as a RED test with its pinned step. That includes:

- the sibling-`sorry` cases (same file and imported module), each giving `pass`;
- `mathlib` and `batteries` refused at `request`;
- the `@[init]` exit-0 probe, which never gives `pass`;
- the type-mismatch case;
- each containment probe through the pipeline (`prepass`) and through `sandbox.run` directly (contained, with the control write present).

**Interfaces:** Consumes Tasks 1, 5 and 6. Produces `validate(request) -> list[str]`, `preflight(request) -> PreflightResult` and `check(request, candidate) -> dict`. Task 8 consumes them.

### Task 8: HTTP service and model loop `worker/lean_worker.py`

```yaml-task
id: 8
description: http.server service with GET /health (R12), POST /check (queued on the checker lock), POST /prove (preflight, model loop, parallel_attempts, disconnect kill + model-request close), 503/413/400 rules, env (R19), settings.json (R11), sandbox-probe CLI (R11, R12, R14, R15, R19)
role: executor
model: sonnet
tdd: required
requirements: [R11, R12, R14, R15, R19]
acceptance:
  - cmd: python3 -m unittest discover -s tests -p 'test_worker.py' -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - worker/lean_worker.py
  - worker/settings.json
  - tests/test_worker.py
depends_on: [7]
```

Build R11's `settings.json` keys and values, and R12, R14, R15 and R19 verbatim.

- `/prove` runs the pre-flight before any model call. It extracts a proof term from the model output: the first ` ```lean ` block's body, or otherwise `no_proof`.
- When the client disconnects, the worker kills the candidate's bwrap within 5 s and closes in-flight model requests (poll the socket between steps).
- `model_reachable` is a GET to `<LEAN_WORKER_MODEL_URL>/health` with a 5 s timeout.
- `sandbox-probe <file>` runs one file through `sandbox.run` and prints whether the control write appeared and whether the outside effect occurred.

Tests, RED first, use a stdlib fake model server on a free port:

- `closed`, `open` and `no_proof`;
- `model_error`;
- `attempts` 0 and 9 give 400;
- a body over 1 MiB gives 413;
- a second `/prove` gets 503 naming the running project and theorem;
- a `/check` during a prove waits for the lock and then completes;
- a client disconnect stops the job (no further model calls);
- the `/health` keys are exactly R12's.

**Interfaces:** Consumes Task 7. Produces the HTTP API. Task 9 consumes it.

### Task 9: Client `scripts/worker_client.py` and `tests/fixtures/worker-fixture/`

```yaml-task
id: 9
description: Client with health/check/prove/selftest, in-memory sorry, prove --apply, R20 exit codes and messages; selftest per R31 against tests/fixtures/worker-fixture/ and euclid (R20, R31)
role: executor
model: sonnet
tdd: required
requirements: [R20, R31]
acceptance:
  - cmd: python3 -m unittest discover -s tests -p 'test_worker_client.py' -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/worker_client.py
  - tests/test_worker_client.py
  - tests/fixtures/worker-fixture
depends_on: [4, 8]
```

Build R20's exit codes and messages verbatim, and R31.

- **`tests/fixtures/worker-fixture/` (R11 amended: stage 1 exempts only `tests/fixtures/`).** A core-only project with `forbidden.json` mapping `Nat.add_comm` to `Init.Data.Nat.Basic`, with a known-good proof and a citing candidate.
- **The client reads the working tree** of `<project>`, omits `challenge/`, and sets the target's body to `sorry` in memory.
- **`selftest`** calls only `/health` and `/check`, and never requires `model_reachable`.

Tests, RED first, against a stub HTTP server:

- every exit code: 0, 1, 3, 5 (mismatch, and a missing `mathlib_rev`), 6, 7, 8, 9, and argparse's 2;
- the tree is unchanged after `check` and `prove` (hash before and after);
- `--apply` splices a closed proof;
- `selftest` exits 0 only when all three expectations hold. Mutant: flip one stub response; the test must go red.

**Interfaces:** Consumes Task 4's `euclid/Euclid/Basic.lean` and Task 8's API.

### Task 10: Sandbox refactor and self-test follow-ups

```yaml-task
id: 10
description: Clear PLR0913 in worker/sandbox.py with parameter objects, make sandbox.probe bind the probe's directory and route the R21 probe test through it, and meet amended R29 (fixture-based self-test, 90 s budget, crash is a failure, stale /health reports false)
role: executor
model: sonnet
tdd: required
requirements: [R16, R21, R29]
acceptance:
  - cmd: python3 -m unittest discover -s tests -p 'test_worker*.py' -q
    exit_code: 0
  - cmd: ruff check --select PLR0913,C901,PLR0912,PLR0915 worker tests/test_worker.py tests/test_worker_sandbox.py
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - worker/sandbox.py
  - worker/pipeline.py
  - worker/lean_worker.py
  - tests/test_worker_sandbox.py
  - tests/test_worker.py
depends_on: [9]
```

Spliced in during execution (2026-12-09): Tasks 6 to 8 left eight `sandbox.py` functions over five arguments, which `maintainability-review` holds, and the Task 8 reviews left R29 gaps.

- **PLR0913:** introduce parameter objects (e.g. a run spec bundling argv, binds, timeout and limits) so every call site passes fewer, cohesive things. No `**kwargs`/`*args` and no `noqa`.
- **Probe:** `sandbox.probe` binds the probe file's directory, as the pipeline binds inputs; `tests/test_worker.py`'s `run_probe` calls `sandbox.probe` and its copied `_PROBE_SCRIPT` is deleted. Keep the mutation check that a writable bind flips the marker assertion.
- **R29 (amended):** the self-test compiles and replays `tests/fixtures/worker-fixture/`'s known-good module instead of the inline fixture; one run has a 90 s total budget; a timeout or exception caches a failed result; `/health` reports `sandbox_ok: false` once the result is over 180 s old. Tests: a test that the refresh loop survives an exception; a stale `/health`; a run over budget.

---

### Task 11: ADR-0006, CLAUDE.md, worker docs and hygiene tests

```yaml-task
id: 11
description: ADR-0006 + index (R24), CLAUDE.md (R25), worker/DEPLOY.md and worker/README.md (R11, R26), and tests pinning R19 (no 'workstation'), R22 (no workflow reference) and R23 (imports)
role: executor
model: sonnet
tdd: required
requirements: [R19, R22, R23, R24, R25, R26]
acceptance:
  - cmd: python3 -m unittest discover -s tests -p 'test_worker_hygiene.py' -q
    exit_code: 0
  - cmd: python3 scripts/claude_md_budget.py HEAD
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - docs/adr/0006-lean-worker.md
  - docs/adr/README.md
  - CLAUDE.md
  - worker/DEPLOY.md
  - worker/README.md
  - tests/test_worker_hygiene.py
depends_on: [10]
```

**Hygiene tests, written RED first** (the test file exists before the docs):

- **R19:** `git ls-files worker scripts tests` contains no `workstation`.
- **R22:** no file under `.github/workflows/` names `MATH_PROOFS_WORKER_URL`, `lean_worker` or `8082`.
- **R23:** an AST import scan of `worker/*.py` and `scripts/worker_client.py` finds only stdlib (`sys.stdlib_module_names`), `scripts` and `worker` modules.
- **R26:** `DEPLOY.md` names every item R26 lists. Grep each literal: `StateDirectory=`, `NoNewPrivileges=yes`, `PrivateTmp=yes`, `ProtectSystem=strict`, `RestrictNamespaces=`, `clone3`, `/usr/bin/bwrap`, `selftest`, `scripts/forbidden_tokens.py`, `LEAN_WORKER_BIND`.
- **R24:** ADR-0006 contains `forbidden.json` and `request-derived code`.

**Byte budget:** CLAUDE.md is 15,784 bytes against a 30,000-byte ceiling, so R25's additions fit. Keep them under 3,000 bytes.

---

### Task 12: Lean locates the target body

```yaml-task
id: 12
description: Replace the worker's Python body lexer with a CheckProofs.lean `locate` mode run in the sandbox; the worker splices candidates into Lean's byte range and refuses non-sorry targets at preflight (amended R13)
role: executor
model: sonnet
tdd: required
requirements: [R13]
acceptance:
  - cmd: python3 -m unittest discover -s tests -p 'test_worker*.py' -q
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_check_proofs_lean.py' -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/CheckProofs.lean
  - worker/pipeline.py
  - tests/test_worker.py
  - tests/test_check_proofs_lean.py
  - docs/adr/0006-lean-worker.md
  - worker/README.md
depends_on: [11]
```

Spliced in during Phase 3 (2026-12-09): the bug-scan and security re-runs found three successive gaps in the Python lexer that located the target body (trailing comments, raw strings, `s'\ t` char literals), each letting `/check` pass a candidate Lean never compiled. The operator chose to let Lean's parser locate the body.

- **`locate <module> <theorem>`** in `scripts/CheckProofs.lean`: parse the module's commands with Lean's parser (the same parse-without-elaboration path `candidate-pre` uses, which enables initializers for header processing, so the request-built `.olean` initializer scan runs first), find the declaration whose name is the target, and print `locate <theorem> <start> <end> <sorry|other>`: the UTF-8 byte range of the declaration's body (the term after `:=`) and whether it is `sorry` or `by sorry`. Exit 1 with a refusal line when the target is absent or declared more than once.
- **`worker/pipeline.py`**: delete `_code_view`, `_opaque_span`, `_string_end`, `_raw_string_end`, `_CHAR_LITERAL` and the body search; the pre-flight runs `locate` sandboxed first, refuses at `preflight` on a non-sorry or missing target, and `splice` replaces exactly the returned byte range (bytes, not characters). The splice frame check in `candidate-pre` stays.
- **Tests**: every bypass found so far (trailing comment, comment holding `:=`, raw string `r"\"`, `s'\ t` char literal, block comment) as Lean-backed regressions through `run_check`, each refused or correctly located, never `pass` for an uncompiled candidate; `locate` unit cases in `tests/test_check_proofs_lean.py` (unicode before the body, `where` clause, docstring, attributes, `by sorry`); a genuine candidate still passes.
- **Docs**: ADR-0006 and `worker/README.md` describe Lean-side location.

---

## Amendments made at plan time

- **R23** is amended in the spec: the worker is split into `worker/sandbox.py`, `worker/pipeline.py` and `worker/lean_worker.py` for maintainability, and `worker/` is in the bump trigger.

## Non-goal check

One reviewer checked the plan against the spec's N items (`nongoal.json`, 2026-12-08). Verdicts: N2, N3, N4 and N5 are CLEAR; N1 is UNCLEAR. There were no CONFLICTs.

**N1 (UNCLEAR).**

The reviewer quoted Task 8 ("Tests, RED first, use a stdlib fake model server on a free port") and the `make test` gates of Tasks 7 and 8.

Reason: `tests/test_worker.py` starts the worker service in-process under `make test`, which CI runs.

Resolution: a spec amendment states that N1 means a *deployed* worker. CI never calls a deployed worker (R22 pins it), and the worker's code is unit-tested in `make test` like any other code. The plan is unchanged.

- Before: N1 "CI never calls the worker, and no merge depends on it."
- After: N1 "CI never calls a deployed worker (no workflow names `MATH_PROOFS_WORKER_URL`, `lean_worker` or `8082`, as R22 pins), and no merge depends on one; the worker's code is unit-tested in `make test` like any other code."

