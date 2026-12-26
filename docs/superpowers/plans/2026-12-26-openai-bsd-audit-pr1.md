# OpenAI BSD Audit, PR1: Limits, Swap, Options and File Size Implementation Plan

spec: docs/superpowers/specs/2026-12-26-openai-bsd-audit-design.md
scope: PR1

> **Status: DONE** (#53): Fibonacci passes on both machines and Beal on workstation, 19 of 19 checks each, export hashes equal to the recorded runs.

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** `audit_external.py` runs every step without swap and under a limit taken from the machine, reports running out of resources and checker crashes as `error`, and accepts the options, time limits and manifest size the BSD proof needs.

**Architecture:** All changes are in `scripts/audit_external.py`, its tests and `audits/host.json`. The scope command line, the timeout path and the "no judgment" rule change first; the checks and the config loader then use them. PR2 to PR5 have their own plans, written after this PR merges.

**Tech Stack:** Python 3 standard library, systemd user scopes, unittest, ruff 0.17.4, pyright 1.1.411.

## Global Constraints

- `scripts/audit_external.py` uses the standard library only.
- Every step that reaches no judgment is `error`, never `pass` or `fail`.
- No change to `audits/*/audit.json`, `audits/tools.json`, any recorded run under `docs/audits/`, any challenge or any Lean file.
- No new test file: tests go into `tests/test_audit_external.py` and `tests/test_audit_host.py`, already assigned to the `tooling-scripts` shard.
- Commands run from the worktree root with `.venv/bin` of the main checkout first on `PATH`, and with `< /dev/null`.
- Work test first: write the failing test, run it, see it fail for the stated reason, then change the code.

## Verification

- `make test` once after the last task (orchestrator, in the background): `Ran N tests ... OK`.
- On `claude` and on workstation, `make audit FAMILY=fib` from the finished branch: verdict `pass`, export hashes equal to the recorded ones. Workstation first needs `ManagedOOMMemoryPressure=auto` on `user@1000.service`, which dotfiles' `config/systemd/user-no-pressure-kill.conf` sets once the operator installs it there; until then the run must refuse there, naming that setting. That refusal is itself evidence for R5.
- Edge cases, each a test: a real out-of-memory kill, a real timeout, a real kernel crash, a machine with under 9 GiB available, nested library keys, an unknown module key.

Measured while planning (2026-12-26, `claude`): `python3 -m unittest tests.test_audit_external` 1,057 tests in 53 s; `tests.test_audit_host` 1 s; pyright on both files 4 s.

Every task's gates run on the base tree as follows: the named test class does not exist there, so `unittest` exits 1 with `AttributeError`; the gate counts as failing for the right reason only after the task's tests are written and fail against the old code. Record that second failure in the task report.

---

### Task 1: Scope limits from the machine, no swap

```yaml-task
id: 1
description: Give every scoped step OOMPolicy=continue, MemorySwapMax=0 and a MemoryMax of MemAvailable minus 8 GiB.
role: executor
model: sonnet
tdd: required
requirements: [R1]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external.StepMemoryTests tests.test_audit_external.RunMeasuredTests tests.test_audit_external.RealScopeTests
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_host
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_external
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py tests/test_audit_host.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
  - tests/test_audit_host.py
  - audits/host.json
depends_on: []
```

**Files:** `scripts/audit_external.py` (`run_measured`, line 1052; `mem_available_bytes`, line 3814), `audits/host.json` (`memory`, line 195), `tests/test_audit_host.py` (`test_memory_matches_the_tool`).

**Interfaces:**
- Produces: `STEP_RESERVE = 8 << 30`, `STEP_MINIMUM = 1 << 30`, `step_memory_max(available: int) -> int` (raises `MeasurementError`), and `run_measured(..., memory_max: int | None = None)`.

- [ ] Add `StepMemoryTests`: `step_memory_max(100 << 30) == 92 << 30`; `step_memory_max(9 << 30) == 1 << 30`; one byte less raises `MeasurementError` whose text contains `ran out of resources` and the available figure; `run_measured` with that little memory never calls `run` (patch `audit_external._mem_available` and `audit_external.run`).
- [ ] Extend `RunMeasuredTests.test_scope_command_line`: the `-p` values are exactly `MemoryAccounting=yes`, `OOMPolicy=continue`, `MemorySwapMax=0`, `MemoryMax=<bytes>` in that order, with `_mem_available` patched; and `memory_max=5` gives `MemoryMax=5` without reading `/proc/meminfo`.
- [ ] Move `mem_available_bytes` and `_mem_available` above `run_measured` unchanged. `ToolError` from them must become `MeasurementError` inside `run_measured`, because callers of a step expect `ProbeError`.
- [ ] Implement:

```python
STEP_RESERVE = 8 << 30  # left to the rest of the machine
STEP_MINIMUM = 1 << 30


def step_memory_max(available: int) -> int:
    """A step's MemoryMax (R1): what is available now, less the reserve."""
    limit = available - STEP_RESERVE
    if limit < STEP_MINIMUM:
        raise MeasurementError(
            f"ran out of resources: {available >> 20} MiB available, "
            f"a step needs {(STEP_RESERVE + STEP_MINIMUM) >> 20} MiB"
        )
    return limit
```

- [ ] In `audits/host.json` `memory`: replace `"step_cap_gib": 128` with `"step_reserve_gib": 8` and `"swap": "off for every audit step"`, and rewrite `why`: each step may use what is available when it starts less the reserve, without swap; a step that reaches the limit is stopped and reported as out of resources.
- [ ] `test_memory_matches_the_tool` compares `step_reserve_gib` with `STEP_RESERVE / 2**30`, requires the source to hold `MemorySwapMax=0` and no `MemoryMax=<number>G`, and keeps the worker comparison.
- [ ] Commit.

---

### Task 2: Out of memory and out of time are reported as such

```yaml-task
id: 2
description: Record the peak on a timeout or an out-of-memory kill, and give both the reason "ran out of resources".
role: executor
model: sonnet
tdd: required
requirements: [R2, R3, R4]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external.RealScopeTests tests.test_audit_external.OutOfResourcesTests
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_external
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_audit_source_checks.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
  - tests/test_audit_source_checks.py
depends_on: [1]
```

**Files:** `scripts/audit_external.py` (`_wait` 974, `run` 992, `run_measured` 1052, `_not_run_reason` 2770).

**Interfaces:**
- Consumes: `run_measured(argv, *, label: str | None, timeout, pass_fds=(), memory_max=None)`; `label=None` runs without a scope (Task 1 dropped the separate `scope` argument).
- Produces: `run(..., before_kill: Callable[[int], None] | None = None)`; `_not_run_reason` returns `ran out of resources: timed out` or `ran out of resources: out of memory` for those two cases, and keeps `killed (signal N)` for any other signal.

- [ ] Tests in `RealScopeTests` (real `systemd-run`, already skipped where user scopes do not work), each under 10 s:
  - `memory_max=64 << 20`, a child `python3 -c "b = bytearray(200 << 20)"` started by a `/bin/sh` that then exits 0: `oom_killed` is true, `peak_rss_kb` is between 1 and 65,536, `_not_run_reason` begins `ran out of resources`. This fails on the old code, where the scope's end takes the wrapper with it. Keep the parent exit 0: it proves that a killed child is seen when the step itself succeeds.
  - the same child without a parent shell, so the step's own exit is the kill.
  - `sleep 30` with `timeout=1`: `timed_out` and `peak_rss_kb` greater than 0.
- [ ] `OutOfResourcesTests`, no systemd: `_not_run_reason` for a timeout, an out-of-memory kill with `rc=0`, signal 11 without one, and a clean exit (`None`).
- [ ] On a timeout the wrapper is killed before it can report, so read the figure first. `systemd-run --scope` replaces itself with the command, so the child's own `/proc/<pid>/cgroup` names the scope:

```python
def _scope_stats(pid: int) -> str:
    """The wrapper's two lines, read from outside while the scope still exists."""
    rel = Path(f"/proc/{pid}/cgroup").read_text().strip().rpartition(":")[2]
    root = Path("/sys/fs/cgroup") / rel.lstrip("/")
    events = dict(x.split() for x in (root / "memory.events").read_text().splitlines())
    return f"peak={(root / 'memory.peak').read_text().strip()}\noom={events['oom_kill']}\n"
```

  `run` calls `before_kill(child.pid)` between the timeout and `_kill_group`. `run_measured` stores the text and suppresses `OSError`, `KeyError` and `ValueError`: a figure that cannot be read leaves `peak_rss_kb` as `None` and must not hide the timeout. Read it only when the path's last part is this step's unit name, so that a scope that never started does not report another cgroup.
- [ ] `_not_run_reason` tests the timeout first, then `oom_killed`, then the signal.
- [ ] Update the pinned wording in existing tests only where it now begins with `ran out of resources`.
- [ ] Commit.

---

### Task 3: A crash or a checker's own limit is not a rejection

```yaml-task
id: 3
description: Report a kernel that crashed inside lake comparator, or a checker that hit its own limit, as error.
role: executor
model: sonnet
tdd: required
requirements: [R2, R4]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external.CheckerLimitTests tests.test_audit_external.CrashedKernelTests
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_external
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_audit_source_checks.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
  - tests/test_audit_source_checks.py
depends_on: [2]
```

**Files:** `scripts/audit_external.py` (`_require_exit_zero` 3087, `_judge_leanchecker` 3766, `_judge_invocation` 3889, `_refuse_unjudged` 4546).

**Interfaces:**
- Produces: `checker_limit(proc: Proc) -> str | None`, the limit named by a whole output line of a run that exited non-zero.

Measured 2026-12-26:
- lean4lean with a lowered limit exits 1 and prints on stderr `lean4lean found a problem in Init.Data.Nat.Gcd:` and then `at Nat.gcd: (kernel) deep recursion detected, use ``set_option maxRecDepth <num>`` to increase the limit` (single backticks in the real text), or `at <name>: (kernel) deterministic timeout`. Lean's third text is `(kernel) excessive memory consumption detected`.
- `lake comparator` with a kernel that dies of SIGSEGV prints `nanoda kernel rejected the solution` on stdout and `error: nanoda exited with 139` on stderr. Only the first kernel that did not accept is named there.

- [ ] `CheckerLimitTests`: each of the three texts, alone and after `at <name>: `, is a limit; `at foo: (kernel) declaration type mismatch` is not; a line that only contains a limit's text inside a longer line, such as `at «(kernel) deterministic timeout»: (kernel) declaration type mismatch`, is not; exit 0 is never one.
- [ ] Through the real judging functions: C10 with a module that hit a limit is `error`; C10 with one limit and one real rejection is `fail`; C9 with a limit is `error`.
- [ ] Implement with one compiled pattern used with `fullmatch` on each stderr and stdout line: optional `.*: `, then `(kernel) ` and one of the three texts, the recursion text with or without its advice. Raise `ToolError`, not `SetupError`. In C10, set `Invocation.unrun` so the existing rule "a violation outranks an unrun module" applies.
- [ ] `CrashedKernelTests.test_real_comparator`: copy `tests/fixtures/fidelity-probes` to a temporary directory, add a config equal to `probe/comparator.json` plus `"external_kernels": {"nanoda": ["/bin/sh", "-c", "kill -SEGV $$"]}`, run `lake comparator --config` there with the four `GIT_*` variables removed, and assert the two lines above and that `_refuse_unjudged` raises `ToolError` naming `nanoda` and 139. Skip without `lake`, but fail when `CI` is `true`, as the other lake tests do.
- [ ] Same class, on text: exit 1 with `rejected` stays a rejection; exit 101 (a Rust panic) stays a rejection; 134 and 139 are `error`.
- [ ] `_refuse_unjudged` matches `error: <kernel> exited with <n>` as a whole stderr line, for a kernel in `KERNEL_ORDER`, with `n > 128`, and raises `ToolError` naming every kernel that did not accept. Call it before `_require_exit_zero`, as today. The recorded verdict of the named kernel becomes `error`, which the renderer already knows.
- [ ] Commit.

---

### Task 4: Refuse a machine whose memory-pressure killer covers the user

```yaml-task
id: 4
description: Refuse to start an audit run when systemd-oomd may kill the user's service or a slice above it.
role: executor
model: sonnet
tdd: required
requirements: [R5]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external.PressureKillerTests
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_host
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_external
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_audit_source_checks.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py tests/test_audit_host.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
  - tests/test_audit_source_checks.py
  - tests/test_audit_host.py
  - audits/host.json
depends_on: [3]
```

**Files:** `scripts/audit_external.py` (the `make audit` entry, before the run directory is made; `Ctx.scope`), `audits/host.json`.

**Interfaces:**
- Produces: `pressure_killer(uid: int) -> str | None`, the refusal text or `None`; PR4's `make audit-away` calls it too.

- [ ] `PressureKillerTests` replace `systemctl` through the repo's fake-tool helper (`FakeToolCase`):
  - `systemd-oomd` inactive: `None`, whatever the settings say.
  - active, and `kill` for either property on each of `user@<uid>.service`, `user-<uid>.slice`, `user.slice` and `-.slice` in turn: the text names the unit, the property and the remedy `<property>=auto`.
  - active, all `auto`: `None`.
  - `systemctl` missing, exiting non-zero for `show`, or printing fewer units than asked: a refusal that says the setting could not be read. Unknown is not safe.
  - the audit entry returns non-zero, prints the text and creates no run directory; with scopes off (`Ctx.scope` false, as tests use) the check is skipped.
- [ ] Implement with `systemctl is-active systemd-oomd` (exit 3 means inactive, exit 4 means no such unit; both give `None`) and one `systemctl show -p Id -p ManagedOOMMemoryPressure -p ManagedOOMSwap -- <units>`, whose blocks are separated by a blank line. Put `--` before the units: `-.slice` starts with a dash.
- [ ] `audits/host.json`: add a top-level `"systemd"` list with one entry, `"unit": "user@.service"`, `"settings": {"ManagedOOMMemoryPressure": "auto", "ManagedOOMSwap": "auto"}`, `"stage": "audit"`, and a `why` that names the 2026-12-25 kill of an audit step on `claude`. Extend the host test's list of top-level keys and compare the property names with the code's.
- [ ] Commit.

---

### Task 5: Options per library and time limits

```yaml-task
id: 5
description: Accept library_options and time_limits in audit.json and apply them.
role: executor
model: sonnet
tdd: required
requirements: [R6, R8]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external.LibraryOptionsTests tests.test_audit_external.TimeLimitTests
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_external
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_audit_source_checks.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
  - tests/test_audit_source_checks.py
depends_on: [4]
```

**Files:** `scripts/audit_external.py` (`TOP_OPTIONAL` 78, `AuditConfig` 141, `_load_options` 413, `_lakefile_text` 1459, `make_sol` 1678, `_c10_run` 3863, `timeout_for` 4822).

**Interfaces:**
- Produces: `AuditConfig.library_options: tuple[tuple[str, tuple[tuple[str, bool | int | str], ...]], ...]` and `AuditConfig.time_limits: tuple[tuple[str, int], ...]`, both `()` when absent; `check_module_keys(cfg, closure) -> None`.

- [ ] `LibraryOptionsTests`:
  - loader: a value that `lean_options` would refuse is refused; an empty options object, a key that is not a dotted name, and a key nested under another key (`A.B` and `A.B.C`) are refused. Nesting is refused because Lake gives a module the options of one library only.
  - text: `sol/lakefile.toml` gains, after `AuditSolution`, one `[[lean_lib]]` per key named `AuditOptions<index>`, `globs = ["<key>.*"]` and `[lean_lib.leanOptions]` with quoted option names; `pristine/lakefile.toml` is unchanged; without the field both files are byte for byte what they are today.
  - real lake, core only: take the generated text, drop the `[[require]]` block, and build modules `P.A`, `P.A.B` and `P.C`, each holding `theorem t : ∀ x : α, x = x := fun _ => rfl`, with `autoImplicit` false at the top and true for `P.A`. `P.A` and `P.A.B` build and `P.C` fails. Skip without `lake`, fail when `CI` is `true`. The trial saw the later library win; this test is what holds that.
- [ ] `TimeLimitTests`:
  - loader: keys are ids of the checks or dotted module names; `C99`, `S0`, zero, a negative number, a bool and a string are refused.
  - `timeout_for` returns the entry of its check exactly, not scaled, before looking at the last pass.
  - a C10 module gets the smaller of the check's remaining time and its own limit, 3,600 s without an entry.
- [ ] `check_module_keys` runs with the closure known and before `make_sol` writes anything; it raises `SetupError` naming each key of either field that is not a module of the closure.
- [ ] Commit.

---

### Task 6: Manifest size, and C9 and C15 once per module

```yaml-task
id: 6
description: Read manifest.txt up to 64 MiB, and replay each distinct solution module once in C9 and C15.
role: executor
model: sonnet
tdd: required
requirements: [R7, R9]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external.ManifestSizeTests tests.test_audit_external.ReplayOnceTests
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_external
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_audit_source_checks.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
  - tests/test_audit_source_checks.py
depends_on: [5]
```

**Files:** `scripts/audit_external.py` (`MAX_SOURCE_BYTES` 585, `_read_fd` 722, `_read_bytes` 741, `_manifest_hashes` 3621, `_replay_each` 3785).

- [ ] `ManifestSizeTests`, with sparse files made by `truncate`: a source file of 16 MiB plus one byte is refused and the text says 16 MiB; a `manifest.txt` of that size is read; one of 64 MiB plus one byte is refused and the text says 64 MiB.
- [ ] `_read_fd` and `_read_bytes` take `limit: int = MAX_SOURCE_BYTES`; the message states the limit it used; only `_manifest_hashes` passes `MAX_MANIFEST_BYTES = 64 << 20`.
- [ ] `ReplayOnceTests`: three comparators with one solution module start one checker, `counts["modules"]` is 1 and the step label ends in 0; two modules named by three comparators start two, in the order first named; a comparator without a solution module among others that have one is refused before any checker starts. The last case fails if the length comparison is made after duplicates are removed. Run each for C9 and for C15.
- [ ] Commit.

---

## Orchestrator steps

1. Before Task 1: create branch `feat/audit-bsd-pr1` in its own worktree from `origin/master`.
2. After Task 6: `make test < /dev/null` in the background, then the two Fibonacci audits of "Verification".
3. Merge order, agreed with the ansible session on 2026-12-26: its `math_proofs_host` role refuses unknown and missing keys of `audits/host.json`, so its PR that accepts both shapes merges before this one. The shapes: `memory.step_reserve_gib` integer, `memory.swap` string, `systemd` a list of `unit`, `settings`, `stage`, `why`. Tell that session if any of them changes. The PR body states the dependency.
4. `finishing-a-development-branch`; open the PR as a draft; the operator merges.
5. `docs/superpowers/README.md`: the row for this spec links this plan; add a row for PR2's plan when it exists.

## Non-goal check

Fresh reviewer, 2026-12-26: N1 to N5 `CLEAR`. Closest call N2: Task 6 removes repeated replays of one module; every distinct module is still checked, and a comparator without a solution module is refused. No change to the plan.
