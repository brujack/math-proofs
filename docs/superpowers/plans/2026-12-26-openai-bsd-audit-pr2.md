# OpenAI BSD Audit, PR2: Exact-Module C10, Second Proofs and Empty Modules Implementation Plan

spec: docs/superpowers/specs/2026-12-26-openai-bsd-audit-design.md
scope: PR2

> **Status: DONE** (#54): Fibonacci passes on `claude`, and Beal passes C10 on workstation with 925 replays for 925 modules and a peak of 3.1 GiB. The recorded runs of V1 follow the library-path fix.

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** C10 checks each closure module exactly once under 8 GiB, checks second proofs instead of failing on them, accepts a module without declarations only when it is listed and proven empty, and records what it saw.

**Architecture:** Both lean4lean patches gain the exact-module rule and the second-proof rule. `scripts/ExportCheck.lean` gains `empty` mode. `scripts/audit_external.py` compares three observed lists with `audit.json` and writes them, with the 8 GiB runs' figures, into a new `c10` record of `results.json`.

**Tech Stack:** Lean v4.34.1 and v4.36.0, lean4lean at the two pinned commits, Python 3 standard library, unittest, ruff 0.17.4, pyright 1.1.411.

## Global Constraints

- `scripts/audit_external.py` uses the standard library only; `scripts/ExportCheck.lean` uses Lean core only and compiles without output on v4.34.1 and v4.36.0.
- Every step that reaches no judgment is `error`, never `pass` or `fail`. A rule violation is `fail` and outranks `error`.
- The patch files keep their names. Their sha256 in `audits/tools.json` changes with them.
- No change to any recorded run under `docs/audits/`, any challenge, any `site.json`, or any `audit.json` (Beal's `expected_dupskips` stays as it is).
- An absent list in `audit.json` means the empty set, for all three lists. Euclid and Fibonacci have recorded 0 dupskips in every run, so nothing recorded changes its verdict.
- Commands run from the worktree root with the main checkout's `.venv/bin`, then `~/.elan/bin`, first on `PATH`, and with `< /dev/null`.
- Work test first: write the failing test, run it, see it fail for the stated reason, then change the code.

## Verification

- `make test` once after the last task (orchestrator, shards in parallel): every part passes.
- V1: from the merged commit, `make audit` for Beal, Euclid and Fibonacci on `claude` and workstation. Each is `pass`, export hashes equal the recorded ones, C10 `replays` equals `modules` (925, 2, 2), and Beal's largest C10 peak is under 8 GiB. The six runs are recorded in a second, data-only PR.
- Before the PR is marked ready, the same Beal run from the finished branch on workstation, not recorded.
- Edge cases, each a test against the real patched checker: a wrong second proof, a proof that is only the lemma itself, one through a helper, an unlisted second proof, a definition that differs, a module with private constants only.

Measured while planning (2026-12-26):

- The ten Beal modules that passed 8 GiB in today's run (Cone 83.7 GiB, Bose 67.6) all have submodules. Checked exactly, under a real 8 GiB scope without swap, all ten pass in 4 to 5 s with cgroup peaks of 161 to 224 MiB. The shipped checker on `ScaledModel` is killed under the same cap.
- With the trial checker, the six Lean files of Task 1 give the outcomes listed there.
- A fresh build of the v4.36.0 checker takes 20 s on 4 CPUs, Batteries' needed files included, so CI can build it.
- `readModuleDataParts` exists in v4.34.1 and v4.36.0. On the BSD build, the five modules without declarations have 0 constants in all three parts; a v4.36.0 module with one private theorem has 0, 0 and 1.

---

### Task 1: The two lean4lean patches

```yaml-task
id: 1
description: Make both patched lean4lean versions check exactly the named module and check second proofs, tested against the real checker.
role: executor
model: sonnet
tdd: required
requirements: [R10, R11, R16]
acceptance:
  - cmd: python3 -m unittest tests.test_lean4lean_patch
    exit_code: 0
    stderr_match: "OK"
  - cmd: python3 -m unittest tests.test_ci_shards
    exit_code: 0
  - cmd: ruff check tests/test_lean4lean_patch.py
    exit_code: 0
  - cmd: ruff format --check tests/test_lean4lean_patch.py
    exit_code: 0
  - cmd: pyright tests/test_lean4lean_patch.py
    exit_code: 0
max_retries: 3
files_touched:
  - audits/patches/lean4lean-dupskip.patch
  - audits/patches/lean4lean-v4.36.0.patch
  - audits/tools.json
  - tests/test_lean4lean_patch.py
  - tests/ci_shards.json
depends_on: []
parallel_group: base
```

**Interfaces:**

- Produces: stdout lines `replaying <module>` (once), `dupskip: skipped identical duplicate <name>`, `dupproof: checked second proof of <name>`, last line `checked <n> declarations`. A refusal exits 1 with `lean4lean found a problem in <module>:` and `at <name>: ...` on stderr.

**Patch, `Main.lean`:** `if target.isPrefixOf m then` becomes `if target == m then`. In the v4.36.0 patch the cache-filling block stays.

**Patch, `Lean4Lean/Replay.lean`**, directly after the existing `dupskip` return, inside `if let some existing := ...`:

```lean
        -- dupproof: a theorem the imports already hold with the same statement and another
        -- proof. The second proof is checked in full under a fresh name, then dropped; the
        -- imported one stays. Walk this module's own declarations first: a proof that
        -- reaches `name` through them is circular.
        if let (.thmInfo e, .thmInfo n) := (existing, ci) then
          if e.levelParams == n.levelParams && e.type == n.type then
            let news := (← read).newConstants
            let mut seen : NameSet := {}
            let mut todo := n.value.getUsedConstants.toList
            while !todo.isEmpty do
              let c := todo.head!
              todo := todo.tail!
              if c == name then
                throw <| IO.userError s!"at {name}: the second proof uses the lemma it proves"
              unless seen.contains c do
                seen := seen.insert c
                if let some d := news[c]? then
                  todo := d.getUsedConstantsAsSet.toList ++ todo
            let fresh := `_dupproof ++ name
            let probe : Declaration := .thmDecl { n with name := fresh, all := [fresh] }
            match Lean4Lean.addDecl (← get).env probe true (fuel := (← read).fuel) with
            | .error ex =>
              throw <| IO.userError
                s!"at {name}: second proof refused: {← (ex.toMessageData {}).toString}"
            | .ok _ =>
              modify fun s => { s with pending := s.pending.erase name }
              println! "dupproof: checked second proof of {name}"
              return
```

The environment that `addDecl` returns is dropped, so `_dupproof` names never enter a later check. Make each patch in a clone of `https://github.com/digama0/lean4lean` at the commit in `audits/tools.json` with `git diff`, apply the old patch first, and write the new sha256 to `audits/tools.json`. The v4.34.1 patch does not change `lean-toolchain` unless the shipped one does.

**Tests, `tests/test_lean4lean_patch.py`** (shard `tooling-scripts`). `setUpClass` clones the pinned commit, checks the patch's sha256, applies it and runs `lake build lean4lean`. The class for the root toolchain (v4.36.0) must run in CI; the one for v4.34.1 skips when that toolchain is not installed, as `test_export_check.py` does.

Probe files are compiled against a stub `A` holding `theorem P.keep : True := trivial`, then checked with an `A` that also has `theorem P.x : 1 + 1 = 2 := rfl` and `def P.d : Nat := 1`. The last three use `run_elab` with `addDecl` under `set_option debug.skipKernelTC true`.

| Module           | Holds                                | Expected                                                                     |
| ---------------- | ------------------------------------ | ---------------------------------------------------------------------------- |
| `Good`           | `P.x := by decide`                   | exit 0, one `dupproof:` line, `checked 0 declarations`                       |
| `Same`           | `P.x := rfl`                         | exit 0, one `dupskip:` line                                                  |
| `Defn`           | `def P.d : Nat := 2`                 | exit 1, `constant has already been declared 'P.d'`                           |
| `Wrong`          | `P.x := trivial`                     | exit 1, `at P.x: second proof refused`                                       |
| `Self`           | `P.x := P.x`                         | exit 1, `the second proof uses the lemma it proves`                          |
| `Helper`         | `P.h := P.x`, `P.x := P.h`           | exit 1, same text                                                            |
| `Dir`, `Dir.Sub` | `Dir.Sub` holds an ill-typed theorem | checking `Dir` exits 0 with one `replaying` line; checking `Dir.Sub` exits 1 |

- [ ] Write the tests; run them against the shipped patches. `Good`, `Wrong`, `Self`, `Helper` and `Dir` must fail; `Same` and `Defn` pass.
- [ ] Change both patches and `audits/tools.json`; run again: all pass on both toolchains.
- [ ] Commit: `feat(audit): check exactly one module and its second proofs in lean4lean`.

### Task 2: `empty` mode of ExportCheck

```yaml-task
id: 2
description: Add an ExportCheck mode that says whether one module's own compiled data holds any constant.
role: executor
model: sonnet
tdd: required
requirements: [R13, R16]
acceptance:
  - cmd: python3 -m unittest tests.test_export_check
    exit_code: 0
    stderr_match: "OK"
  - cmd: ruff check tests/test_export_check.py
    exit_code: 0
  - cmd: ruff format --check tests/test_export_check.py
    exit_code: 0
  - cmd: pyright tests/test_export_check.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/ExportCheck.lean
  - tests/test_export_check.py
depends_on: []
parallel_group: base
```

**Interfaces:**

- Produces: `export-check empty <module>`. Exit 0 with exactly `export-check: empty <module>: 0 constants`; exit 1 with `export-check: empty <module>: refused: <n> constants`; anything else exits 2 with a reason on stderr and nothing on stdout.

```lean
/-! ## `empty` -/

/-- The module's own `.olean` with the `.server` and `.private` parts that lie beside it. -/
def modulePartPaths (module : Name) : IO (Array System.FilePath) := do
  let olean ← findOLean module
  let parts ← #["server", "private"].filterM fun ext => (olean.addExtension ext).pathExists
  return #[olean] ++ parts.map olean.addExtension

/-- The most constants any part holds. A module-system file must have all three parts and
any other file only the first; another mix is no judgment. -/
unsafe def constantsHeld (module : Name) : ExceptT Fail IO Nat := do
  initSearchPath (← findSysroot)
  let parts ← readModuleDataParts (← modulePartPaths module)
  let whole := if parts.any (·.1.isModule) then 3 else 1
  unless parts.size == whole do
    throw (.noJudgment s!"{parts.size} compiled parts, expected {whole}")
  return parts.foldl (init := 0) fun most (data, _) =>
    max most (max data.constNames.size data.constants.size)
```

`main` gets the arm `| ["empty", moduleArg] => judgeEmpty moduleArg`, with `judgeEmpty` written like `judge`: same label, same anonymous-name refusal, same `catch`. `usage` gains a line. A missing `.olean` throws and ends in exit 2.

**Tests:** a module with no declarations (exit 0); a plain theorem (exit 1, `1 constants`); a `module` file whose only theorem is private (exit 1); a `module` file without declarations (exit 0); one of its parts removed (exit 2); a missing module, no argument and two arguments (exit 2). Run every case on each toolchain the file already covers.

- [ ] Write the tests; see them fail with the usage text and exit 2.
- [ ] Add the mode; run again; run the whole file, so `faithful` and `statements` are unchanged.
- [ ] Commit: `feat(audit): let ExportCheck report a module without constants`.

### Task 3: The three lists in `audit.json`

```yaml-task
id: 3
description: Load expected_dupproofs and expected_empty_modules, and read an absent list as the empty set.
role: executor
model: sonnet
tdd: required
requirements: [R12, R14]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external.ExpectedListTests
    exit_code: 0
    stderr_match: "OK"
  - cmd: ruff check scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: ruff format --check scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
depends_on: []
parallel_group: base
```

**Interfaces:**

- Produces on `AuditConfig`: `expected_dupskips: tuple[str, ...] = ()`, `expected_dupproofs: tuple[str, ...] = ()` (entries `<module>: <name>`), `expected_empty_modules: tuple[str, ...] = ()`.
- `_load_dupskips` becomes `_load_sorted(raw, key, where) -> tuple[str, ...]`, which refuses an unsorted or repeated entry and returns `()` for an absent key.

An `expected_dupproofs` entry must split at its first `": "` into a dotted module name under `module_prefix` and a non-empty name without a line break. An `expected_empty_modules` entry must be a dotted module name under `module_prefix`. Whether it lies in the closure is C10's question (Task 5), because R14 makes that a `fail`. Add both keys to the optional keys of `audit.json`.

- [ ] Write `ExpectedListTests`: absent, empty, valid, unsorted, repeated, no `": "`, a module outside the prefix, an empty name, a line break; each refusal names its key.
- [ ] Implement. In `C10Tests`, `expected_dupskips=None` becomes `()`, and `test_dupskips_are_recorded_when_none_expected` becomes a test that an unlisted dupskip fails.
- [ ] Commit: `feat(audit): list second proofs and empty modules in audit.json`.

### Task 4: One run per module, 8 GiB, and the lists judged

```yaml-task
id: 4
description: Judge C10 per module under an 8 GiB limit, compare the observed lists and return a c10 record.
role: executor
model: sonnet
tdd: required
requirements: [R10, R12, R15, R16]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external.C10Tests tests.test_audit_external.C10ListTests tests.test_audit_external.C10RecordTests tests.test_audit_external.RealC10LimitTests
    exit_code: 0
    stderr_match: "OK"
  - cmd: python3 -m unittest tests.test_audit_external
    exit_code: 0
  - cmd: ruff check scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: ruff format --check scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
depends_on: [1, 3]
```

**Interfaces:**

- Consumes: Task 3's three tuples.
- Produces: `CheckResult.c10: dict[str, Any] | None = None`, set by C10 whatever its status:

```python
{
    "limit_gib": 8,
    "peak_rss_kb": int | None,      # the largest of the runs, and the module it was
    "peak_module": str | None,
    "longest_seconds": float | None,
    "longest_module": str | None,
    "not_passed": [module, ...],    # sorted; every other closure module passed
    "dupskips": {"observed": [], "missing": [], "extra": []},
    "dupproofs": {"observed": [], "missing": [], "extra": []},
    "empty_modules": {"observed": [], "missing": [], "extra": []},
}
```

**Rules:**

- `_c10_sandbox` sets `memory_max` to `WORKER_MEMORY` (8 GiB) when the sandbox has scopes, and does not read `MemAvailable`. Without scopes it returns the sandbox unchanged.
- A module passes when it exited 0, its only `replaying` line names it, and its last line is `checked <n> declarations`. A second or foreign `replaying` line is a `fail` of that module. `replays` counts those lines, so a pass has `replays == modules`.
- `DUPPROOF = re.compile(r"dupproof: checked second proof of (.+)")`. A line that begins `dupproof:` and does not match is a `fail`, like `dupskip:`. Only lines before the last count.
- `checked 0 declarations` from a module with commands is accepted when the module printed a duplicate line of either kind. Otherwise the module goes to the empty list, which Task 5 judges; in this task an unlisted one fails and a listed one that declares or prints a duplicate fails.
- An extra entry always fails. A missing one fails only when its module completed or is not in the closure; a missing dupskip only when every module completed. "Completed" is an exit the checker itself reached (`Invocation.unrun` empty).
- The record is built before the verdict is raised, and `_run_check` stores it on `fail` and `error` too. The three lists are also written to the log, one line per entry.
- The existing `detail` (`dupskip_sha256 <digest>`) stays, because `audit-record` reads it.

- [ ] Write the tests with the fake checker: each rule above; a list entry whose module was killed (R16's last sentence: `error`, entry reported as missing, no `fail`); a `fail` beside an `error` is `fail`; the record in all three statuses. `test_prefix_selection_replays_more_than_once` becomes a `fail`.
- [ ] `RealC10LimitTests` (skipped without a working scope): `WORKER_MEMORY` patched to 64 MiB, one module that needs 200 MiB: `error`, `ran out of resources`, module in `not_passed`. `RealC10OverlapTests` tested the figure taken at C10's start, which no longer exists: delete it.
- [ ] Backlog leftover of PR1: C10 without scopes, on a machine with 8 GiB available, passes. Show that it fails when `_c10_sandbox` loses its scope condition.
- [ ] Commit: `feat(audit): run each C10 module once under 8 GiB and record its lists`.

### Task 5: Modules without declarations

```yaml-task
id: 5
description: Accept a listed module without declarations only when ExportCheck finds no constant in its compiled files.
role: executor
model: sonnet
tdd: required
requirements: [R14, R16]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external.C10EmptyModuleTests tests.test_audit_external.ExportCheckBuildTests tests.test_audit_external.C19Tests
    exit_code: 0
    stderr_match: "OK"
  - cmd: python3 -m unittest tests.test_audit_external
    exit_code: 0
  - cmd: ruff check scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: ruff format --check scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
depends_on: [2, 4]
```

**Interfaces:**

- Consumes: Task 2's command and lines; Task 4's `empty_modules` record.
- `_c19_compile(ctx, evidence)` becomes `_build_export_check(ctx, evidence, prefix)`: same source, sandbox and commands, step labels `<prefix>lean` and `<prefix>leanc`. C10 builds into its own directory `c10/`, C19 keeps `c19/`, so neither check trusts a binary that lay in the run directory while the other ran audited code. `c19_command` takes the directory as an argument.

**Rules:** C10 builds the checker only when `expected_empty_modules` is not empty, before it starts a module. For each listed module that is in the closure, completed, printed no duplicate line and checked 0 declarations, it runs `empty <module>` in the solution tree without network or writable path. Exit 0 with exactly the success line, and nothing on stderr: the module passes. Exit 1 with the refusal line: `fail`. Anything else: `error`. A listed module outside the closure is a `fail` and starts nothing. A checker that does not compile is an `error`.

- [ ] Write the tests: listed and empty passes; unlisted and empty fails; listed but the mode refuses; listed but declares; listed but printed a duplicate; not in the closure; exit 2; exit 0 with another line; text on stderr; a build failure; no list, then no build step starts.
- [ ] Implement; run `C19Tests` to show C19 is unchanged.
- [ ] Commit: `feat(audit): accept a listed module only when it holds no constant`.

### Task 6: Results version, recording, host file and docs

```yaml-task
id: 6
description: Write results_version 2, record the c10 object, and bring the host file, the page text and the docs in line.
role: executor
model: sonnet
tdd: required
requirements: [R12, R15]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external.ResultsFileTests tests.test_audit_external.C10PublicRecordTests tests.test_audit_host tests.test_render_audit_site
    exit_code: 0
    stderr_match: "OK"
  - cmd: python3 scripts/check_project_readmes.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - scripts/render_audit_site.py
  - audits/host.json
  - tests/test_audit_external.py
  - tests/test_audit_host.py
  - tests/test_render_audit_site.py
  - CLAUDE.md
  - AGENTS.md
  - docs/superpowers/README.md
depends_on: [5]
```

**Interfaces:**

- Produces: `results.json` with `"results_version": 2` as its first key, and `c10` inside C10's check entry (`null` for every other check).

**Changes:**

- `audit-record` keeps `c10` for C10 and sets it to `null` for any other check. It refuses a version 2 run whose C10 has no well-formed `c10` record. Names come from the audited repo, so each is stored through the existing scrub and `json.dumps`, and any page that shows one escapes it.
- Runs without `results_version` still record and render as before (N5).
- `audits/host.json`: `memory.why` says that each C10 process has a fixed 8 GiB, and that all local `git` commands, the fetches of git and lake, and S0's host probes run outside scopes. `largest_recorded_step_gib` stays 86: the host test takes the largest over all recorded runs, the old ones included. `memory.why` says that this figure is from a run before the 8 GiB limit.
- `render_audit_site.py`: for a run with `results_version` 2 the patch note adds: "A second proof of a theorem already loaded is checked in full. Lean keeps the later proof, and the export kernels check that one again." The note of older runs is unchanged.
- `CLAUDE.md`: ExportCheck's modes read `faithful, statements, empty`; copy the body to `AGENTS.md`. `CLAUDE.md` is 26,266 bytes of 30,000.
- Remove the Backlog row "BSD audit PR2: two leftovers of PR1".

- [ ] Write the tests, implement, commit: `feat(audit): record C10's lists under results version 2`.

## Orchestrator steps after Task 6

1. `make test`, shards in parallel; Phase 3 gates; push; draft PR. Task 1 adds a network clone to CI: read its log and confirm that the v4.36.0 class ran.
2. Beal from the finished branch on workstation (about 4.5 h); compare export hashes and C10 counts with the recorded runs; then mark the PR ready. The operator merges.
3. A separate small PR closes the `LD_LIBRARY_PATH` weakness of C9, C10 and C11 (Backlog P1; operator, 2026-12-26), so that the runs are recorded once.
4. V1: the six recorded runs from the commit that has both PRs, Beal on both machines at the same time. A data-only PR with the runs.
5. Mark PR2 Done in the index and write the PR3 plan.

## Non-goal check

One fresh reviewer (Opus, 2026-12-26) read this plan against N1 to N5: five CLEAR, no CONFLICT, no UNCLEAR.
