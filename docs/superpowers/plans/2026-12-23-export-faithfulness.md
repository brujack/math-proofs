# Export Faithfulness Check (C19) Implementation Plan

spec: docs/superpowers/specs/2026-12-23-export-faithfulness-design.md

> **For agentic workers:** REQUIRED SUB-SKILL: Use subagent-driven-development (the local override) to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** add audit check C19, which ties every export the kernels judge to the `.olean` files and compares the challenge's statements without `lake comparator`.

**Architecture:** `scripts/ExportCheck.lean` is a standalone Lean program with its own NDJSON reader and two modes, `faithful` and `statements`. `scripts/audit_external.py` compiles it once per run outside the audited trees, starts it through the system loader, runs it three times per comparator and judges its one output line against its own constant count. The renderer states the result only for a passing C19.

**Tech Stack:** Lean 4 (v4.34.1 and v4.36.0, core only), Python 3 standard library, bubblewrap, unittest.

## Global Constraints

- All work happens in one feature worktree, `.worktrees/export-faithfulness`, branch `feat/export-faithfulness`, from `origin/master`. Put `.venv/bin` of the main checkout first on `PATH`.
- No new third-party dependency, no change to `audits/tools.json`, no change to any challenge, `comparator.json`, `forbidden.json`, `lean-toolchain` or Mathlib pin (N3, N4). No change to what C3, C9 to C12 or C15 to C17 check or how they judge (N2).
- `ExportCheck.lean` imports only `Lean` and uses none of `LeanExport`, `Export`, `Lean.Json` (R1). One source must compile unchanged on v4.34.1 and v4.36.0.
- Success line, exactly one on stdout: `export-check: <mode> <module>: <n> constants, <u> unreached`, exit 0. Refusal: `export-check: <mode> <module>: refused: <reason>`, exit 1. Everything else exits 2.
- Every `lake` or `git` call in a test strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR`, `GIT_INDEX_FILE`.
- Build the checker once per test class. Size any pool with `tests/lean_pool.py`.
- Never write under `~/.cache/math-proofs/audit/runs` of an existing run. Copy first.
- Task gates are scoped, because `make test` runs longer than one tool call allows. The orchestrator runs `make test` once after Task 6.
- A prototype that already passes on every real export may still exist at `/tmp/claude-1000/s/823245208396/scratchpad/rt/Rt3.lean`. It is a reference, not the deliverable: it lacks the `meta` rule, the exit-code split, the unreached rule and pinned reasons, and it walks no `Quot` rule. It passed with the default 8 MB stack through the system loader (measured 2026-12-23, both Beal-family solutions, 84 s each), so no stack handling is needed.

## Verification of the whole change

1. `make test` passes in the worktree.
2. On `claude`, before the PR: the finished checker, built by Task 4's own compile step, run on copies of the kept Euclid and Beal runs, prints the V1 and V2 counts (688, 4,379, 687; 1,497, 129,739, 1,496; 837, 129,741, 836), and V3, V4, V6 and V7 hold.
3. After the merge: full audits of both families on `claude` and workstation, recorded in a second PR, then the site (V1, V2, V5).

Edge cases that must be seen to fail: a structure differing only in a constructor's field type; a walk that skips pinned types; a planted glibc-named library; an unknown format version.

---

### Task 1: The checker's reader and `faithful` mode

```yaml-task
id: 1
description: "ExportCheck.lean reads an export strictly and compares every record with the .olean constant of that name"
role: executor
model: sonnet
tdd: required
acceptance:
  - cmd: "CI=true python3 -m unittest tests.test_export_check.FaithfulTests tests.test_export_check.ReaderTests"
    exit_code: 0
    stderr_match: "(?m)^OK$"
  - cmd: "PYTHONPATH=tests python3 -m unittest tests.test_ci_shards tests.test_root_pyright_scope"
    exit_code: 0
  - cmd: "python3 scripts/check_project_readmes.py"
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/ExportCheck.lean
  - scripts/check_project_readmes.py
  - tests/test_check_project_readmes.py
  - tests/test_export_check.py
  - tests/fixtures/export-probes/Probe.lean
  - tests/fixtures/export-probes/ProbeChallenge.lean
  - tests/ci_shards.json
depends_on: []
requirements: [R1, R2, R3, R4, R6, R7, R8, R14]
```

**Interfaces produced:** `ExportCheck faithful <module> <export> <target>...`; in `tests/test_export_check.py`, `build_checker(toolchain_bin: Path, out: Path) -> Path`, `export(toolchain_bin, exporter, module, targets, out) -> Path`, `run_checker(binary, args, lean_path) -> CompletedProcess`, and class `CheckerCase` with the built binary and both fixture exports.

- [ ] Fixture. `Probe.lean` (solution) and `ProbeChallenge.lean` (same definitions, `sorry` bodies) in namespace `Probe`, core only: a mutual inductive pair, a nested inductive (`inductive T | node (l : List T)`), `structure S where val : Nat; h : val > 0`, a definition using `Quot.mk`, definitions with a natural and a string literal, a `let` and a projection, and `mutual` pairs of `def`, `theorem` and `partial def`. Theorems mention one member of each pair. Compile with `lean -o`; export with the toolchain's `leanexport` and the non-`Euclid.` names of `audits/euclid/Euclid.targets.txt` plus the fixture's theorems.
- [ ] Failing tests first: accept the unaltered solution export with `n` equal to a Python count (non-inductive records plus each block's `types`, `ctors`, `recs`), `u = 0`, and named fixture constants present; accept one changed `binderInfo` (assert the bytes differ, same `n`).
- [ ] One failing test per `faithful` refusal in R8, table-driven, each a well-formed edit of the export with the reason and constant asserted. Generate edits by parsing lines with Python `json`, resolving names through the `in` table.
- [ ] `ReaderTests`: refusals of R4 (exit 1) and no-judgment inputs of R4 (exit 2: format version `3.2.0`, no `meta`, second `meta`, unknown record kind, node kind and key).
- [ ] Implement. Tokenizer over `ByteArray`. Names, levels and expressions in arrays by index, required in order. Expression nodes drop binder name, binder info and `nondep`. Compare `Expr` with a node index recursively, skipping `mdata`, memoising on the pair (address, index) for terms the environment owns only. `importModules #[{ module }] {} (loadExts := false) (level := .private)`. Recursor sets come from one scan of the environment keyed on every name in `RecursorVal.all`. The `all` of `def`, `thm` and `opaque` is compared and requires no record. Two exception types: `refused` exits 1, everything else exits 2, `main` catching all.
- [ ] Add `scripts/ExportCheck.lean` to `ORPHAN_EXEMPT_FILES` with a test that `scripts/Other.lean` is still refused. Add the test file to the `tooling-scripts` shard.
- [ ] Commit.

---

### Task 2: `statements` mode

```yaml-task
id: 2
description: "ExportCheck.lean compares the challenge export's statements, and everything they reach, with the solution environment"
role: executor
model: sonnet
tdd: required
acceptance:
  - cmd: "CI=true python3 -m unittest tests.test_export_check"
    exit_code: 0
    stderr_match: "(?m)^OK$"
  - cmd: "python3 -m unittest tests.test_root_pyright_scope"
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/ExportCheck.lean
  - tests/test_export_check.py
  - tests/fixtures/export-probes/Probe.lean
  - tests/fixtures/export-probes/ProbeChallenge.lean
depends_on: [1]
requirements: [R5, R6, R7, R8]
```

**Interfaces.** Consumes Task 1's `CheckerCase`. Produces `ExportCheck statements <module> <challenge export> <theorem,...> <target>...` with `u = 1` on success.

- [ ] Failing tests: accept the unaltered `ProbeChallenge` export against `Probe` with `n + u` equal to the Python count and `u = 1`.
- [ ] Failing refusal tests, reason and constant pinned: a pinned statement that differs; a pinned theorem absent from the solution; one present there as an axiom; a reached definition with a different body; an unpinned target that differs; and a challenge whose `S` has `h : val > 5` where the solution has `h : val > 0`. Build the last three as real Lean source variants written to a temporary directory, not as edited exports.
- [ ] Failing exit-2 tests: a pinned theorem that is not a target; an extra well-formed record nothing reaches; and the weakened walk. For the last, copy `ExportCheck.lean`, replace the one expression that enqueues a pinned theorem's type constants with an empty list, assert exactly one replacement happened, build it, and expect exit 2.
- [ ] Implement as a worklist from the targets. Index records by every name they declare; an inductive record is compared once and declares its whole block. A pinned theorem compares universe parameters and type only, and both sides must be theorems. "Reached" is R5's list: names in type and value, projection type names, `ctors`, `induct`, an inductive's or recursor's `all`, recursor rules, and the whole block. Take reached names from the environment constant, not from comparison side effects, so a memo hit cannot hide one. Unreached must be exactly `sorryAx`, else exit 2 naming the first other record.
- [ ] No option of the shipped checker weakens a mode.
- [ ] Commit.

---

### Task 3: The other audited toolchains

```yaml-task
id: 3
description: "The checker tests also run under every audited toolchain that is not the root one, or say why not"
role: executor
model: sonnet
tdd: required
acceptance:
  - cmd: "python3 -m unittest -v tests.test_export_check.OtherToolchainTests"
    exit_code: 0
    stderr_match: "covered leanprover/lean4:v4.34.1"
  - cmd: "python3 -m unittest tests.test_root_pyright_scope"
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched:
  - tests/test_export_check.py
  - scripts/ExportCheck.lean
depends_on: [2]
requirements: [R16]
```

- [ ] Read toolchains from `audits/*/audit.json`, minus `lean-toolchain`'s. For each, find the elan toolchain directory and the exporter: `bin/leanexport` from v4.35.0; below it `~/.cache/math-proofs/audit-tools/<elan name>/lean4export-*/.lake/build/bin/lean4export`, on `claude` `lean4export-076e8e57707e813375e8f9da8bf989799ace9680-none`.
- [ ] Run Task 1's and Task 2's cases there by parametrising `CheckerCase`, not by copying tests. Print `covered <toolchain>` to stderr.
- [ ] Skip with a message naming the missing piece and its remedy: `elan toolchain install <toolchain>`, or `make audit FAMILY=<family>` for the exporter. Test the skip message with an empty cache root and an empty elan directory.
- [ ] Commit.

---

### Task 4: Check C19 in the audit tool

```yaml-task
id: 4
description: "audit_external.py compiles, launches and judges the checker as C19 between C11 and C12"
role: executor
model: sonnet
tdd: required
acceptance:
  - cmd: "CI=true python3 -m unittest tests.test_audit_external.C19Tests tests.test_audit_external.C19LaunchTests tests.test_audit_external.C19CountTests"
    exit_code: 0
    stderr_match: "(?m)^OK$"
  - cmd: "python3 -m unittest tests.test_audit_external.PrerequisiteTests tests.test_audit_external.RunSequenceTests tests.test_audit_external.C11Tests tests.test_audit_external.C9Tests"
    exit_code: 0
  - cmd: "python3 -m unittest tests.test_root_pyright_scope"
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
depends_on: [2]
requirements: [R8, R9, R10, R11]
```

**Interfaces produced:** `EXPORT_CHECK_REL = "scripts/ExportCheck.lean"`, `export_constant_count(path: Path) -> int`, `check_c19(ctx: Ctx) -> CheckResult`, `Sandbox.bind_run: bool = True`.

- [ ] `C19CountTests`, then `export_constant_count`: records of the non-inductive declaration kinds plus `len(types) + len(ctors) + len(recs)` of each `inductive` record, streamed with `_record_kind` and `_load_record`.
- [ ] Registration: `"C19"` after `"C11"` in `CHECKS`, `PREREQUISITES["C19"] = ("C3", "C11")`, not in `STOP_ON_NOT_PASS` or `RECORD_PUBLIC`. Update the pinned sequences near lines 7537 and 7977 of the test file.
- [ ] Compile: copy the source to `<run>/c19/`, then in a sandbox with `bind_run=False` and writable `c19`, cwd `/w/c19`, run `<ELAN_TOOLCHAINS>/<name>/bin/lean -c ExportCheck.c ExportCheck.lean` and `.../bin/leanc -O3 -rdynamic -o export-check ExportCheck.c`. A non-zero exit is a `ToolError`. With `bind_run=False`, `_tree_binds` omits the `/w` bind; test that neither tree appears in the options.
- [ ] Run: `["lake", "-f", LAKEFILE, "env", "LEAN_ABORT_ON_PANIC=1", LOADER, "--library-path", "/usr/lib/x86_64-linux-gnu", "/w/c19/export-check", mode, module, "/w/<export>", ...]`. If `lake env` does not accept a `NAME=value` word, put `/usr/bin/env` before it. Sandbox `_tree_sandbox(ctx, tree, ())`. Before the runs: `_manifest_gate`, then each export's hash against `_recorded_hashes`.
- [ ] Judge per R10, in a pure function tested by table. Make all six runs' results, or three per comparator, before raising; any refusal raises `SetupError`, else any other problem raises `ToolError`. `counts` keys: `<comparator>_challenge_n`, `_challenge_u`, `_solution_n`, `_solution_u`, `_statements_n`, `_statements_u`.
- [ ] `C19LaunchTests`, real `lake`: a small core-only Lake project whose `.lake/build/lib/librt.so.1`, built with `leanc -shared`, has a constructor that prints a success line. The launch form does not load it; `lake env <binary>` does. Assert both.
- [ ] `verdict` tests: C19 `fail` with all else passing gives `fail`; `error` gives `error` (V4, first half).
- [ ] Commit.

---

### Task 5: Attested input and the audit page

```yaml-task
id: 5
description: "ExportCheck.lean is an attested input, and a passing C19 is stated on the audit page"
role: executor
model: sonnet
tdd: required
acceptance:
  - cmd: "python3 -m unittest tests.test_render_audit_site.C19PageTests tests.test_audit_external.C19InputTests"
    exit_code: 0
    stderr_match: "(?m)^OK$"
  - cmd: "python3 -m unittest tests.test_render_audit_site"
    exit_code: 0
  - cmd: "python3 -m unittest tests.test_audit_external.RecordRequiredInputTests tests.test_audit_external.RecordRefusalTests tests.test_audit_external.RecordContentTests tests.test_audit_external.TreeCleanTests"
    exit_code: 0
  - cmd: "python3 -m unittest tests.test_root_pyright_scope"
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - scripts/render_audit_site.py
  - tests/test_audit_external.py
  - tests/test_render_audit_site.py
depends_on: [4]
requirements: [R12, R13]
```

- [ ] Failing tests (`C19InputTests`): a run without `scripts/ExportCheck.lean` in `inputs` is refused by `--record`; the renderer requires it only where `reader.blob` finds it, so a page of an older record still renders.
- [ ] Add `EXPORT_CHECK_REL` to `_input_paths` and `_required_inputs` in `audit_external.py`, and to the helper tuple of `_required_inputs` in `render_audit_site.py`. Extend the three input fixtures near lines 59, 8982 and 9995 of `test_audit_external.py` and near 47, 602 and 629 of `test_render_audit_site.py`.
- [ ] Failing page tests (`C19PageTests`), then `_c19_sentences(doc)`, modelled on `_c18_sentence` and used beside it in `_trust_html`. A passing C19 yields fixed prose with no recorded text in it: every constant in the exports was compared with the `.olean` files by a reader independent of the exporter; the challenge's statements were compared with the solution's `.olean` files without `lake comparator`; Lean's `.olean` loader, compiler and runtime are shared by the checks; binder names and kinds are not compared.
- [ ] A missing, failed or errored C19 yields none of the first two sentences. Test all three.
- [ ] Commit.

---

### Task 6: ADR amendment, CLAUDE.md and Backlog

```yaml-task
id: 6
description: "Record C19 in ADR-0007, CLAUDE.md and the Backlog (docs-only, no behavior to test)"
role: executor
model: sonnet
tdd: not-applicable
acceptance:
  - cmd: "grep -qE '^## Amendment 2026-12-.*C19' docs/adr/0007-*.md"
    exit_code: 0
  - cmd: "grep -q 'ExportCheck.lean' CLAUDE.md"
    exit_code: 0
  - cmd: "grep -qE 'v4\\.38' CLAUDE.md"
    exit_code: 0
  - cmd: "test $(wc -c < CLAUDE.md) -le 30000"
    exit_code: 0
  - cmd: "python3 scripts/check_project_readmes.py"
    exit_code: 0
max_retries: 2
files_touched:
  - docs/adr/0007-external-proof-audit.md
  - CLAUDE.md
  - docs/superpowers/README.md
depends_on: [5]
requirements: [R15]
```

- [ ] ADR-0007: a dated amendment stating the two claims that rested on the exporter, what C19 adds, that C11's axiom judgment carries over, and the shared components (`.olean` loader, compiler, runtime).
- [ ] `CLAUDE.md` (23,033 bytes at planning, ceiling 30,000): name `scripts/ExportCheck.lean` in Layout beside `CheckProofs.lean`, C19 in the audit entry, and that a move to Lean v4.38 or later starts with extending the checker's format support.
- [ ] Backlog rows: an `.olean` reader written outside Lean; export format `3.2.0` with the byte-array literal for Lean v4.38.
- [ ] Set the plan-index row to In Progress and link this plan.
- [ ] Commit.

---

## Orchestrator steps

- [ ] After Task 6: `make test` in the worktree, in the background, branch checked before and after.
- [ ] V6: Task 3's gate output on `claude` shows v4.34.1 covered.
- [ ] V1 and V2 counts, V3, V4 (second half) and V7 on copies of `euclid/20261222T230644Z` and `beal-385/20261222T223834Z`, the independent runs in parallel. V7: print `env.header.moduleNames` resolved by the checker's search path and compare with the same under C9's `lake env`; do it with a scratch program, not a checker option.
- [ ] Phase 3 (`finishing-a-development-branch`), draft PR, ready only after every gate passes. The operator merges.
- [ ] After the merge, from `origin/master`: `make audit` for both families on `claude` and workstation, each in its own clone, then a record PR with all four runs, then `make audit-site`. A Beal run takes about 9 hours a machine, so both machines run at once. Confirm V1, V2 and V5, then mark the spec and plan Done.

## Non-goal check

Fresh reviewer, 2026-12-23: 4 CLEAR, 0 CONFLICT, 0 UNCLEAR. No plan revision or amendment was needed.

- **N1** CLEAR: "`scripts/ExportCheck.lean` is a standalone Lean program with its own NDJSON reader"
- **N2** CLEAR: "No change to what C3, C9 to C12 or C15 to C17 check or how they judge (N2)."
- **N3** CLEAR: "Lean 4 (v4.34.1 and v4.36.0, core only), Python 3 standard library, bubblewrap, unittest."
- **N4** CLEAR: "no change to any challenge, `comparator.json`, `forbidden.json`, `lean-toolchain` or Mathlib pin (N3, N4)"
