# C1 Proof-Integrity Gate Implementation Plan

> **Status: DONE** — merged as PR #6 (3ec23e9) on 2026-12-08. V1, V2, V4 and V5 verified (PR #6 Test Plan); V3 ran the stub tests on the Studio only, not the Lean probe suites.

spec: docs/superpowers/specs/2026-12-06-proof-integrity-gate-design.md
scope: PR1

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** One command, `make check-proofs`, that refuses a proof outside the trust base: checker stage-1 structure rules, a Mathlib-cache-aware build, exact per-module kernel replay, and per-module axiom collection.

**Architecture:** `scripts/check-proofs.sh` orchestrates; `scripts/CheckProofs.lean` (run with `lake env lean --run`) does `replay` and `axioms` as two processes per module; `scripts/check_project_readmes.py` stage 1 gains the structure and token rules. The Makefile, pre-push planner and the per-project CI template call the script.

**Tech Stack:** Lean 4.36.0 / Lake 5.0.0, bash, Python 3 (unittest, ruff 0.17.4, pyright 1.1.411), bats.

## Global Constraints

- Every `lake` call strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE`.
- **No `lake` or `make build`/`make test` in the main checkout** (`/home/bruce/git-repos/personal/math-proofs`): ai-config's pilots read its `.lake` read-only. All work happens in `.worktrees/c1-integrity-gate`; probe tests build only in temp copies (N4).
- No `lake check`, no `leanchecker` binary, no bwrap (N1). No comparator (N3). No harness code (N2).
- Allowed axioms: `propext` from `Init.Core`; `Quot.sound` and `Classical.choice` from `Init.Prelude`.
- Shell follows `~/.claude/standards/shell.md`: `#!/usr/bin/env bash`, no `set -e`, `[[ ]]`, `"${VAR}"`, `printf`, functions `|| return 1`.
- `make test` runs about 70 s today; every task's gate stays under the 600 s Bash cap.

## Verification (session level)

- `make test` in the worktree: rc 0, unittest `Ran N tests ... OK`, `make check-proofs: 0 libraries`-style line from `check-proofs` (no library exists yet) — V1.
- `python3 -m unittest tests.test_check_proofs -v`: 11 probe cases run, none skipped — V1; same on the Studio in `zsh -i` — V3.
- V4/V5 on a scratch copy of `/tmp/claude-1000/s/720896979681/scratchpad/lkchk/Q` (Mathlib-importing, built): one-module rc 0 under 60 s; private `decide +native` added → rc 1; two-module import-only root rc 0 with no run above 9 GB (`/usr/bin/time -v`); kernel bypass in the submodule → rc 1.
- Edge cases: import-only root (rc 0), empty library (rc 1, `0 declarations found`), prefix collision (`Probe` vs `Probe.Sub` each replayed once).

---

### Task 1: Stage-1 structure rules (reserved names, globs, orphans, requires)

```yaml-task
id: 1
description: Checker stage 1 refuses reserved library names, wrong globs, orphan .lean files and any requirement other than the pinned mathlib
role: executor
model: sonnet
tdd: required
requirements: [R6, R7, R15]
acceptance:
  - cmd: python3 -m unittest tests.test_check_project_readmes -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/check_project_readmes.py
  - tests/test_check_project_readmes.py
depends_on: []
```

Add to stage 1 (`check_root` / the stage-1 findings path), one finding per line, exact messages:

- Reserved: lib in {`Init`,`Std`,`Lean`,`Lake`,`Mathlib`} → `lakefile.toml: library name <Lib> is reserved`.
- Globs: each `[[lean_lib]]` must have `globs == ["<Lib>.*"]` → `lakefile.toml: library <Lib> must declare globs = ["<Lib>.*"]`.
- Orphans: every `git ls-files '*.lean'` path (run with the four `GIT_*` stripped, like the module's other git calls) outside `tests/fixtures/`, except `scripts/CheckProofs.lean`, must be `<srcDir>/<Lib>.lean` or under `<srcDir>/<Lib>/` → `<path>: .lean file outside every library; it would never be compiled or checked`.
- Requires (R15): exactly one `[[require]]`, `name = "mathlib"`, `scope = "leanprover-community"`, `rev` matching `^[0-9a-f]{40}$` → else `lakefile.toml: only the pinned mathlib requirement is allowed`; every `lake-manifest.json` package other than `mathlib` with `inherited` not `true` → `lake-manifest.json: package <name> is not inherited from mathlib`.

Tests (write each RED first): pass + fail case per rule; reserved `Init`; globs absent and `["<Lib>.+"]`; orphan at repo root and under `docs/`; `tests/fixtures/x.lean` and `scripts/CheckProofs.lean` exempt; requires: `path = "tests/fixtures/helper"`, a second git require, a mathlib fork URL, unpinned `rev = "v4.36.0"`, non-inherited manifest package — each fails; the real root `lakefile.toml`/`lake-manifest.json` pass. Pin the existing `_target_findings` both directions (R6): omitted lib and undeclared name each fail.

**Interfaces:** Produces stage-1 findings consumed by `scripts/check-proofs.sh` (Task 4) via `check_project_readmes.py --root <root> --stage 1`.

### Task 2: Stage-1 forbidden-token rule

```yaml-task
id: 2
description: Checker stage 1 refuses forbidden whole-word tokens, example included, in library .lean files
role: executor
model: sonnet
tdd: required
requirements: [R8]
acceptance:
  - cmd: python3 -m unittest tests.test_check_project_readmes -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/check_project_readmes.py
  - tests/test_check_project_readmes.py
depends_on: [1]
```

In library files (those Task 1's orphan rule accepts; never `tests/fixtures/`), report `<path>:<line>: forbidden token <token>` for whole-word: `example`, `axiom`, `native_decide`, `+native`, `native :=`, `bv_decide`, `bv_check`, `prelude`, `skipKernelTC` (matches inside `debug.skipKernelTC` and `debug.«skipKernelTC»`), `implemented_by`, `extern`, `exact?`, `apply?`, `simp?`, `simp_all?`, `rw?`, `aesop?`; and `unsafe` only when the next word is `def`/`instance`/`abbrev`/`opaque`/`axiom`. Boundaries: a `?` token ends at its `?`; `native :=` matches with one or more spaces before `:=`.

Tests: one positive per token; negatives `@[aesop unsafe 50%]`, `aesop (add unsafe foo)`, `external`, `examples`, `axioms`, `unsafeIO`; the same tokens under `tests/fixtures/` not reported; line numbers correct on a multi-line file. Mutation check before commit: delete the `example` entry, confirm its test goes red, restore.

### Task 3: `scripts/CheckProofs.lean` and the probe fixture

```yaml-task
id: 3
description: Lean program with replay and axioms modes plus the core-only probe fixture project
role: executor
model: sonnet
tdd: required
requirements: [R5, R17]
acceptance:
  - cmd: python3 -m unittest tests.test_check_proofs_lean -v
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/CheckProofs.lean
  - tests/fixtures/integrity-probes/lakefile.toml
  - tests/fixtures/integrity-probes/lake-manifest.json
  - tests/fixtures/integrity-probes/lean-toolchain
  - tests/fixtures/integrity-probes/probe/Probe.lean
  - tests/test_check_proofs_lean.py
depends_on: []
```

`CheckProofs.lean`, run as `lean --run scripts/CheckProofs.lean <replay|axioms> <Module>`; `unsafe def main` with `initSearchPath (← findSysroot)`:

- `replay`: exact copy of `replayFromImports` from `~/.elan/toolchains/leanprover--lean4---v4.36.0/src/lean/LeanChecker.lean` (lines 17-39: read `.olean` + server + private parts, `importModulesCore mod.imports`, `finalizeImport`, `env.toKernelEnv.replay` the last part's constants, `env.freeRegions`). No prefix lookup. Print `replayed <Module>`; on exception print the kernel message to stderr, exit 1.
- `axioms`: `importModules #[{module}] {}` (default `loadExts := false`); vendor the private `CollectAxioms` walk from `src/lean/Lean/Util/CollectAxioms.lean` (state, `collect`, `runM`; keep its exhaustive `ConstantInfo` match; lookup of pre-computed axioms always `none`) and run it under one state over every name in the module's `moduleData.constNames` (no skip). For each axiom: allowed iff name ∈ {`propext`,`Classical.choice`,`Quot.sound`} **and** `env.getModuleIdxFor?` names `Init.Core` (propext) / `Init.Prelude` (the other two). Print `<decl>: axiom <name> not permitted` per offence, then `declarations <Module> <count>`; exit 1 on any offence, 0 otherwise (0 declarations is not an offence).

Fixture: `lakefile.toml` (`name = "probe"`, `defaultTargets = ["Probe"]`, `[[lean_lib]] name = "Probe"`, `srcDir = "probe"`, `globs = ["Probe.*"]`), `lean-toolchain` copied from root, `lake-manifest.json` from `lake update` in a temp copy (no packages), `probe/Probe.lean` = `theorem good : 1 + 1 = 2 := rfl`.

`tests/test_check_proofs_lean.py` (skip with reason when `lake` is absent and `CI` unset; fail when `CI` set): per case, copy fixture to a temp dir, write case files, `lake build` there (GIT_* stripped), run each mode directly. Cases: clean (replay rc 0 `replayed Probe`; axioms rc 0 `declarations Probe 1`), axiom used, native, kernel bypass (replay rc 1 `(kernel) declaration type mismatch`; build rc 0 shown), prelude shadow, module private axiom/native, empty (axioms rc 0 count 0), prefix (`Probe` root + `Probe.Sub`: `replay Probe` prints only `replayed Probe`). Run cases in parallel (`concurrent.futures`).

`syntax` mode (R17, added in Phase 2): parse the module's source with Lean's own frontend after importing its imports (in-file `macro`/`syntax` honoured), and print `<path>:<line>: forbidden command <what>` for `example`, `axiom`, the `unsafe` modifier, a `prelude` header and `set_option debug.skipKernelTC`; exit 1 on any finding or parse error. Tests add `example_cmd`, `unsafe_decl` and `local_syntax` cases.

**Interfaces:** Produces the CLI above and its output lines, consumed by Task 4.

### Task 4: `scripts/check-proofs.sh`, `make check-proofs`, probe suite

```yaml-task
id: 4
description: Gate script orchestrating stage 1, build, per-module replay and axioms; Makefile target; the 11 R12 probes
role: executor
model: sonnet
tdd: required
requirements: [R1, R2, R3, R4, R9, R12]
acceptance:
  - cmd: python3 -m unittest tests.test_check_proofs -v
    exit_code: 0
  - cmd: make test
    exit_code: 0
    stdout_match: 'check-proofs: 0 libraries; nothing to check'
max_retries: 3
files_touched:
  - scripts/check-proofs.sh
  - Makefile
  - tests/test_check_proofs.py
  - tests/test_make_build.py
depends_on: [1, 2, 3]
```

`scripts/check-proofs.sh [--no-stage1] <root> [<Lib>]`, steps in spec §1: (1) unless `--no-stage1`, `python3 -I <dir>/check_project_readmes.py --root <root> --stage 1`, stop on non-zero before any `lake`; (2) `--list-libs` (filter to `<Lib>`); none → `check-proofs: 0 libraries; nothing to check`, exit 0; (3) no `lake` → `check-proofs: lake not found; install elan`, exit 1; `--manifest-has-mathlib` rc 0 → `lake exe cache get`; then `lake build --wfail <Lib>...`; (4) modules from `git -C <root> ls-files` (`<srcDir>/<Lib>.lean`, `.lean` under `<srcDir>/<Lib>/`); (5) per module sequentially `lake env lean --run <dir>/CheckProofs.lean replay <M>` then `... axioms <M>`, failure → `check-proofs: <M> <mode> failed`, exit 1; (6) sum `declarations` counts, 0 → `check-proofs: 0 declarations found in <Lib>; refusing to pass`, exit 1; (7) success line `check-proofs: <N> modules replayed, <D> declarations, axioms within {propext, Classical.choice, Quot.sound}`. All lake/git via `env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE`.

Makefile: `check-proofs:` recipe `$(NOGIT) bash scripts/check-proofs.sh . $(LIB)`; add to `.PHONY`; `test: lint test-hooks test-python build check-proofs`. Update any test pinning the `test:` prerequisites (`grep -rn 'test-python build' tests/`).

`tests/test_check_proofs.py`: the 11 R12 cases on temp copies (`git init -q`, `git add -A`, `--no-stage1`), each asserting rc and its layer's text (table in spec §7, incl. ``declaration uses `sorry` ``, `(kernel) declaration type mismatch`, `0 declarations found`, one `replayed Probe` + one `replayed Probe.Sub` for clean). Stub tests (no lake needed): stage-1 runs first and blocks lake (stub checker exits 1, stub lake records argv → never called); 0 libraries → no lake call; lake absent → message rc 1. Same skip/CI rule as Task 3.

### Task 5: Pre-push action and CI template

```yaml-task
id: 5
description: Planner emits check-proofs on proof paths; pre-push runs it (skip without lake); project.yml runs it with gate paths
role: executor
model: sonnet
tdd: required
requirements: [R10, R11]
acceptance:
  - cmd: python3 -m unittest tests.test_pre_push_plan tests.test_render_project_files tests.test_workflows -q
    exit_code: 0
  - cmd: python3 scripts/render_project_files.py
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/pre_push_plan.py
  - scripts/pre-push
  - scripts/templates/project.yml
  - tests/test_pre_push_plan.py
  - tests/test_render_project_files.py
depends_on: [4]
```

Planner: `check-proofs` after every `stage2`, before `lint`, when paths include a `.lean` file, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `scripts/check-proofs.sh` or `scripts/CheckProofs.lean`. Update every expected-action list in `tests/test_pre_push_plan.py` whose paths now trigger it. `scripts/pre-push`: `check-proofs)` arm; without `lake` print `pre-push: check-proofs skipped: lake not found; CI enforces it` and continue; else `nogit make check-proofs </dev/null || return 1`. Template: step `Check proof integrity` running `make check-proofs LIB=@LIB@` after `make build LIB=@LIB@`; `paths` add `scripts/check-proofs.sh`, `scripts/CheckProofs.lean`, `tests/fixtures/integrity-probes/**`; update `tests/test_render_project_files.py` expectations. No rendered project file exists yet; the renderer must report no drift.

### Task 6: ADR-0004, CLAUDE.md, README, Backlog

```yaml-task
id: 6
description: Record the gate decision and update repo docs (docs-only, no behaviour change)
role: executor
model: sonnet
tdd: not-applicable
requirements: [R13, R14, R16]
acceptance:
  - cmd: python3 scripts/check_project_readmes.py --stage 1
    exit_code: 0
  - cmd: python3 scripts/claude_md_budget.py HEAD
    exit_code: 0
  - cmd: 'grep -q "make check-proofs" CLAUDE.md'
    exit_code: 0
  - cmd: 'grep -q "ADR-0004" docs/adr/README.md'
    exit_code: 0
max_retries: 2
files_touched:
  - docs/adr/0004-proof-integrity-gate.md
  - docs/adr/README.md
  - CLAUDE.md
  - README.md
  - docs/superpowers/README.md
depends_on: [5]
```

ADR-0004 (Context/Decision/Consequences/Related): module replay plus axiom collection; `lake check` rejected (3253 s and 10.4 GB on `import Mathlib`, Linux only, reuses a host build); `leanchecker` binary rejected (prefix matching, rc 139); trust model (trusted authors, build-time code unsandboxed, harness owns sandboxing, gate-file PRs need operator review, `--no-stage1` is an instruction not a check); Mathlib-only requirement. CLAUDE.md: Quick Reference `make check-proofs`; Rigor rules name the gate and its three stage-1 rule groups, drop the proof-integrity half of "no proof merges before it exists" (keep statement fidelity), and require sanity checks and counterexamples as named `theorem`s (`example` is forbidden in library files) in Rigor rules and DoD; Pre-push lists the `check-proofs` action; Layout lists the two scripts and the fixture. README Quick Reference + ADR list. Backlog: remove the P1 proof-integrity row; edit the statement-fidelity row's "sanity `example`s" to "sanity theorems". The orchestrator runs `make test` after this task.

## Non-goal check

Fresh reviewer, 2026-12-06: CLEAR 5, CONFLICT 0, UNCLEAR 0. No revision needed.

- N1 CLEAR: Task 3 vendors `replayFromImports` source; it never runs the `leanchecker` binary.
- N2 CLEAR.
- N3 CLEAR.
- N4 CLEAR: probe tests build in temp copies; Task 4's `make test` runs in the worktree, not the main checkout.
- N5 CLEAR: no auto-merge job is added; Task 5 only extends the template's `paths`.

## Phase 2 scope changes

- **Task 1:** R15 amended twice during review (manifest mathlib pin, then a full manifest allow-list); fixed in three review rounds.
- **Task 2:** after three review rounds found 2, 3 and 4 bypasses of a comment/string-blanking lexer (premise "a context-free lexer can tell Lean code from strings" refuted on Lean 4.36.0 with in-file `macro ... noWs`), the operator moved the `example`/`axiom`/`unsafe`/`prelude` ban to Lean's parser (R17, Task 3 `syntax` mode). Task 2 is reduced to a raw-text pre-filter (amended R8) with no blanking.
- **Task 3:** gains the `syntax` mode (R17). Task 4 runs three processes per module (amended R4) and the R12 probes gain `example_cmd`, `unsafe_decl` and `local_syntax`.

