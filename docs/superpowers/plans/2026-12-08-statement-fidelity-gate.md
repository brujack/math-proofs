# C2 Statement-Fidelity Gate Implementation Plan

> **Status: DONE** — merged as PR #7 (6ea6ab5) on 2026-12-08. The first CI run OOM-killed the Lean probe suites (76 concurrent `lean`); fixed in the same PR by `tests/lean_pool.py`.

spec: docs/superpowers/specs/2026-12-07-statement-fidelity-gate-design.md
scope: PR1

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** `make fidelity` proves each project proves exactly its operator-reviewed challenge statement, using `lake comparator` in `bwrap`, before any build of solution code.

**Architecture:** Stage 1 of `scripts/check_project_readmes.py` gains challenge-library, `comparator.json` and lakefile-key rules and a `--list-challenge-libs` listing; `scripts/CheckProofs.lean` gains a `challenge` mode (R17); a new `scripts/fidelity.sh <root> [<Lib>]` runs cache get, challenge build, the `challenge` mode, the artifact and `git diff` guards and `lake comparator`; `make test`, pre-push and CI run it before any project build.

**Tech Stack:** Lean 4.36.0 / Lake 5.0.0 (`lake comparator`), bubblewrap, bash, Python 3 (unittest, ruff 0.17.4, pyright 1.1.411), bats.

## Global Constraints

- Every `lake` and `git` call in a script strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE`.
- No test runs `lake` in the main checkout or writes under its `.lake`; Lean tests run on temp copies (N7). All work is in `.worktrees/c2-fidelity-gate` on branch `feat/c2-fidelity-gate`.
- Never `--inadvisably-no-sandbox` (N6); no `--paranoid`, no `external_kernels` (N2).
- Permitted axioms, exactly and in this order: `["propext", "Quot.sound", "Classical.choice"]`.
- A challenge declares no definition, instance, notation or macro (N9); no lean_worker change (N1); no edit to ai-config's `lean.md` (N8).
- Shell follows `~/.claude/standards/shell.md`: `#!/usr/bin/env bash`, no `set -e`, `[[ ]]`, `"${VAR}"`, `printf`, functions `|| return 1`.
- `make test` runs about 70 s today; every task gate stays under the 600 s Bash cap.
- Comparator messages to assert, verbatim from the pin: `Challenge and solution theorem statement do not match`, `Const does not match between challenge and target`, `Illegal axiom detected`, `Constant <name> not found in environment`, `error: build failed`, `Lean default kernel accepts the solution`, `read-only file system`.

## Verification (session level)

- `make test` in the worktree: rc 0, `Ran N tests ... OK` with no skips, and `fidelity: 0 libraries; nothing to compare` (no project exists yet) (V1).
- `python3 -m unittest tests.test_fidelity -v`: every R14 case runs, none skipped (V1); the same in `scripts.yml` on the PR with `Lean default kernel accepts the solution` in the log (V2).
- V3 on the Studio: `scripts/fidelity.sh` on a fixture copy prints `fidelity: skipped, bwrap not found (install bubblewrap; Linux only)`, rc 0.
- V4 on `claude`: `scripts/fidelity.sh` on a scratch Mathlib project with the `MeasureTheory.integral_add` headline, rc 0; record time and peak RSS against 53.38 s / 386,272 KB.
- Edge cases: a faithful `match` headline and a faithful `_proof_1` headline pass; a solution that rewrites the challenge fails `read-only file system`.

---

### Task 1: Challenge libraries and listings in stage 1

```yaml-task
id: 1
description: Stage 1 learns challenge libraries (R1, R2) and --list-libs/--list-challenge-libs split project and challenge libraries (R6)
role: executor
model: sonnet
tdd: required
requirements: [R1, R2, R6, R18]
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

A challenge library is a `[[lean_lib]]` whose name ends in `Challenge` and whose stem is a project library. Add, with exact R1/R2 messages: missing `<Lib>Challenge` for a project lib; wrong `srcDir` (must be `<project>/challenge`) or any `globs` key; a `*Challenge` lib with no project lib of the stem; `defaultTargets` naming a challenge lib. Exempt challenge libs from the kebab-case `srcDir` rule (`_valid_lib`/`check_project_list`), the `globs` rule, the module-directory rule (`_module_dir_findings`) and the `defaultTargets`-must-list rule. `--list-libs` prints project libs only; new `--list-challenge-libs` prints challenge lib names, one per line (mutually exclusive with the other modes).

Tests (RED first): each R1/R2 message fires and its fixed form passes; a valid project plus challenge passes all of stage 1 (no srcDir, globs or module-dir finding); `--list-libs` omits and `--list-challenge-libs` prints `FooChallenge`; the real root lakefile still passes. Mutation before commit: drop the srcDir exemption, confirm a test goes red, restore.

**Interfaces:** Produces `--list-challenge-libs` for Task 4 and Task 5; `--list-libs` unchanged in form.

### Task 2: Challenge file, comparator.json and lakefile keys in stage 1

```yaml-task
id: 2
description: Stage 1 checks challenge imports (R3), comparator.json shape (R4) and the lakefile key allow-list (R5)
role: executor
model: sonnet
tdd: required
requirements: [R3, R4, R5]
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

R3: `<project>/challenge/<Lib>Challenge.lean: missing` when untracked; each header import (reuse `_header_imports`, every module-system form) whose first component, guillemets removed, is not `Init`, `Std`, `Lean` or `Mathlib` gives `<path>:<line>: challenge imports <Module>; only Init, Std, Lean and Mathlib may be imported`, where `<line>` is the line in the unmodified file (do not count after comment stripping). Existing token, plain-identifier and orphan rules apply to challenge files unchanged. R4: the exact shape and messages of the spec (`<reason>` names the key and the expected value; `missing` for no file). R5: top-level keys only `name`, `defaultTargets`, `leanOptions`, `require`, `lean_lib`; `[[lean_lib]]` keys only `name`, `srcDir`, `globs`, `leanOptions`; exact messages.

Tests (RED first): each import form allowed/refused, including `«Mathlib.Foo»`-style guillemets and `public meta import`; a multi-line docstring before an import keeps the right line number; every R4 key wrong in turn (extra `external_kernels`, `definition_names: ["x"]`, axioms reordered, duplicate theorem names, empty list); top-level `srcDir` and a lib `roots` key refused; the repo's own lakefile and both fixture lakefiles pass.

**Interfaces:** Stage-1 findings consumed by `scripts/fidelity.sh` callers through `check_project_readmes.py --stage 1`.

### Task 3: `challenge` mode in `scripts/CheckProofs.lean`

```yaml-task
id: 3
description: CheckProofs.lean gains the R17 challenge mode (command allow-list, constant allow-list, theorem_names equality)
role: executor
model: sonnet
tdd: required
requirements: [R17]
acceptance:
  - cmd: python3 -m unittest tests.test_check_proofs_lean -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/CheckProofs.lean
  - tests/test_check_proofs_lean.py
depends_on: []
```

Add mode `challenge`: `--root <dir> --src <dir> challenge <Mod> <name>...`, bound by `requireInProject`, exempt from the "only `syntax` takes options" rule; update `usage` and the mode list. Parse the source as `syntax` mode does and refuse any command other than the module header, `/-! … -/`, a `theorem` with its doc comment and no attributes, `namespace`, `section`, `end`, `open` without `in`, with `check-proofs: <path>:<line>: <kind> command is not allowed in a challenge`. Load the module so private constants are visible; take constants whose module is `<Mod>`; then in order: private → `check-proofs: <name> is private`; skip compiler-generated constants under a given theorem's prefix (a `_`-prefixed component below it, or a matcher via `Lean.Meta.isMatcherCore`); remaining theorem not given → `... is a theorem but not in theorem_names`; given name not declared → `... is in theorem_names but not declared`; any other constant → `... is a <kind>, not a theorem`; else print `challenge <Mod> <n> theorems`, rc 0.

Tests (extend the `Check` cases; RED first): faithful headline rc 0; `match` headline (`<h>.match_1`) and a `Fin.mk … (by omega)` plus `[n]'(by simp; omega)` headline (`<h>._proof_1`) rc 0; `def`, `_hidden` theorem not given, `private theorem`, `macro_rules`, `attribute [instance]`, `set_option`, `open Nat in theorem`, a theorem with `@[simp]` each rc 1 with its exact line; a given name not declared rc 1.

**Interfaces:** Produces the `challenge` mode consumed by Task 5.

### Task 4: C1 inventory and build selection skip challenges

```yaml-task
id: 4
description: check-proofs.sh accepts only the root challenge .olean (R7) and make build/check-proofs refuse a challenge LIB (R6)
role: executor
model: sonnet
tdd: required
requirements: [R6, R7]
acceptance:
  - cmd: python3 -m unittest tests.test_check_proofs tests.test_make_build -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/check-proofs.sh
  - Makefile
  - tests/test_check_proofs.py
  - tests/test_make_build.py
  - tests/fixtures/integrity-probes/lakefile.toml
depends_on: [1]
```

`check_built_inventory` accepts exactly `<root>/.lake/build/lib/lean/<Lib>Challenge.olean` for each lib `--list-challenge-libs` prints whose `<srcDir>/<Lib>Challenge.lean` is tracked, never checks it, and still fails any other untracked `.olean` (including under `<Lib>Challenge/`). `scripts/check-proofs.sh <root> <Lib>Challenge` and `make build LIB=<Lib>Challenge` exit 1 with `<script>: <Lib>Challenge is not a project library`. If the integrity-probes fixture needs a challenge lib for these probes, add it to its lakefile only.

Tests (RED first): a probe with a built challenge `.olean` passes the inventory; an extra `FooChallenge/X.olean` fails; both `LIB=<Lib>Challenge` refusals; `make build` with `LIB=` empty never builds the challenge (assert no `FooChallenge.olean` after the build).

**Interfaces:** None new.

### Task 5: `scripts/fidelity.sh`, `make fidelity`, the fixture

```yaml-task
id: 5
description: scripts/fidelity.sh and make fidelity run the guarded comparator per project (R8, R9, R10) with the R14 fixture suite
role: executor
model: sonnet
tdd: required
requirements: [R8, R9, R10, R14]
acceptance:
  - cmd: python3 -m unittest tests.test_fidelity -v
    exit_code: 0
    stderr_match: 'OK'
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/fidelity.sh
  - Makefile
  - tests/test_fidelity.py
  - tests/fixtures/fidelity-probes/lakefile.toml
  - tests/fixtures/fidelity-probes/lake-manifest.json
  - tests/fixtures/fidelity-probes/lean-toolchain
  - tests/fixtures/fidelity-probes/comparator.json
  - tests/fixtures/fidelity-probes/probe/Probe.lean
  - tests/fixtures/fidelity-probes/probe/challenge/ProbeChallenge.lean
depends_on: [1, 2, 3, 8]
```

`scripts/fidelity.sh <root> [<Lib>]` in R8/R9 order and with their exact messages: R9 `lake` then `bwrap` (`$COMPARATOR_BWRAP` if set and executable, else `bwrap` on `PATH`) with the `CI` rule; refuse `<root>/lakefile.lean`; per project from `--list-libs`: cache get if `--manifest-has-mathlib`; delete challenge artifacts (`.lake/build/lib/lean/` and `.lake/build/ir/` files named `<Lib>Challenge.*` and their `<Lib>Challenge/` subtrees); `lake build <Lib>Challenge`; `lake env lean --run scripts/CheckProofs.lean --root <root> --src <srcDir> challenge <Lib>Challenge <theorem_names…>` (names read from `comparator.json` with `python3 -I -c`); delete the artifacts again; `git -C <root> diff --quiet HEAD --` on the five reviewed paths, printing each changed path; `lake comparator --config <project>/comparator.json` from `<root>`, mapped per R8 with the last 40 lines. Makefile: `fidelity:` runs `$(NOGIT) bash scripts/fidelity.sh . $(LIB)`; `test: lint test-hooks test-python fidelity build check-proofs`; add `.NOTPARALLEL:`.

Fixture: core-only project `Probe`, srcDir `probe`, globs `["Probe.*"]`, plus `probe/Probe/Basic.lean` if the module-dir rule needs it (add it to `files_touched` then); challenge headline `theorem Probe.add_comm' (a b : Nat) : a + b = b + a := sorry`. `tests/test_fidelity.py` copies it per case, `git init` and commits, edits, runs the script, and asserts every R14 case with its exact lines. Under `CI=true` a missing `lake`/`bwrap` fails the test, otherwise skips. The forged-olean case: build the faithful challenge, replace only its `.olean` with one built from a weakened copy (keep `.trace`, `.hash`), solution proves the same weakening; expect `comparator refused` and `statement do not match`.

**Interfaces:** Consumes Task 1 listings, Task 3 `challenge` mode. Produces `make fidelity` for Task 6.

### Task 6: Pre-push and CI wiring

```yaml-task
id: 6
description: Pre-push fidelity actions (R11), project template (R12) and scripts.yml bubblewrap (R13)
role: executor
model: sonnet
tdd: required
requirements: [R11, R12, R13]
acceptance:
  - cmd: python3 -m unittest tests.test_pre_push_plan tests.test_workflows tests.test_render_project_files -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/pre_push_plan.py
  - scripts/pre-push
  - scripts/templates/project.yml
  - .github/workflows/scripts.yml
  - tests/test_pre_push_plan.py
  - tests/test_workflows.py
  - tests/test_render_project_files.py
depends_on: [5]
```

Planner: `fidelity <project>` actions, sorted, after `stage1`, before every `stage2` and `check-proofs`; per project on a changed `.lean` or `comparator.json` under it; all projects on `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `scripts/fidelity.sh`, `scripts/CheckProofs.lean`, `scripts/check_project_readmes.py`; a changed `comparator.json` also triggers `stage1`. Hook runs `make fidelity LIB=<Lib> </dev/null`; an unknown action still fails. Template: `sudo apt-get install -y bubblewrap`, then `make fidelity LIB=@LIB@` with `CI=true` before `make build LIB=@LIB@`; `paths` add `scripts/fidelity.sh` and `tests/fixtures/fidelity-probes/**`. `scripts.yml`: the same apt step before `make test-python`. Re-render (no project workflow exists; drift check must stay clean).

Tests (RED first): planner ordering and each trigger; the hook's action dispatch; template and `scripts.yml` contents.

**Interfaces:** None new.

### Task 7: ADR-0005, CLAUDE.md, Backlog

```yaml-task
id: 7
description: Document the gate (docs-only, no code path, so tdd not applicable) per R15 and R16
role: executor
model: sonnet
tdd: not-applicable
requirements: [R15, R16]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: python3 scripts/claude_md_budget.py CLAUDE.md
    exit_code: 0
  - cmd: 'grep -q "make fidelity" CLAUDE.md'
    exit_code: 0
  - cmd: 'test -f docs/adr/0005-statement-fidelity-gate.md'
    exit_code: 0
max_retries: 3
files_touched:
  - CLAUDE.md
  - docs/adr/0005-statement-fidelity-gate.md
  - docs/adr/README.md
  - docs/superpowers/README.md
depends_on: [6]
```

CLAUDE.md per R15 (replace the merge-block sentence; challenge rule; sign-off; never edit a challenge to pass; converse; verbatim statements, binder renames allowed; `make fidelity` before `make build`; DoD `make fidelity passes`; Layout, Quick Reference, Pre-push, CI). ADR-0005 per R16 (decisions 1-6, rejected alternatives, trust model, accepted Mathlib-tampering risk), indexed. Backlog: remove "statement-fidelity gate" and "statement-equivalence rule (C)"; add "challenge definitions module" (P2), "comparator external kernels" (P3), "C1 lakefile.lean" (P2), "auto-merge job inputs" (P2), "C1 package srcDir" (P2), and mark the C2 plan row In Progress.

The orchestrator runs `make test` once after this task.

### Task 8: `challenge` mode checks what ran and reads imports from Lean

```yaml-task
id: 8
description: Challenge mode refuses code-running elaborators found in the info trees, parses before elaborating, and checks imports from Lean's header (R19)
role: executor
model: sonnet
tdd: required
requirements: [R19]
acceptance:
  - cmd: python3 -m unittest tests.test_check_proofs_lean -q
    exit_code: 0
  - cmd: make test
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/CheckProofs.lean
  - tests/test_check_proofs_lean.py
depends_on: [3]
```

Added by re-plan (2026-12-08) after Task 3's verification: an imported macro expanding to `run_tac` passed the pre-expansion syntax walk. Implement R19: parse every command against the header environment and run the existing syntax walk before elaborating anything; after elaboration walk each command's info trees (`InfoTree`, `TacticInfo`/`TermInfo`/`CommandInfo` `elaborator` field) and refuse any node elaborated by a code-running elaborator, the elaborator names derived by probing and kept in one commented constant; read the imports from Lean's parsed header and refuse a non-`Init`/`Std`/`Lean`/`Mathlib` root.

Tests (RED first): an imported macro wrapping `run_tac` (a core-only `Probe/Lib.lean` module defining `macro "sneak " e:doSeq : tactic => `(tactic| run_tac $e)`, used as `by sneak ...` in the challenge) refused with the R19 line; the existing faithful, match, `_proof_1`, section and protected cases still pass; a challenge importing `Probe.Lib` refused by the header import check; code in a refused command does not run (a `#eval` that writes a file leaves no file).

**Interfaces:** Consumes Task 3's `challenge` mode. Produces the same mode, stricter, for Task 5.

## Non-goal check

Fresh reviewer, 2026-12-08: CLEAR 9, CONFLICT 0, UNCLEAR 0. No revision needed. Notes: Task 2's `external_kernels` case only tests that the key is refused (N2); the "auto-merge job inputs" row builds no job (N5); Task 4's build test runs on a temp copy per the global constraint (N7); Task 3's `def` and `macro_rules` appear only as refused cases (N9).
