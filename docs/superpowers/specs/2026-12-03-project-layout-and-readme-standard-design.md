# math-proofs project layout and README standard (sub-project A)

**Date:** 2026-12-03
**Status:** Draft

## Context

math-proofs is the Lean 4 + Mathlib sibling of `math`, and the operator's requirement is that it look like `math` structurally, with the same README structure and the same rigor. The bootstrap scaffold (commit 203a947, unpushed) is a generic single-library repo: one root `MathProofs.lean`, one `ci.yml`, a root README with no project tables, no README checker and no CLAUDE.md budget. None of math's structure is present.

Parity is split into four sub-projects, each with its own spec, plan and PR, in this order (operator decision, 2026-12-03):

- **A (this spec):** project layout, CI for projects and for the repo's own scripts, the README standard and its checker, the CLAUDE.md byte budget.
- **B:** harness parity: hook tests, ci-gate and required checks, workflow-policy tests, actionlint, pr-title-lint, bash coverage, CHANGELOG.
- **C:** Lean rigor: the axiom allow-list gate and the statement-fidelity conventions.
- **D:** the first proof (Euclid). No proof merges before C.

## Decisions taken in brainstorming

1. **One project is one headline theorem** (`euclid/`, `fermat-little/`), mirroring math's one program per directory. The root README groups projects by topic.
2. **Project READMEs have eight sections**, math's nine adapted for proofs: Usage is dropped (a proof has no CLI), Performance becomes Axioms, Correctness becomes Statement fidelity.
3. **The checker asks Lean to resolve math-to-Lean cells**, not a text scan.
4. **Each project gets its own CI workflow**, rendered from one template, as in math (ADR-0006 there).

## Design

### 1. Layout

- A **project directory** is a top-level directory whose name is kebab-case (lowercase letters, digits and single hyphens) and that holds `<Lib>.lean`, where `<Lib>` is the directory name in UpperCamelCase: each hyphen-separated part capitalised, hyphens removed (`fermat-little/` holds `FermatLittle.lean`).
- `lakefile.toml` declares one `[[lean_lib]]` per project with `name = "<Lib>"` and `srcDir = "<project>"`. Supporting modules sit in `<project>/<Lib>/`.
- Each project directory holds `README.md` and `CLAUDE.md`.
- The root `MathProofs.lean` and its `[[lean_lib]]` are removed. `defaultTargets` lists every project library.
- **The `[[lean_lib]]` entries are the only project list.** The checker derives the list from them and fails when a project directory, README, CLAUDE.md, workflow or root README row disagrees.
- **A project imports only Mathlib, Lean core and its own modules.** An `import` of another project's module would let an edit to one project break another whose workflow never runs (section 2). The checker reads each `.lean` file's `import` header lines and fails on one naming another project's library.

### 2. CI

- `scripts/templates/project.yml` holds one workflow with two placeholders: `@PROJECT@` (the directory) and `@LIB@` (the library).
- `scripts/render_project_files.py --write` renders `.github/workflows/<project>.yml` for every project. Without `--write` it prints any project whose rendered file differs from the committed one and exits 1.
- Each project workflow runs on `pull_request` to `master` only, path-filtered to `<project>/**`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `scripts/templates/project.yml` and its own workflow file. It has one `test` job: install the pinned, checksum-verified elan, then run `make build LIB=<Lib>`.
- **A root workflow, `.github/workflows/scripts.yml`** (math's counterpart), runs on `pull_request` to `master`, path-filtered to `scripts/**`, `tests/**`, `**/README.md`, `**/*.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `requirements-dev.txt` and its own file. Its `test` job installs the pinned elan and the pinned Python tools, then runs `make test-python`. This is where the checker's fixture tests, the render drift test and the budget test run in CI.
- `ci.yml` keeps lint and secret-scan; its `test` job is removed.
- **`ci.yml`'s `auto-merge` job is removed in A.** A job cannot `needs:` a job in another workflow file, and the repo has no required status checks until B adds ci-gate, so an auto-merge would land a PR whose project build failed. Between A and B the operator merges by hand. B restores auto-merge behind ci-gate, as in math.

### 3. Build

`make build` derives the library list from `lakefile.toml`:

- With zero libraries it prints `make build: 0 libraries; nothing to build` and exits 0, running neither `lake exe cache get` nor `lake build`. (Measured: with no `[[lean_lib]]`, `lake build --wfail` exits 1 on Lake's no-targets warning, and `lake exe cache get` still fetches 7.4 GB.)
- With one or more libraries it requires `lake` (exit 1 with `build: lake not found; install elan` otherwise), runs `lake exe cache get`, then `lake build --wfail <Lib>` for `LIB=<Lib>`, or `lake build --wfail` over every library without `LIB`.

### 4. READMEs

A project README has, before its first `##`, the H1 (the directory name), the project's CI badge (`badge.svg?event=pull_request` of `<project>.yml`), a one-paragraph summary and a link to `../README.md`. Its `##` headings are exactly, in order:

1. `## What it proves`: the theorem in mathematical notation, and the Lean statement in a `lean` code block.
2. `## Quick start`: the build command (`lake build <Lib>`) and the expected `#print axioms` output.
3. `## The mathematics`: the paper proof. It contains a `### What it rests on` heading listing each Mathlib result the proof cites.
4. `## The proof in Lean`: how the formal proof is organised. It contains a `### From math to Lean` table.
5. `## Axioms`: the exact `#print axioms` output for the headline theorem.
6. `## Statement fidelity`: the sanity examples, the counterexample for each hypothesis, and the Mathlib statement match where Mathlib has the result.
7. `## Build and test`
8. `## References`

The `### From math to Lean` table has columns `Step | Mathematics | Lean`. A `Lean` cell is `—` or `` `<path>:<Name>` ``, where `<path>` is a `.lean` file relative to the project directory and `<Name>` a fully qualified declaration name. The cell's module is `<path>` with `.lean` removed and `/` replaced by `.`.

The root README's `##` headings are, in order: `## Projects`, `## Quick Reference`, `## Development Setup`, `## Architectural Decisions`, `## License`. `## Projects` holds one `###` heading per topic, each with a table `Project | Theorem | CI`, one row per project, the project cell linking `<project>/README.md`.

### 5. Checker

`scripts/check_project_readmes.py` (Python stdlib only) is ported from math's checker of the same name and runs in two stages.

**Stage 1, structural (never needs lake).** Math's structural checks adapted to the headings above: the fixed `##` headings and their order, the required `###` headings, the badge before the first `##`, relative links that resolve inside the repository, a References entry carrying an OEIS A-number, a DOI, an arXiv id or an ISBN, the project list (section 1), the cross-project import rule, and that each cell's `<path>` exists.

**Stage 2, cell resolution (runs only when at least one non-`—` cell exists).** The checker writes `.lake/readme-check/Check.lean`: `import Lean`, `set_option autoImplicit false`, one `import` per cited module, a generated `expectModule` command, and one `#eval expectModule` line per cell. `expectModule` looks the declaration up with `Environment.getModuleIdxFor?` and throws `cell <Module>:<Name>: declared in <actual>` or `cell <Module>:<Name>: unknown declaration`. The checker runs `lake env lean .lake/readme-check/Check.lean` and maps each error line, by line number, to the README cell that produced it. Resolution is Lean's alone; the checker never parses Lean declarations.

- An error mapped to a cell fails with `<project>/README.md: From math to Lean cell <path>:<Name> does not resolve: <Lean's message>`.
- **Any non-zero exit of `lake env lean`, or any error line mapping to no cell (an import that fails, a module that does not build), fails with `check_project_readmes: cell resolution failed: <Lean's first error line>`.** Stage 2 never passes on a non-zero exit.
- Stage 2 needs the cited libraries built; the checker runs `make build LIB=<Lib>` for each library with cells before resolving.

**Exit codes:** 0 clean; 1 findings; 2 a usage error, or `lake` not on PATH **when stage 2 has cells to resolve** (`check_project_readmes: lake not found; cells cannot be resolved`). With no cells, a missing `lake` is not an error. The checker prints `<n> projects checked, <m> cells resolved` on success.

### 6. Tests

- `tests/test_check_project_readmes.py` runs the checker against fixture trees built in a temporary directory. It covers each structural rule with a passing and a failing case, the project-list mismatches (missing README, missing CLAUDE.md, missing workflow, stray project directory, extra root row), the naming rule, and a cross-project import.
- **A one-project fixture tree must report `1 projects checked`.** A lakefile parser that returned no libraries would report 0 and fail this case, which the zero-project real tree cannot detect.
- Stage 2 uses a committed fixture Lake project, `tests/fixtures/lean-probe/`, depending on core Lean only (no Mathlib), with modules `Probe.A` (an ordinary and a `protected` theorem), `Probe.B` (importing `Probe.A`) and `Probe.Broken` (a module that fails to compile, outside the library's default build). `setUpClass` runs `lake build` inside the fixture. Cases: a resolving cell (pass); a missing name (fail, message names the cell); a cell naming a real declaration under the wrong module (fail, `declared in`); a missing path (fail, stage 1); a cell citing `Probe.Broken` (fail, `cell resolution failed`); `lake` absent from PATH with cells (exit 2); `lake` absent with no cells (exit 0).
- `tests/test_project_readmes.py` runs the checker over the real tree, one subtest per project, and prints the checker's count line. After A it reports `0 projects checked, 0 cells resolved`.
- `tests/test_render_project_files.py` renders into a temporary directory and fails on any difference from the committed workflows, using a fixture lakefile with two libraries.
- `tests/test_make_build.py` runs `make build` against a fixture lakefile with zero libraries and asserts exit 0, the `0 libraries` line, and that `lake` is never invoked (a `lake` stub on PATH that fails if called).
- Root Python is linted with ruff and type-checked with pyright, pinned in `requirements-dev.txt` at math's pins (`ruff==0.17.4`, `pyright==1.1.411`). `make test-python` runs `python3 -m unittest discover -s tests`.

### 7. CLAUDE.md byte budget

`scripts/claude_md_budget.py` and its test are ported from math. The root CLAUDE.md is capped at 30,000 bytes. `scripts/pre-push` refuses a pushed commit that takes the root CLAUDE.md past the cap.

### 8. Pre-push

The scaffold's pre-push runs `make test` on every push. A replaces that trigger. When a pushed range touches a `README.md`, a `.lean` file, `docs/`, `lakefile.toml` or `LICENSE`, the hook runs `python3 -m unittest tests.test_project_readmes`; stage 2, and the build it needs, runs only if cells exist. When it touches `scripts/`, `tests/`, `Makefile` or `requirements-dev.txt`, it runs `make test-python`. A docs-only push with no cells therefore needs no lake. Full parity with math's hook is sub-project B.

### 9. ADRs

- ADR-0001: Lean 4 with Mathlib, the toolchain pin policy (Lean and Mathlib move together in one PR, Mathlib pinned to a commit, the 14-day cooldown), and `--wfail` as the proof check.
- ADR-0002: one project per headline theorem, the eight-section README standard, the two-stage checker with Lean-resolved cells, and the no-cross-project-import rule.

## Measurements

All in a throwaway `ubuntu:24.04` container with elan 4.4.0 (checksum-verified) and Lean 4.36.0, 2026-12-03.

- `#check @Name` under `lake env lean` exits 0 when every name resolves, a `protected` theorem included, and 1 when one does not (`bad.lean:3:8: error(lean.unknownIdentifier): Unknown identifier `Fix.missing``). Population: a two-theorem core-Lean fixture, no Mathlib.
- `Environment.getModuleIdxFor?` binds a declaration to its module. A generated file checking four cells against modules `Fix.A` and `Fix.B` (B imports A) passed the two correct cells silently and failed `cell Fix.B:Fix.a: declared in Fix.A` and `cell Fix.A:Fix.nope: unknown declaration`, each at its own line, exit 1. It needed `import Lean` and `set_option autoImplicit false` (without the option, `Name` was auto-bound). Population: core-Lean fixture, no Mathlib.
- With no `[[lean_lib]]` and `defaultTargets = []`, `lake build --wfail` exits 1 (Lake warns that the package has no targets, "an error in a future version of Lake", suppressible with `--allow-empty`), and `lake exe cache get` exits 0 after fetching the Mathlib cache, `.lake` growing to 7.4 GB. Population: the scaffold's lakefile with the library removed, Mathlib at fc4f59e.
- `lake build --wfail` exits 1 on a `sorry`; plain `lake build` exits 0. Population: the scaffold with Mathlib at fc4f59e.

## Requirements

- **R1.** `lakefile.toml` declares one `[[lean_lib]]` per project, with `name` equal to the project directory in UpperCamelCase and `srcDir` equal to the directory; the root `MathProofs` library and `MathProofs.lean` are removed.
- **R2.** `scripts/check_project_readmes.py` exits 1 and names the mismatch when the `[[lean_lib]]` names, the project directories (top-level kebab-case directories holding `<Lib>.lean`), the project READMEs, the project CLAUDE.md files, the `.github/workflows/<project>.yml` files and the root README project rows do not correspond one to one.
- **R3.** A project README's `##` headings are, in order: `What it proves`, `Quick start`, `The mathematics`, `The proof in Lean`, `Axioms`, `Statement fidelity`, `Build and test`, `References`; the checker exits 1 on any other set or order.
- **R4.** The checker requires `### What it rests on` under `## The mathematics` and `### From math to Lean` under `## The proof in Lean`, and exits 1 when either is missing.
- **R5.** The root README's `##` headings are, in order: `Projects`, `Quick Reference`, `Development Setup`, `Architectural Decisions`, `License`; the checker exits 1 on any other set or order.
- **R6.** A project README must carry, before its first `##`, the `badge.svg?event=pull_request` image of `.github/workflows/<project>.yml`; the checker exits 1 without it.
- **R7.** Every References entry must contain an OEIS A-number, a DOI, an arXiv id or an ISBN; the checker exits 1 on an entry with none.
- **R8.** For every non-`—` `Lean` cell the checker generates a file that runs `Environment.getModuleIdxFor?` on the cell's declaration under `lake env lean`; a declaration that is unknown, or defined in a module other than the cell's, makes the checker exit 1 with `<project>/README.md: From math to Lean cell <path>:<Name> does not resolve: <Lean's message>`.
- **R9.** A non-zero exit of `lake env lean`, or an error line that maps to no cell, makes the checker exit 1 with `check_project_readmes: cell resolution failed: <Lean's first error line>`.
- **R10.** The checker exits 2 with `check_project_readmes: lake not found; cells cannot be resolved` when `lake` is not on PATH and at least one non-`—` cell exists; with no such cell it does not invoke `lake`, and a missing `lake` is not an error.
- **R11.** The checker exits 1 when a `.lean` file in one project has an `import` line naming another project's library or one of its modules.
- **R12.** `scripts/render_project_files.py --write` renders `.github/workflows/<project>.yml` from `scripts/templates/project.yml` for every project, substituting only `@PROJECT@` and `@LIB@`; without `--write` it exits 1 and names each project whose committed workflow differs.
- **R13.** Each project workflow triggers only on `pull_request` to `master`, with `paths:` exactly `<project>/**`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `scripts/templates/project.yml` and `.github/workflows/<project>.yml`, and its `test` job runs `make build LIB=<Lib>` after installing elan 4.4.0 verified against sha256 `0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2`.
- **R14.** `.github/workflows/scripts.yml` triggers only on `pull_request` to `master`, with `paths:` exactly `scripts/**`, `tests/**`, `**/README.md`, `**/*.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `requirements-dev.txt` and `.github/workflows/scripts.yml`, and its `test` job runs `make test-python` after installing the same verified elan and `requirements-dev.txt`.
- **R15.** `make build` with zero `[[lean_lib]]` entries prints `make build: 0 libraries; nothing to build`, exits 0 and invokes neither `lake exe cache get` nor `lake build`; with one or more it runs `lake exe cache get` then `lake build --wfail <Lib>` (for `LIB=<Lib>`) or `lake build --wfail` (without `LIB`).
- **R16.** `.github/workflows/ci.yml` has no `test` job, no `auto-merge` job and no step that merges a pull request.
- **R17.** `tests/fixtures/lean-probe/` is a core-Lean-only Lake project with modules `Probe.A`, `Probe.B` (importing `Probe.A`) and `Probe.Broken` (failing to compile, outside the default build), and `tests/test_check_project_readmes.py` covers: a resolving cell, a missing name, a wrong-module cell, a missing path, a cell citing `Probe.Broken`, `lake` absent with cells (exit 2) and `lake` absent without cells (exit 0).
- **R18.** `tests/test_check_project_readmes.py` includes a one-project fixture tree on which the checker reports `1 projects checked`.
- **R19.** The checker prints `<n> projects checked, <m> cells resolved` on success, and `tests/test_project_readmes.py` prints that line for the real tree.
- **R20.** `scripts/claude_md_budget.py` fails when the root `CLAUDE.md` exceeds 30,000 bytes, and `scripts/pre-push` refuses a pushed commit that takes it past that cap.
- **R21.** `scripts/pre-push` runs `python3 -m unittest tests.test_project_readmes` when the pushed range touches a `README.md`, a `.lean` file, `docs/`, `lakefile.toml` or `LICENSE`, and runs `make test-python` when it touches `scripts/`, `tests/`, `Makefile` or `requirements-dev.txt`.
- **R22.** `requirements-dev.txt` pins `ruff==0.17.4` and `pyright==1.1.411`, and `make lint` runs ruff over every tracked `.py` file.
- **R23.** `docs/adr/0001-*.md` records Lean 4 with Mathlib and the toolchain pin policy, and `docs/adr/0002-*.md` records the project layout, the README standard, the two-stage checker and the no-cross-project-import rule; `docs/adr/README.md` indexes both.
- **V1.** On the A PR, `scripts.yml` runs the fixture tests with a real `lake` and passes; a deliberately broken fixture cell, pushed once and reverted, turns it red. Both run URLs go in the PR body.
- **V2.** After A merges, `python3 scripts/check_project_readmes.py` over the real tree exits 0 and prints `0 projects checked, 0 cells resolved`, on a host without `lake`.
- **N1.** No proof, no project directory, and no `.lean` file outside `tests/fixtures/lean-probe/` lands in A.
- **N2.** A adds no ci-gate, no required status checks and no workflow-policy tests (sub-project B); it removes auto-merge rather than re-gating it.
- **N3.** A adds no axiom gate and no statement-fidelity tooling (sub-project C).
- **N4.** The checker does not parse Lean declarations to resolve names; resolution is Lean's alone. Reading `import` header lines (R11) is the only Lean-source parsing it does.

## Multi-Lens Review

Reviewed at commit: `4cc1914` (Step 7 self-review commit, before Step 8 dispatch)

### Goal-Fit

Finding: After A, no CI job runs the checker or its tests: removing `ci.yml`'s `test` job removes the only job with lake, project workflows number zero (N1), and nothing like math's `scripts.yml` runs `make test-python`, so V1 had no job to run in. The real-tree test on zero projects is decoration until D. Worth building otherwise; the A to D split is sound.
Assumption: with zero `[[lean_lib]]`, `lake exe cache get` and `lake build --wfail` both exit 0. Measured by the orchestrator: refuted. `lake build --wfail` exits 1 on Lake's no-targets warning, and `cache get` fetches 7.4 GB (see Measurements).
Disposition: Addressed (operator, 2026-12-03). Added `scripts.yml` (R14); `make build` skips with zero libraries (R15).

### Ergonomics

Finding: R16 (old numbering) attached a full Mathlib build to every docs push, which cannot run on `claude` (no lake) and costs several GB per fresh worktree. Old R12 omitted `cache get` on the no-`LIB` path. R14 and V2 (old) were vacuous passes a `{}` parser would also pass, and "project directory" was undefined.
Assumption: the same empty-library assumption as Goal-Fit. Refuted by measurement.
Disposition: Addressed (operator, 2026-12-03). Two-stage checker with stage 2 only when cells exist (R10, R21); `cache get` on both paths (R15); a one-project fixture asserting `1 projects checked` (R18); project directory defined (section 1, R2).

### Risk

Finding: No CI ran the checker's tests (as Goal-Fit). Secondary: (1) an import or build failure in the generated file stops every `#check`, maps to no cell, and the spec did not say that fails; (2) `#check` did not bind a name to its cited file, so any transitively reachable name passed; (3) path filters omitted `Makefile` and the template, and cross-project imports would leave dependents unbuilt; (4) who builds the fixture project was unstated.
Assumption: the same empty-library assumption. Refuted by measurement.
Disposition: Addressed (operator, 2026-12-03). Non-zero exit or unmapped error fails (R9) with a `Probe.Broken` fixture case (R17); cells bound to their module through `Environment.getModuleIdxFor?`, measured working (R8); filters widened (R13) and cross-project imports forbidden (R11); `setUpClass` builds the fixture (section 6).

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison, evaluator or ambiguous-criteria trigger.
