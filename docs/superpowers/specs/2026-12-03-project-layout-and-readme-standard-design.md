# math-proofs project layout and README standard (sub-project A)

**Date:** 2026-12-03
**Status:** Approved
- **Approved:** 2026-12-04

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
- **A project imports only Mathlib, Lean core and its own modules.** An `import` of another project's module would let an edit to one project break another whose workflow never runs (section 2). The checker reads each `.lean` file's import header lines in every form of Lean's module system: zero or more of the modifiers `public`, `meta`, `private`, then `import`, then optional `all`, then the module name (Mathlib at fc4f59e already writes `module` and `public import`, measured). It fails on one naming another project's library or a module under it.

### 2. CI

- `scripts/templates/project.yml` holds one workflow with two placeholders: `@PROJECT@` (the directory) and `@LIB@` (the library).
- `scripts/render_project_files.py --write` renders `.github/workflows/<project>.yml` for every project. Without `--write` it prints any project whose rendered file differs from the committed one and exits 1.
- Each project workflow runs on `pull_request` to `master` only, path-filtered to `<project>/**`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `scripts/templates/project.yml`, `scripts/check_project_readmes.py`, `.github/actions/install-elan/**` and its own workflow file. It has one `test` job: install the pinned, checksum-verified elan, run `make build LIB=<Lib>`, then run `python3 scripts/check_project_readmes.py --project <project>` (both stages, for that project). **Real-tree stage 2 runs here**, where the Mathlib cache is already fetched and the library already built.
- **A root workflow, `.github/workflows/scripts.yml`** (math's counterpart), runs on `pull_request` to `master`, path-filtered to `scripts/**`, `tests/**`, `**/README.md`, `**/CLAUDE.md`, `docs/**`, `LICENSE`, `**/*.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `requirements-dev.txt`, `.github/workflows/**` and `.github/actions/**` (math's `scripts.yml` lists `.github/workflows/**` so the render drift test runs when a PR edits a rendered workflow; without it a PR could rewrite its own project workflow and only that rewritten workflow would run). Its `test` job installs the pinned elan and the pinned Python tools, then runs `make test-python`. It runs the checker's fixture tests (stage 2 proven on the core-Lean fixture), the render drift test and the budget test; on the real tree it runs stage 1 only, so it never fetches or builds Mathlib.
- The elan install is one shared composite action, `.github/actions/install-elan/action.yml`, used by both the project template and `scripts.yml`, so the step `scripts.yml` runs on A's PR is the same step every project workflow runs.
- `ci.yml` keeps lint and secret-scan; its `test` job is removed.
- **`ci.yml`'s `auto-merge` job is removed in A.** A job cannot `needs:` a job in another workflow file, and the repo has no required status checks until B adds ci-gate, so an auto-merge would land a PR whose project build failed. Between A and B the operator merges by hand. B restores auto-merge behind ci-gate, as in math.

### 3. Build

`make build` gets the library list and the Mathlib test from one place, the checker's own TOML and JSON parsing (stdlib `tomllib`, `json`): `python3 -I <repository>/scripts/check_project_readmes.py --root <dir> --list-libs` prints one library per line, and `--manifest-has-mathlib` exits 0 when `lake-manifest.json` lists the `mathlib` package and 1 otherwise. The recipe locates the script through `$(dir $(lastword $(MAKEFILE_LIST)))`, so it works under `make -C <root> -f <repository>/Makefile`. No shell parsing of TOML or JSON. (A naive `grep -c '^name *=' lakefile.toml` counts the package name and each `[[require]]` too: 3 on the scaffold lakefile, which declares one library.)

- With zero libraries it prints `make build: 0 libraries; nothing to build` and exits 0, running neither `lake exe cache get` nor `lake build`. (Measured: with no `[[lean_lib]]`, `lake build --wfail` exits 1 on Lake's no-targets warning, and `lake exe cache get` still fetches 7.4 GB.)
- With one or more libraries it requires `lake` (exit 1 with `build: lake not found; install elan` otherwise), runs `lake exe cache get` when `lake-manifest.json` lists the `mathlib` package (`cache` is a Mathlib executable), then `lake build --wfail <Lib>` for `LIB=<Lib>`, or `lake build --wfail` over every library without `LIB`.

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

**Cell grammar (stage 1).** A `Lean` cell is exactly `—` or exactly one backticked `<path>:<Name>`, where `<path>` ends in `.lean` and `<Name>` is a dotted identifier. Any other content is a finding: `<project>/README.md: From math to Lean cell is neither — nor `<path>:<Name>`: <cell>`. Each project's table must have at least one row and at least one non-`—` cell (`<project>/README.md: From math to Lean table cites no Lean declaration`). This is stricter than math, which allows an all-`—` table: a proof's table that cites no declaration documents nothing checkable, and it would skip stage 2.

**Stage 2, cell resolution (runs when at least one non-`—` cell exists, which after stage 1 is every tree with a project).** The checker writes `.lake/readme-check/Check.lean`: `import Lean`, `set_option autoImplicit false`, one `import` per cited module, a generated `expectModule` command, and one `#eval expectModule` line per cell. `expectModule` looks the declaration up with `Environment.getModuleIdxFor?` and throws `cell <Module>:<Name>: declared in <actual>` or `cell <Module>:<Name>: unknown declaration`. The checker runs `lake env lean .lake/readme-check/Check.lean` and maps each error line, by line number, to the README cell that produced it. Resolution is Lean's alone; the checker never parses Lean declarations.

- An error mapped to a cell fails with `<project>/README.md: From math to Lean cell <path>:<Name> does not resolve: <Lean's message>`.
- **Any non-zero exit of `lake env lean`, or any error line mapping to no cell (an import that fails, a module that does not build), fails with `check_project_readmes: cell resolution failed: <Lean's first error line>`.** Stage 2 never passes on a non-zero exit.
- Stage 2 needs the cited code built from the current source. For each library with cells the checker runs `make -C <root> -f <repository>/Makefile build LIB=<Lib>` (one Makefile, reading `lakefile.toml` and `lake-manifest.json` relative to `<root>`; the one fetch path: `lake exe cache get` only when the manifest lists Mathlib, then `lake build --wfail <Lib>`), and then `lake build --wfail <Module>` for each cited module, so a cited module outside the library's import closure is rebuilt too. A non-zero exit of either is the cell-resolution failure above: stage 2 never resolves against artifacts left by an earlier build.
- The checker takes `--root <dir>` (default: the repository root), the Lake project and README tree it checks; `--stage 1` (structural checks only, never invoking `lake` or `make build`); `--project <project>` (stage 2 for that project only; **stage 1 always checks the whole tree**, project list, correspondence and links included, so a project workflow also catches a deleted `CLAUDE.md` or a broken link); `--list-libs` and `--manifest-has-mathlib` (section 3). `--project` with a name that is not a declared project exits 2 with `check_project_readmes: --project <name> is not a declared project`, so a typo or a bad template substitution cannot check nothing and pass.

**Exit codes:** 0 clean; 1 findings; 2 a usage error, or `lake` not on PATH **when stage 2 has cells to resolve** (`check_project_readmes: lake not found; cells cannot be resolved`). With no cells, a missing `lake` is not an error. The checker prints `<n> projects checked, <m> cells resolved` on success.

### 6. Tests

- `tests/test_check_project_readmes.py` runs the checker against fixture trees built in a temporary directory. It covers each structural rule with a passing and a failing case, the project-list mismatches (missing README, missing CLAUDE.md, missing workflow, stray project directory, extra root row), the naming rule, and a cross-project import.
- **A one-project fixture tree must report `1 projects checked`.** A lakefile parser that returned no libraries would report 0 and fail this case, which the zero-project real tree cannot detect.
- Stage 2 uses a committed fixture Lake project, `tests/fixtures/lean-probe/`, depending on core Lean only (no Mathlib), with modules `Probe.A` (an ordinary and a `protected` theorem), `Probe.B` (importing `Probe.A`) and `Probe.Broken` (a module that fails to compile, outside the library's default build). Cases: a resolving cell (pass); a missing name (fail, message names the cell); a cell naming a real declaration under the wrong module (fail, `declared in`); a missing path (fail, stage 1); a cell citing `Probe.Broken` (fail, `cell resolution failed`); a `sorry` added to `Probe.A` after a successful build (fail: the `--wfail` build exits 1, so stale artifacts are never used); `lake` absent from PATH with cells (exit 2); `lake` absent with no cells (exit 0). Stage-1 cases add a malformed cell (a bare name, `-` for `—`) and an empty table, both failing.
- **The stage-2 tests need `lake`, following math's pyright rule exactly** (`tests/test_root_pyright_scope.py` in math): when `lake` is absent and the `CI` variable is unset, they skip with the line `stage-2 tests skipped: lake not found (install elan)`; when `CI` is set to any value (`CI=""` and `CI=0` included) and `lake` is absent, they fail. A local run on a host without lake is therefore visibly partial, and `scripts.yml`, which installs elan, is where stage 2 is proven.
- The fixture carries its own `lean-toolchain`, which a test asserts equals the root's, and every failing stage-2 case asserts Lean's own error text (`unknown declaration`, `declared in`, or the compile error from `Probe.Broken`), not only the checker's prefix, so a broken toolchain cannot satisfy a failure case.
- Every stage-2 case copies the committed fixture into a temporary directory first, so no case writes `.lake` or a `sorry` into the tracked tree.
- The two lake-absent cases (exit 2 with cells, exit 0 without) need no real lake: they run with a PATH that has no `lake` and are never skipped.
- `tests/test_project_readmes.py` runs the checker's stage 1 over the real tree, one subtest per project, and prints the checker's count line. After A it reports `0 projects checked, 0 cells resolved`. Real-tree stage 2 is the project workflows' job (section 2).
- `tests/test_render_project_files.py` renders into a temporary directory and fails on any difference from the committed workflows, using a fixture lakefile with two libraries.
- `tests/test_make_build.py` runs `make -C <fixture> -f Makefile build` against fixture trees with a `lake` stub on PATH that logs its argv: zero libraries (exit 0, the `0 libraries` line, stub never called); one library with `mathlib` in the manifest (`exe cache get`, then `build --wfail <Lib>`); one library without it (no `cache get`); `LIB` unset (`build --wfail` with no target); no `lake` on PATH (exit 1, `build: lake not found; install elan`).
- Root Python is linted with ruff and type-checked with pyright, pinned in `requirements-dev.txt` at math's pins (`ruff==0.17.4`, `pyright==1.1.411`). Pyright runs inside `make test-python` through `tests/test_root_pyright_scope.py`, ported from math: it fails on any error under the root `pyrightconfig.json` (`standard` mode, `include` `["scripts", "tests"]`) and on an engine other than the pin, and skips with a line when pyright is absent and `CI` is unset. `make test-python` runs `python3 -m unittest discover -s tests`. `make test` runs `lint`, then `test-python`, then `build`.

### 7. CLAUDE.md byte budget

`scripts/claude_md_budget.py` and its test are ported from math. The root CLAUDE.md is capped at 30,000 bytes. `scripts/pre-push` refuses a pushed commit that takes the root CLAUDE.md past the cap.

### 8. Pre-push

The scaffold's pre-push runs `make test` on every push. A replaces that trigger:

- A pushed range touching a `README.md`, a `CLAUDE.md`, a `.lean` file, `docs/`, `.github/workflows/`, `lakefile.toml` or `LICENSE` runs the checker's stage 1 (`check_project_readmes.py --stage 1`), which never needs lake.
- A range touching a project's `.lean` files or `README.md` also runs stage 2 for that project only. The hook maps each touched path to its top-level directory and keeps only directories declared as projects in the lakefile at the pushed HEAD (`--list-libs` mapped through the naming rule), so a deleted project or a touched `docs/` never reaches `--project`. A range touching `lakefile.toml`, `lake-manifest.json` or `lean-toolchain` runs it for every declared project. The hook tests `command -v lake` itself: without lake it prints `pre-push: stage 2 skipped: lake not found (install elan); <project>.yml checks it in CI` and continues, per core.md shell-004; with lake, any non-zero exit from the checker, exit 2 included, fails the push. The project workflows are the gate that always runs real-tree stage 2.
- A range touching `scripts/`, `tests/`, `Makefile` or `requirements-dev.txt` runs `make test-python`, whose stage-2 tests skip visibly without lake (section 6).

A push touching only `docs/` or `LICENSE` never needs lake and never fetches Mathlib. A push touching a project `README.md` or `.lean` file on a host with lake runs stage 2 for that project through `make build`. Worktrees are per branch and removed after merge, so each such branch pays one Mathlib cache unpack into its own `.lake` (7.4 GB measured) on its first stage-2 push, and later pushes on the branch reuse it; without lake it skips with the line above. Full parity with math's hook is sub-project B.

### 9. ADRs

- ADR-0001: Lean 4 with Mathlib, the toolchain pin policy (Lean and Mathlib move together in one PR, Mathlib pinned to a commit, the 14-day cooldown), and `--wfail` as the proof check.
- ADR-0002: one project per headline theorem, the eight-section README standard, the two-stage checker with Lean-resolved cells, and the no-cross-project-import rule.

## Measurements

All in a throwaway `ubuntu:24.04` container with elan 4.4.0 (checksum-verified) and Lean 4.36.0, 2026-12-03.

- `#check @Name` under `lake env lean` exits 0 when every name resolves, a `protected` theorem included, and 1 when one does not (`bad.lean:3:8: error(lean.unknownIdentifier): Unknown identifier `Fix.missing``). Population: a two-theorem core-Lean fixture, no Mathlib.
- `Environment.getModuleIdxFor?` binds a declaration to its module. A generated file checking four cells against modules `Fix.A` and `Fix.B` (B imports A) passed the two correct cells silently and failed `cell Fix.B:Fix.a: declared in Fix.A` and `cell Fix.A:Fix.nope: unknown declaration`, each at its own line, exit 1. It needed `import Lean` and `set_option autoImplicit false` (without the option, `Name` was auto-bound). Population: core-Lean fixture, no Mathlib.
- With no `[[lean_lib]]` and `defaultTargets = []`, `lake build --wfail` exits 1 (Lake warns that the package has no targets, "an error in a future version of Lake", suppressible with `--allow-empty`), and `lake exe cache get` exits 0 after fetching the Mathlib cache, `.lake` growing to 7.4 GB. Population: the scaffold's lakefile with the library removed, Mathlib at fc4f59e.
- `lake build --wfail` exits 1 on a `sorry`; plain `lake build` exits 0. Population: the scaffold with Mathlib at fc4f59e.
- A bare dotted module name is a build target even outside the library's import closure: with library `Probe` whose root imports only `Probe.A`, `lake build --wfail Probe.B` exited 0 and wrote `Probe/B.olean`, `lake build --wfail Probe.Broken` exited 1 with Lean's compile error (`Not a definitional equality…`), and `lake build --wfail Probe.Nope` exited 1. Population: core-Lean fixture, no Mathlib.

## Requirements

- **R1.** `lakefile.toml` declares one `[[lean_lib]]` per project, with `name` equal to the project directory in UpperCamelCase and `srcDir` equal to the directory; the root `MathProofs` library and `MathProofs.lean` are removed.
- **R2.** `scripts/check_project_readmes.py` exits 1 and names the mismatch when the `[[lean_lib]]` names, the project directories (top-level kebab-case directories holding `<Lib>.lean`), the project READMEs, the project CLAUDE.md files, the `.github/workflows/<project>.yml` files and the root README project rows do not correspond one to one.
- **R3.** A project README's `##` headings are, in order: `What it proves`, `Quick start`, `The mathematics`, `The proof in Lean`, `Axioms`, `Statement fidelity`, `Build and test`, `References`; the checker exits 1 on any other set or order.
- **R4.** The checker requires `### What it rests on` under `## The mathematics` and `### From math to Lean` under `## The proof in Lean`, and exits 1 when either is missing.
- **R5.** The root README's `##` headings are, in order: `Projects`, `Quick Reference`, `Development Setup`, `Architectural Decisions`, `License`; the checker exits 1 on any other set or order.
- **R6.** A project README must carry, before its first `##`, the `badge.svg?event=pull_request` image of `.github/workflows/<project>.yml`; the checker exits 1 without it.
- **R7.** Every References entry must contain an OEIS A-number, a DOI, an arXiv id or an ISBN; the checker exits 1 on an entry with none.
- **R8.** For every non-`—` `Lean` cell the checker generates a file that runs `Environment.getModuleIdxFor?` on the cell's declaration under `lake env lean`; a declaration that is unknown, or defined in a module other than the cell's, makes the checker exit 1 with `<project>/README.md: From math to Lean cell <path>:<Name> does not resolve: <Lean's message>`.
- **R9.** In stage 2 the checker runs `make -C <root> -f <repository>/Makefile build LIB=<Lib>` for each library with cells and `lake build --wfail <Module>` for each cited module, and a non-zero exit of either, of `lake env lean`, or an error line that maps to no cell, makes it exit 1 with `check_project_readmes: cell resolution failed: <Lean's first error line>`.
- **R10.** The checker exits 2 with `check_project_readmes: lake not found; cells cannot be resolved` when `lake` is not on PATH and at least one non-`—` cell exists; with no such cell it does not invoke `lake`, and a missing `lake` is not an error.
- **R11.** The checker exits 1 when a `.lean` file in one project has an import header line (zero or more of `public`, `meta`, `private`, then `import`, then optional `all`, then a module name) naming another project's library or one of its modules; `tests/test_check_project_readmes.py` has a failing case for each of `import`, `public import`, `meta import`, `private import` and `import all`.
- **R12.** `scripts/render_project_files.py --write` renders `.github/workflows/<project>.yml` from `scripts/templates/project.yml` for every project, substituting only `@PROJECT@` and `@LIB@`; without `--write` it exits 1 and names each project whose committed workflow differs.
- **R13.** Each project workflow triggers only on `pull_request` to `master`, with `paths:` exactly `<project>/**`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `scripts/templates/project.yml`, `scripts/check_project_readmes.py`, `.github/actions/install-elan/**` and `.github/workflows/<project>.yml`, and its `test` job runs the shared `.github/actions/install-elan` action (elan 4.4.0 verified against sha256 `0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2`), then `make build LIB=<Lib>`, then `python3 scripts/check_project_readmes.py --project <project>`.
- **R14.** `.github/workflows/scripts.yml` triggers only on `pull_request` to `master`, with `paths:` exactly `scripts/**`, `tests/**`, `**/README.md`, `**/CLAUDE.md`, `docs/**`, `LICENSE`, `**/*.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `requirements-dev.txt`, `.github/workflows/**` and `.github/actions/**`, and its `test` job runs `make test-python` with `CI=true` after the same `.github/actions/install-elan` action and `pip install -r requirements-dev.txt`.
- **R15.** `make build` takes its library list from `check_project_readmes.py --list-libs` and its Mathlib test from `--manifest-has-mathlib`, located through `$(dir $(lastword $(MAKEFILE_LIST)))`; with zero `[[lean_lib]]` entries it prints `make build: 0 libraries; nothing to build`, exits 0 and invokes neither `lake exe cache get` nor `lake build`; with one or more it runs `lake exe cache get` only when `lake-manifest.json` lists the `mathlib` package, then `lake build --wfail <Lib>` (for `LIB=<Lib>`) or `lake build --wfail` (without `LIB`).
- **R16.** `.github/workflows/ci.yml` has no `test` job, no `auto-merge` job and no step that merges a pull request.
- **R17.** `tests/fixtures/lean-probe/` is a core-Lean-only Lake project with its own `lean-toolchain`, which a test asserts equals the root's, and modules `Probe.A`, `Probe.B` (importing `Probe.A`) and `Probe.Broken` (failing to compile, outside the default build), and `tests/test_check_project_readmes.py` covers: a resolving cell, a missing name, a wrong-module cell, a missing path, a cell citing `Probe.Broken`, a `sorry` added after a successful build, `lake` absent with cells (exit 2) and `lake` absent without cells (exit 0); each failing case asserts Lean's own error text as well as the checker's message; every stage-2 case runs on a temporary copy of the fixture; the two lake-absent cases run with no `lake` on PATH and are never skipped; with `lake` absent and `CI` unset the stage-2 cases skip with `stage-2 tests skipped: lake not found (install elan)`, and with `CI` set to any value they fail.
- **R18.** `tests/test_check_project_readmes.py` includes a one-project fixture tree on which the checker reports `1 projects checked`, a case running stage 2 with `--project` on that tree that reports `1 projects checked` and at least `1 cells resolved`, and a case with `--project` naming an undeclared project that exits 2.
- **R19.** The checker prints `<n> projects checked, <m> cells resolved` on success, and `tests/test_project_readmes.py` runs it with `--stage 1` over the real tree and prints that line.
- **R20.** `scripts/claude_md_budget.py` fails when the root `CLAUDE.md` exceeds 30,000 bytes, and `scripts/pre-push` refuses a pushed commit that takes it past that cap.
- **R21.** `scripts/pre-push` runs `check_project_readmes.py --stage 1` when the pushed range touches a `README.md`, a `CLAUDE.md`, a `.lean` file, `docs/`, `.github/workflows/`, `lakefile.toml` or `LICENSE`; runs stage 2 with `--project <project>` for each touched top-level directory that the lakefile at the pushed HEAD declares as a project, and for every declared project when the range touches `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`; tests `command -v lake` itself and, when it is absent, prints `pre-push: stage 2 skipped: lake not found (install elan); <project>.yml checks it in CI` and continues; with lake present, fails the push on any non-zero checker exit, exit 2 included; and runs `make test-python` when it touches `scripts/`, `tests/`, `Makefile` or `requirements-dev.txt`.
- **R22.** `requirements-dev.txt` pins `ruff==0.17.4` and `pyright==1.1.411`; `make lint` runs ruff over every tracked `.py` file; `tests/test_root_pyright_scope.py` fails on any pyright error under the root `pyrightconfig.json` or an engine other than the pin, and skips with a line when pyright is absent and `CI` is unset; `make test` runs `lint`, `test-python` and `build` in that order.
- **R23.** `docs/adr/0001-*.md` records Lean 4 with Mathlib and the toolchain pin policy, and `docs/adr/0002-*.md` records the project layout, the README standard, the two-stage checker and the no-cross-project-import rule; `docs/adr/README.md` indexes both.
- **R24.** A `Lean` cell that is neither exactly `—` nor exactly one backticked `<path>:<Name>` (path ending `.lean`, dotted identifier) makes the checker exit 1 with `<project>/README.md: From math to Lean cell is neither — nor `<path>:<Name>`: <cell>`.
- **R25.** A project whose `### From math to Lean` table has no row, or no non-`—` cell, makes the checker exit 1 with `<project>/README.md: From math to Lean table cites no Lean declaration`.
- **R26.** `check_project_readmes.py` accepts `--root <dir>` (default the repository root), `--stage 1` (structural checks only, never invoking `lake` or `make build`), `--project <project>` (stage 2 for that project only, while stage 1 still checks the whole tree; exit 2 with `check_project_readmes: --project <name> is not a declared project` when `<name>` is not a declared project), `--list-libs` (one declared library per line, parsed with `tomllib`) and `--manifest-has-mathlib` (exit 0 when `lake-manifest.json` lists `mathlib`, else 1).
- **R27.** `tests/test_make_build.py` runs `make -C <fixture> -f Makefile build` with an argv-logging `lake` stub and asserts: zero libraries (exit 0, `make build: 0 libraries; nothing to build`, stub not called); one library with `mathlib` in the manifest (`exe cache get` then `build --wfail <Lib>`); one library without it (no `cache get`); `LIB` unset (`build --wfail` with no target); no `lake` on PATH (exit 1, `build: lake not found; install elan`).
- **R28.** Every `lake` invocation in the `Makefile` runs under `env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE`, and `tests/test_make_build.py` runs `make build` with `GIT_DIR` set to a decoy path and asserts the `lake` stub's logged environment has none of the four variables. (A pre-push from a worktree exports `GIT_DIR`; on 2026-12-04 `lake` inherited it and rewrote the shared `.git` config's `remote.origin.url` to `leanprover-community/mathlib4`.)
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

### Round 2

Reviewed at commit: `67d90aa` (all three lenses re-run; the round-1 revision changed design substance).

- **Goal-Fit.** Finding: R10 with the old R21 locks hosts without lake out of README, `.lean` and `docs/` pushes once D adds cells; the project template's elan install first runs in D's PR. Assumption: every host pushing after D has lake (open; the dotfiles elan installer is in its own review). Disposition: Addressed (operator, 2026-12-03): stage 1 never needs lake, pre-push runs stage 2 only on Lean-relevant paths and degrades without lake (R21, R26); one shared elan action (R13, R14).
- **Ergonomics.** Finding: `make test-python` breaks A's own push on `claude` (the fixture needs lake), and after D every docs push needs lake plus 7.4 GB per worktree. Assumption: the same lake-on-host question. Disposition: Addressed (operator, 2026-12-03): stage-2 tests skip visibly without lake outside CI and fail under `CI=true` (R17); `scripts.yml` sets `CI=true` (R14).
- **Risk.** Finding: (1) the stage-2 build ran `make build`, whose `lake exe cache get` cannot run in the core-Lean fixture, and a build failure had no stated verdict, so stale artifacts could resolve cells; (2) a malformed cell or empty table skipped stage 2 and passed. Assumption: `lake env lean` fails on a module with no current artifact rather than loading a stale one (unmeasured; made moot by gating on the build exit). Disposition: Addressed (operator, 2026-12-03): stage 2 runs `lake build --wfail <Lib>` itself and a non-zero exit fails (R9), `cache get` only when the manifest lists Mathlib (R15), a `sorry`-after-build fixture case (R17); a strict cell grammar and at least one Lean cell per project (R24, R25), stricter than math.


### Round 3

Reviewed at commit: `51d1a2e` (all three lenses re-run).

- **All three lenses (same finding).** Round 2 removed `lake exe cache get` from stage 2, so after D a README PR would compile Mathlib from source in `scripts.yml` (hours on a hosted runner, against the 6-hour job cap) and in pre-push on any fresh worktree with lake; R15's manifest-conditional `cache get` had already removed the reason for bypassing `make build`. Assumption: whether Lake 4.36 fetches Mathlib artifacts on `lake build` without `cache get` (unmeasured; made moot by routing stage 2 through `make build`). Disposition: Addressed (operator, 2026-12-03): stage 2 runs `make build LIB=<Lib>` (R9); real-tree stage 2 moved into the project workflows, which have the cache (R13); `scripts.yml` runs stage 1 on the real tree (R19).
- **Goal-Fit, Risk.** `lake build <Lib>` does not rebuild a cited module outside the library's import closure, so local stage 2 could resolve a cell against a stale `.olean`. Disposition: Addressed (operator, 2026-12-03): stage 2 also runs `lake build --wfail <Module>` per cited module (R9).
- **Risk.** Five of eight stage-2 cases expect failure and would pass on a broken toolchain; the fixture had no `lean-toolchain`; the skip rule tested `CI` for `true` where math's rule fails closed on any set value. Disposition: Addressed (operator, 2026-12-03): fixture `lean-toolchain`, failing cases assert Lean's own error text, math's presence rule (R17).

### Round 4

Reviewed at commit: `ca535c7` (all three lenses re-run, operator's choice).

- **Goal-Fit.** `--project` could match nothing and pass; no test exercised it. Disposition: Addressed (operator, 2026-12-03): an undeclared `--project` exits 2; fixture cases for `--project` (R18, R26).
- **All three.** Section 8 and R21 still named `scripts.yml` as the stage-2 gate after round 3 moved real-tree stage 2 into the project workflows; the fixture had no Makefile and the invocation was unstated. Assumption (Risk, Ergonomics): a bare dotted name is a module target outside the import closure. Measured by the orchestrator: confirmed (see Measurements). Disposition: Addressed (operator, 2026-12-03): the skip message names `<project>.yml` (R21); stage 2 runs `make -C <root> -f <repository>/Makefile` (R9).
- **Risk.** A PR editing only a rendered project workflow or the shared elan action triggered no drift test, so it could merge on a check it rewrote; math's `scripts.yml` lists `.github/workflows/**`. Disposition: Addressed (operator, 2026-12-03): `.github/workflows/**` and `.github/actions/**` in R14, the elan action in R13.
- **Ergonomics.** Pre-push stage 2 rebuilt every project on a one-README push, and per-branch worktrees make the cache unpack per branch, not once. Disposition: Addressed (operator, 2026-12-03): pre-push stage 2 scoped to touched projects (R21); cost restated per branch (section 8).

The operator ended the lens rounds here: round 4's findings were wording, a missing test, an unstated invocation and path filters, none of them design (2026-12-03).

## External Review

The skill stamps `origin/<default branch>` after a push. math-proofs has no pushed branch yet, and every push is blocked until dotfiles installs elan (operator decision, 2026-12-03), so each round is stamped with the main checkout's local `master` SHA instead. The reviewer's clone is identical; only the operator's remote view is missing until the first push.

### Round 1 (reviewed at `b83e2fb21dcfd94706ab1972dfc54d3194a62340`)

Report: [round1.md](2026-12-03-project-layout-and-readme-standard-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | Section 3 and R15: library list and Mathlib test come from `check_project_readmes.py --list-libs` / `--manifest-has-mathlib` (tomllib, json), located via `$(dir $(lastword $(MAKEFILE_LIST)))`; R27 adds argv-logging stub cases for every `make build` path. | unjudged | accepted (operator, 2026-12-04: "all approved") |
| F1.2 | Measured | `gh api repos/leanprover-community/mathlib4/contents/Mathlib/Data/Nat/Prime/Basic.lean?ref=fc4f59e…` returned a header of `module` then `public import Mathlib.Algebra.GroupWithZero.Associated` (2026-12-03). Fixed: section 1 and R11 define the header grammar (`public`/`meta`/`private`, `import`, optional `all`) with a fixture case per form. | unjudged | accepted (operator, 2026-12-04: "all approved") |
| F1.3 | Fixed | R26: `--project` scopes stage 2 only; stage 1 always checks the whole tree. R14 adds `**/CLAUDE.md`, `docs/**`, `LICENSE`; R21 adds `CLAUDE.md` and `.github/workflows/` to stage-1 triggers. | unjudged | accepted (operator, 2026-12-04: "all approved") |
| F1.4 | Fixed | R21: touched top-level directories are kept only when declared at the pushed HEAD; the hook tests `command -v lake` itself; with lake present any non-zero checker exit, 2 included, fails. | unjudged | accepted (operator, 2026-12-04: "all approved") |
| F1.5 | Fixed | Section 6, R17: every stage-2 case runs on a temporary copy of the fixture. | unjudged | accepted (operator, 2026-12-04: "all approved") |
| F1.6 | Fixed | Section 6, R17: a test asserts the fixture's `lean-toolchain` equals the root's. | unjudged | accepted (operator, 2026-12-04: "all approved") |
| F1.7 | Fixed | Section 3, R15: the recipe locates the script through `$(dir $(lastword $(MAKEFILE_LIST)))`. | unjudged | accepted (operator, 2026-12-04: "all approved") |
| F1.8 | Fixed | Section 6, R17: the two lake-absent cases run with no `lake` on PATH and are never skipped. | unjudged | accepted (operator, 2026-12-04: "all approved") |
| F1.9 | Fixed | Section 6, R22: pyright runs through a ported `tests/test_root_pyright_scope.py`. | unjudged | accepted (operator, 2026-12-04: "all approved") |
| F1.10 | Fixed | Section 6, R22: `make test` runs `lint`, `test-python`, `build`. | unjudged | accepted (operator, 2026-12-04: "all approved") |
| F1.11 | Rebutted | `git -C <round1 clone> log --oneline` ends `4cc1914`, `203a947 chore: initial repo scaffold`: the commit is the clone's root. The reviewer's `git log --all` claim does not match the clone. | unjudged | accepted (operator, 2026-12-04: "all approved") |

Stopped: reviewer recommended stopping in round 1

## Amendments

- R9 -> In stage 2 the checker runs `make -C <root> -f <repository>/Makefile build LIB=<Lib>` for each library with cells and `lake build --wfail <Module>` for each cited module, and a non-zero exit of either, of `lake env lean`, or an error line that maps to no cell, makes it exit 1 with `check_project_readmes: cell resolution failed: <line>`, where `<line>` is the first output line naming `error` or `warning` that is not a Lake `trace:` line, else the first non-empty line. — Under `--wfail` the failing diagnostic is a warning (``declaration uses `sorry` ``) printed before Lake's generic `error: build failed`, so the first literal error line would drop Lean's cause (measured on Lean 4.36.0 in Phase 2, Task 5).
- finding R4 (2026-12-04, reviewer both): DIFFERS — _check_subheadings (scripts/check_project_readmes.py:455) reports only `if body and ...`. When `## The mathematics` is followed directly by the next `##` line, the section body is empty, so a missing `### What it rests on` raises no finding and the checker exits 0.
- R4 reviewed: fixed by "fix(spec): require R4 subheadings under an empty section"; audit of both required subheadings (What it rests on, From math to Lean), 2 of 2 now reported under an empty parent section
- finding R9 (2026-12-04, reviewer both): DIFFERS — Build and `lake env lean` failures use _first_error_line as specified. An unmapped Lean error does not: it raises ResolutionError("; ".join(unmapped)) (scripts/check_project_readmes.py:915), where each part is error.raw() with its continuation lines joined in. So <line> becomes every unmapped error plus its continuation lines, and an earlier warning line is never chosen, instead of the first output line naming error or warning.
- R9 -> In stage 2 the checker runs `make -C <root> -f <repository>/Makefile build LIB=<Lib>` for each library with cells and `lake build --wfail <Module>` for each cited module, and a non-zero exit of either, of `lake env lean`, or an error line that maps to no cell, makes it exit 1 with `check_project_readmes: cell resolution failed: <detail>`. For a failed `make build`, `lake build --wfail` or `lake env lean` run with no Lean error line, `<detail>` is the first output line naming `error` or `warning` that is not a Lake `trace:` line, else the first non-empty line; for Lean error lines that map to no cell, `<detail>` is every such error with its continuation lines, joined with `; `, and the findings of cells that did map are printed as well. — the Phase 3 code review required that no unmapped error be dropped when another error maps to a cell, so every unmapped error is reported in full rather than only the first line
- finding R17 (2026-12-04, reviewer A): DIFFERS — Fixture, toolchain-equality test, temp copies, the never-skipped lake-absent cases and the skip/CI rule all match. The missing-path case (test_missing_path_is_a_stage_1_finding) differs: the checker rejects it in stage 1 before Lean runs, so it asserts only the checker's `is not a file under probe/` message and no Lean error text.
- R17 -> `tests/fixtures/lean-probe/` is a core-Lean-only Lake project with its own `lean-toolchain`, which a test asserts equals the root's, and modules `Probe.A`, `Probe.B` (importing `Probe.A`) and `Probe.Broken` (failing to compile, outside the default build), and `tests/test_check_project_readmes.py` covers: a resolving cell, a missing name, a wrong-module cell, a missing path, a cell citing `Probe.Broken`, a `sorry` added after a successful build, `lake` absent with cells (exit 2) and `lake` absent without cells (exit 0); each failing stage-2 case asserts Lean's own error text as well as the checker's message (the missing-path case fails in stage 1, before Lean runs, and asserts the checker's message); every stage-2 case runs on a temporary copy of the fixture; the two lake-absent cases run with no `lake` on PATH and are never skipped; with `lake` absent and `CI` unset the stage-2 cases skip with `stage-2 tests skipped: lake not found (install elan)`, and with `CI` set to any value they fail. — a missing cell path is a stage-1 finding by design (R9 resolves only cells whose path exists), so no Lean error text exists for it
- finding R21 (2026-12-04, reviewer both): DIFFERS — pre_push_plan.plan (scripts/pre_push_plan.py:72) adds a project to stage 2 only when the changed path is a `.lean` file or a README.md inside it. A change to any other file in a declared project directory, such as its CLAUDE.md, triggers no stage 2, which falls short of 'each touched top-level directory'. The stage-1 triggers, lake-absent message, fail-on-any-exit and test-python triggers all match.
- R21 -> `scripts/pre-push` runs `check_project_readmes.py --stage 1` when the pushed range touches a `README.md`, a `CLAUDE.md`, a `.lean` file, `docs/`, `.github/workflows/`, `lakefile.toml` or `LICENSE`; runs stage 2 with `--project <project>` for each declared project (a valid `srcDir` of the lakefile at the pushed tip) in which a `.lean` file or `README.md` changed, and for every declared project when the range touches `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`; tests `command -v lake` itself and, when it is absent, prints `pre-push: stage 2 skipped: lake not found (install elan); <project>.yml checks it in CI` and continues; with lake present, fails the push on any non-zero checker exit, exit 2 included; and runs `make test-python` when it touches `scripts/`, `tests/`, `Makefile` or `requirements-dev.txt`. — stage 2 resolves README cells against Lean modules, so only those two file kinds can change its result; any other project file (its CLAUDE.md, a workflow) is covered by stage 1, as design section 8 states
- finding R27 (2026-12-04, reviewer A): DIFFERS — tests/test_make_build.py covers every listed path. test_no_lake_on_path_fails_with_remedy asserts only `returncode != 0` and the message substring, not exit 1; GNU make reports a failed recipe as 2, so exit 1 is never asserted.
- R27 -> `tests/test_make_build.py` runs `make -C <fixture> -f Makefile build` with an argv-logging `lake` stub and asserts: zero libraries (exit 0, `make build: 0 libraries; nothing to build`, stub not called); one library with `mathlib` in the manifest (`exe cache get` then `build --wfail <Lib>`); one library without it (no `cache get`); `LIB` unset (`build --wfail` with no target); no `lake` on PATH (make exits non-zero, GNU make reporting the recipe's exit 1 as its own exit 2, and stderr has `build: lake not found; install elan`). — GNU make exits 2 for any failed recipe, so the recipe's exit 1 is observable only through make's `Error 1` line and the message
- finding R28 (2026-12-04, reviewer A): DIFFERS — The Makefile wraps lake in `LAKE := env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE lake`, which matches. But test_lake_inherits_no_git_repository_variables overrides `decoys["GIT_DIR"] = ""`, so make runs with GIT_DIR set to the empty string, not a decoy path. Only the other three variables get decoy paths.
- R28 -> Every `lake` invocation in the `Makefile` runs under `env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE`, and `tests/test_make_build.py` runs `make build` with all four variables set to decoys (`GIT_DIR` set but empty, so a set-but-empty value is caught as present; the other three set to decoy paths) and asserts the `lake` stub's logged environment has none of the four variables. (A pre-push from a worktree exports `GIT_DIR`; on 2026-12-04 `lake` inherited it and rewrote the shared `.git` config's `remote.origin.url` to `leanprover-community/mathlib4`.) — an empty decoy also kills the `env GIT_DIR= lake` mutant, which a non-empty path decoy cannot distinguish from unsetting
- finding N2 (2026-12-04, reviewer A): VIOLATED — tests/test_workflows.py adds workflow-policy assertions that go beyond the R14/R16 shape: no continue-on-error or `if`, persist-credentials false, a pinned shellcheck, SHA-pinned uses and least-privilege permissions. Those fall inside sub-project B's workflow-policy tests, even though they are scoped to two workflows.
- N2 -> A adds no ci-gate, no required status checks and no repo-wide workflow-policy tests (sub-project B); it removes auto-merge rather than re-gating it. Tests that pin the shape of A's own `scripts.yml` and `ci.yml`, including that no step there swallows a failure, are in scope. — those assertions guard A's own lint fix (the ci.yml lint job installing the pinned tools) and A's two workflows only; repo-wide policy across every workflow stays with sub-project B
- finding R2 (2026-12-04, reviewer both): DIFFERS — check_project_list (scripts/check_project_readmes.py:231-253) requires README.md, CLAUDE.md and the workflow for each declared project and flags undeclared <Lib>.lean directories, orphan workflows and root rows, but never checks that a declared project's <project>/<Lib>.lean exists, so a [[lean_lib]] with a README, CLAUDE.md and workflow but no project directory holding <Lib>.lean passes stage 1 with exit 0 (no test removes <Lib>.lean from a declared project).
- R2 reviewed: fixed by "fix(spec): R2 requires each declared library's Lib.lean"; audit of all 9 R2 directions (lib to dir, dir to lib, lib/srcDir, README, CLAUDE.md, workflow missing and stray, root row missing and stray), 9 of 9 now have a failing-case test
- finding R9 (2026-12-04, reviewer both): DIFFERS — The requirement gives the first-diagnostic-line <detail> only to failed runs 'with no Lean error line' and requires every unmapped Lean error with its continuation lines otherwise, but _build/_exec_checked (scripts/check_project_readmes.py:824-839) always reports only _first_error_line for a failed make build or lake build --wfail, so a build that fails on a Lean error (e.g. Probe.Broken) reports one line without continuations, which test_broken_module_fails_the_build_with_leans_text pins (len(err.splitlines()) == 1); the lake env lean path does follow the amended rule.
- R9 -> In stage 2 the checker runs `make -C <root> -f <repository>/Makefile build LIB=<Lib>` for each library with cells and `lake build --wfail <Module>` for each cited module, and a non-zero exit of either, of `lake env lean`, or an error line that maps to no cell, makes it exit 1 with `check_project_readmes: cell resolution failed: <detail>`. For a failed `make build` or `lake build --wfail`, and for a `lake env lean` run that exits non-zero with no error line, `<detail>` is the first output line naming `error` or `warning` that is not a Lake `trace:` line, else the first non-empty line; for error lines of `lake env lean` on the generated `Check.lean` that map to no cell, `<detail>` is every such error with its continuation lines, joined with `; `, and the findings of cells that did map are printed as well. — the earlier amendment's wording extended the joined form to build failures; the checker reports a failed build by its first diagnostic line (the --wfail cause, as round 1 established) and joins only unmapped Check.lean errors, which test_broken_module_fails_the_build_with_leans_text and the mapped+unmapped test pin

## Spec alignment (2026-12-04)

- spec: docs/superpowers/specs/2026-12-03-project-layout-and-readme-standard-design.md
- anchor: 9cd6e7b4d02bb7ec302515747cdcba7d2ea08dbc
- in scope: R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28
- out of scope: none

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |
| R9 | both | DIFFERS | The requirement gives the first-diagnostic-line <detail> only to failed runs 'with no Lean error line' and requires every unmapped Lean error with its continuation lines otherwise, but _build/_exec_checked (scripts/check_project_readmes.py:824-839) always reports only _first_error_line for a failed make build or lake build --wfail, so a build that fails on a Lean error (e.g. Probe.Broken) reports one line without continuations, which test_broken_module_fails_the_build_with_leans_text pins (len(err.splitlines()) == 1); the lake env lean path does follow the amended rule. | - R9 -> In stage 2 the checker runs `make -C <root> -f <repository>/Makefile build LIB=<Lib>` for each library with cells and `lake build --wfail <Module>` for each cited module, and a non-zero exit of either, of `lake env lean`, or an error line that maps to no cell, makes it exit 1 with `check_project_readmes: cell resolution failed: <detail>`. For a failed `make build` or `lake build --wfail`, and for a `lake env lean` run that exits non-zero with no error line, `<detail>` is the first output line naming `error` or `warning` that is not a Lake `trace:` line, else the first non-empty line; for error lines of `lake env lean` on the generated `Check.lean` that map to no cell, `<detail>` is every such error with its continuation lines, joined with `; `, and the findings of cells that did map are printed as well. — the earlier amendment's wording extended the joined form to build failures; the checker reports a failed build by its first diagnostic line (the --wfail cause, as round 1 established) and joins only unmapped Check.lean errors, which test_broken_module_fails_the_build_with_leans_text and the mapped+unmapped test pin |

### Reviewed

- R4 reviewed: fixed by "fix(spec): require R4 subheadings under an empty section"; audit of both required subheadings (What it rests on, From math to Lean), 2 of 2 now reported under an empty parent section
- R2 reviewed: fixed by "fix(spec): R2 requires each declared library's Lib.lean"; audit of all 9 R2 directions (lib to dir, dir to lib, lib/srcDir, README, CLAUDE.md, workflow missing and stray, root row missing and stray), 9 of 9 now have a failing-case test

### Verifications

- V1: PASS. Red: `scripts` run 47446459892 at 10e4c3b (a deliberately broken lean-probe fixture cell) concluded `failure`; `StageTwoLeanTests` failed with `check_project_readmes: cell resolution failed: error: ...` (test_ordinary_and_protected_cells_resolve, test_project_flag_resolves_the_one_project, test_sorry_after_a_successful_run_is_rejected, test_wrong_module_names_the_actual_one). Green: run 47446762123 at 90fa340 (the revert) concluded `success` with a real `lake`. Both run URLs are in PR #3's body; https://github.com/brujack/math-proofs/actions/runs/47446459892 and https://github.com/brujack/math-proofs/actions/runs/47446762123
- V2: PASS (2026-12-04, master 4fc04e1, after PR #3 merged). With `command -v lake` empty (PATH `/usr/local/bin:/usr/bin:/bin`), `python3 scripts/check_project_readmes.py` printed `0 projects checked, 0 cells resolved` and exited 0.
