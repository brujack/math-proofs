# math-proofs project layout and README standard (sub-project A)

**Date:** 2026-12-03
**Status:** Draft

## Context

math-proofs is the Lean 4 + Mathlib sibling of `math`, and the operator's requirement is that it look like `math` structurally, with the same README structure and the same rigor. The bootstrap scaffold (commit 203a947, unpushed) is a generic single-library repo: one root `MathProofs.lean`, one `ci.yml`, a root README with no project tables, no README checker and no CLAUDE.md budget. None of math's structure is present.

Parity is split into four sub-projects, each with its own spec, plan and PR, in this order (operator decision, 2026-12-03):

- **A (this spec):** project layout, per-project CI, the README standard and its checker, the CLAUDE.md byte budget.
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

- A project directory is kebab-case (`fermat-little/`). Its Lake library name is the directory in UpperCamelCase (`FermatLittle`): each hyphen-separated part is capitalised and the hyphens removed.
- `lakefile.toml` declares one `[[lean_lib]]` per project with `name = "<Lib>"` and `srcDir = "<project>"`. The library root module is `<project>/<Lib>.lean`; supporting modules sit in `<project>/<Lib>/`.
- Each project directory holds `README.md` and `CLAUDE.md`.
- The root `MathProofs.lean` and its `[[lean_lib]]` are removed. `defaultTargets` lists every project library, so `lake build --wfail` with no target checks every proof.
- **The `[[lean_lib]]` entries are the only project list.** The checker derives the list from them and fails when a directory, README, CLAUDE.md, workflow or root README row disagrees.

### 2. Per-project CI

- `scripts/templates/project.yml` holds one workflow with two placeholders: `@PROJECT@` (the directory) and `@LIB@` (the library).
- `scripts/render_project_files.py --write` renders `.github/workflows/<project>.yml` for every project. Without `--write` it prints any project whose rendered file differs from the committed one and exits 1.
- Each project workflow runs on `pull_request` to `master` only, path-filtered to `<project>/**`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and its own workflow file. It has one `test` job: install the pinned, checksum-verified elan (as `ci.yml` does today), then run `make build LIB=<Lib>`.
- `make build` with no `LIB` builds every library. With `LIB=<Lib>` it runs `lake exe cache get`, then `lake build --wfail <Lib>`.
- `ci.yml` keeps lint and secret-scan. Its `test` job is removed, and its project build moves to the project workflows.
- **`ci.yml`'s `auto-merge` job is removed in A.** A job in `ci.yml` cannot `needs:` a job in another workflow file, and the repo has no required status checks until B adds ci-gate. So `gh pr merge --auto` would merge a PR whose project build failed. Between A and B, the operator merges by hand. B restores auto-merge behind ci-gate, as in math.

### 3. READMEs

A project README has, before its first `##`, the H1 (the directory name), the project's CI badge (`badge.svg?event=pull_request` of `<project>.yml`), a one-paragraph summary and a link to `../README.md`. Its `##` headings are exactly, in order:

1. `## What it proves`: the theorem in mathematical notation, and the Lean statement in a `lean` code block.
2. `## Quick start`: the build command (`lake build <Lib>`) and the expected `#print axioms` output.
3. `## The mathematics`: the paper proof. It contains a `### What it rests on` heading listing each Mathlib result the proof cites.
4. `## The proof in Lean`: how the formal proof is organised. It contains a `### From math to Lean` table.
5. `## Axioms`: the exact `#print axioms` output for the headline theorem.
6. `## Statement fidelity`: the sanity examples, the counterexample for each hypothesis, and the Mathlib statement match where Mathlib has the result.
7. `## Build and test`
8. `## References`

The `### From math to Lean` table has columns `Step | Mathematics | Lean`. A `Lean` cell is `—` or `` `<path>:<Name>` ``, where `<path>` is a `.lean` file under the project directory, relative to that directory, and `<Name>` a fully qualified declaration name.

The root README's `##` headings are, in order: `## Projects`, `## Quick Reference`, `## Development Setup`, `## Architectural Decisions`, `## License`. `## Projects` holds one `###` heading per topic, each with a table `Project | Theorem | CI`, one row per project, the project cell linking `<project>/README.md`.

### 4. Checker

`scripts/check_project_readmes.py` (Python stdlib only) is ported from math's checker of the same name. It keeps math's structural checks, adapted to the headings above: the fixed `##` headings and their order, the badge before the first `##`, relative links that resolve inside the repository, and a References entry carrying an OEIS A-number, a DOI, an arXiv id or an ISBN. It adds:

- **The project list check.** The set of `[[lean_lib]]` names equals the set of project directories mapped through the naming rule, and each project has a README, a CLAUDE.md, a workflow file and exactly one root README row.
- **Lean resolution of cells.** For every non-`—` cell, the checker confirms `<path>` exists, then writes `.lake/readme-check/Check.lean` holding one `import` of each cited module and one `#check @<Name>` per cell. It runs `lake env lean .lake/readme-check/Check.lean` and maps each `error` line back to the README cell that produced it. A missing name fails with `<project>/README.md: From math to Lean cell <path>:<Name> does not resolve: <Lean's error line>`.
- **Exit codes:** 0 clean, 1 findings, 2 a usage error or `lake` not on PATH (`check_project_readmes: lake not found; cells cannot be resolved`). Exit 2 is a failure: the checker fails closed.

The module for an import is the cell's path with `.lean` removed and `/` replaced by `.`. Cells are resolved in the libraries already built by `make build`, so the checker runs after a build.

### 5. Tests

- `tests/test_check_project_readmes.py` runs the checker against fixture trees built in a temporary directory. It covers each heading, badge, link and reference rule (pass and fail), the project-list mismatches (missing README, missing workflow, stray directory, extra root row) and the naming rule.
- For cell resolution it uses a committed fixture Lake project under `tests/fixtures/lean-probe/` that depends on core Lean only (no Mathlib). The fixture declares one ordinary and one `protected` theorem. It covers: a present cell (pass), a missing name (fail, message names the cell), a path that does not exist (fail), and `lake` absent from PATH (exit 2).
- `tests/test_project_readmes.py` runs the checker over the real tree, one subtest per project. **With zero projects (the state after A) it must say so:** it asserts the project list is empty and prints `0 projects checked`, so a vacuous pass is visible, never silent.
- `tests/test_render_project_files.py` renders into a temporary directory and fails on any difference from the committed workflows.
- Root Python is linted with ruff and type-checked with pyright, both pinned in `requirements-dev.txt` at math's pins (`ruff==0.17.4`, `pyright==1.1.411`). `make test-python` runs `python3 -m unittest discover -s tests`.

### 6. CLAUDE.md byte budget

`scripts/claude_md_budget.py` and its test are ported from math. The root CLAUDE.md is capped at 30,000 bytes. `scripts/pre-push` refuses a pushed commit that takes the root CLAUDE.md past the cap.

### 7. Pre-push

The scaffold's pre-push runs `make test` on every push, which builds every proof. A gives it math's README trigger: when a pushed range touches a `README.md`, a `.lean` file, `docs/`, `lakefile.toml` or `LICENSE`, it runs `make build`, then `python3 -m unittest tests.test_project_readmes`. Making the full hook behave like math's (docs-only skips, the other gated suites) is sub-project B.

### 8. ADRs

- ADR-0001: Lean 4 with Mathlib, the toolchain pin policy (Lean and Mathlib move together in one PR, Mathlib pinned to a commit, the 14-day cooldown), and `--wfail` as the proof check.
- ADR-0002: one project per headline theorem, the eight-section README standard and its Lean-resolved checker.

## Measurements

- `#check @Name` under `lake env lean` exits 0 when every name resolves and 1 when one does not, with `bad.lean:3:8: error(lean.unknownIdentifier): Unknown identifier `Fix.missing``. A `protected` theorem resolved by its full name. Measured 2026-12-03 in a throwaway `ubuntu:24.04` container, Lean 4.36.0, elan 4.4.0, on a two-theorem fixture with no Mathlib. The population is core Lean only: a Mathlib-importing module was not measured.
- `lake build --wfail` exits 1 on a `sorry` and plain `lake build` exits 0. Measured at bootstrap, same container setup, against the scaffold with Mathlib at fc4f59e.

## Requirements

- **R1.** `lakefile.toml` declares one `[[lean_lib]]` per project, with `name` equal to the project directory in UpperCamelCase and `srcDir` equal to the directory; the root `MathProofs` library and `MathProofs.lean` are removed.
- **R2.** `scripts/check_project_readmes.py` exits 1 and names the mismatch when the `[[lean_lib]]` names, the project directories, the project READMEs, the project CLAUDE.md files, the `.github/workflows/<project>.yml` files and the root README project rows do not correspond one to one.
- **R3.** A project README's `##` headings are, in order: `What it proves`, `Quick start`, `The mathematics`, `The proof in Lean`, `Axioms`, `Statement fidelity`, `Build and test`, `References`; the checker exits 1 on any other set or order.
- **R4.** The checker requires `### What it rests on` under `## The mathematics` and `### From math to Lean` under `## The proof in Lean`, and exits 1 when either is missing.
- **R5.** The root README's `##` headings are, in order: `Projects`, `Quick Reference`, `Development Setup`, `Architectural Decisions`, `License`; the checker exits 1 on any other set or order.
- **R6.** A project README must carry its CI badge, the `badge.svg?event=pull_request` image of `.github/workflows/<project>.yml`, before its first `##`; the checker exits 1 without it.
- **R7.** Every References entry must contain an OEIS A-number, a DOI, an arXiv id or an ISBN; the checker exits 1 on an entry with none.
- **R8.** Every non-`—` `Lean` cell of a `### From math to Lean` table is resolved by running `lake env lean` on a generated file containing `#check @<Name>`; an unresolved name makes the checker exit 1 with the message `<project>/README.md: From math to Lean cell <path>:<Name> does not resolve: <Lean's error line>`.
- **R9.** The checker exits 2 with `check_project_readmes: lake not found; cells cannot be resolved` when `lake` is not on PATH.
- **R10.** `scripts/render_project_files.py --write` renders `.github/workflows/<project>.yml` from `scripts/templates/project.yml` for every project, substituting only `@PROJECT@` and `@LIB@`; without `--write` it exits 1 and names each project whose committed workflow differs.
- **R11.** Each project workflow triggers only on `pull_request` to `master`, with `paths:` exactly `<project>/**`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and `.github/workflows/<project>.yml`, and its `test` job runs `make build LIB=<Lib>` after installing elan 4.4.0 verified against sha256 `0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2`.
- **R12.** `make build LIB=<Lib>` runs `lake exe cache get` then `lake build --wfail <Lib>`; `make build` without `LIB` runs `lake build --wfail` with no target.
- **R13.** `tests/test_check_project_readmes.py` resolves cells against the committed fixture `tests/fixtures/lean-probe/`, which depends on core Lean only, and covers a resolving cell, a missing name, a missing path and `lake` absent from PATH.
- **R14.** `tests/test_project_readmes.py` prints `0 projects checked` and passes when `lakefile.toml` declares no project library.
- **R15.** `scripts/claude_md_budget.py` fails when the root `CLAUDE.md` exceeds 30,000 bytes, and `scripts/pre-push` refuses a pushed commit that takes it past that cap.
- **R16.** `scripts/pre-push` runs `make build` then `python3 -m unittest tests.test_project_readmes` when the pushed range touches a `README.md`, a `.lean` file, `docs/`, `lakefile.toml` or `LICENSE`.
- **R17.** `requirements-dev.txt` pins `ruff==0.17.4` and `pyright==1.1.411`, and `make lint` runs ruff over every tracked `.py` file.
- **R18.** `docs/adr/0001-*.md` records Lean 4 with Mathlib and the toolchain pin policy, and `docs/adr/0002-*.md` records the project layout and the README standard; `docs/adr/README.md` indexes both.
- **R19.** `.github/workflows/ci.yml` has no `auto-merge` job and no job that runs `gh pr merge`.
- **V1.** In CI on the A PR, the fixture-resolution tests run with a real `lake` and pass, and a deliberately broken fixture cell turns them red (the positive control, run once and recorded in the PR body).
- **V2.** After A merges, `python3 scripts/check_project_readmes.py` over the real tree exits 0 and reports `0 projects checked`.
- **N1.** No proof, no `.lean` file outside `tests/fixtures/lean-probe/`, and no project directory lands in A.
- **N2.** A adds no ci-gate, no required status checks and no workflow-policy tests (sub-project B); it removes auto-merge rather than re-gating it.
- **N3.** A adds no axiom gate and no statement-fidelity tooling (sub-project C).
- **N4.** The checker does not parse Lean source to resolve names; resolution is Lean's alone.
