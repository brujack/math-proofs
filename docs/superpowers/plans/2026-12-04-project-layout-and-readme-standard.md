# Project Layout and README Standard (sub-project A) Implementation Plan

> **Status: DONE** — merged as 4fc04e1 (PR #3, 2026-12-04).

spec: docs/superpowers/specs/2026-12-03-project-layout-and-readme-standard-design.md

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Give math-proofs math's structure: one Lake library per project, a two-stage README checker whose cells Lean resolves, per-project CI rendered from one template, a `scripts.yml` for the repo's own Python, a CLAUDE.md byte budget, and a path-aware pre-push, with zero projects on the real tree.

**Architecture:** `scripts/check_project_readmes.py` is the single parser of `lakefile.toml` and `lake-manifest.json` (stdlib `tomllib`, `json`); `make build`, the render script and the pre-push planner all ask it. Stage 1 is pure Python; stage 2 builds through `make build`, then generates `.lake/readme-check/Check.lean` and lets `lake env lean` resolve every cell. Every `lake` subprocess, from the Makefile or the checker, runs with the four `GIT_*` variables removed.

**Tech Stack:** Python 3 stdlib (checker), unittest, ruff 0.17.4, pyright 1.1.411, PyYAML 6.0.3 (tests only), GNU make, bash, Lean 4.36.0 via elan 4.4.0, GitHub Actions.

## Global Constraints

- Prerequisite: math-proofs PR #2 (`ci/harden-checkout`, owned by the math-proofs session) is merged before Phase 2 starts. Branch `feat/project-layout` from that `origin/master` in worktree `.worktrees/project-layout`. Until R28 is in the branch, never push from the worktree: a worktree pre-push exports `GIT_DIR` and `lake` rewrote the shared `.git` config on 2026-12-04.
- Port sources are math at commit `ab38252` (the sibling `math` checkout): read the file there, copy what the task names, change only what the task names.
- Root Python runs from `.venv` (created in Task 1): prefix every gate with `PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH"`. Host pyright is 1.1.414 and host ruff 0.17.5, which differ from the pins: never use them.
- Pins: `ruff==0.17.4`, `pyright==1.1.411`, `pyyaml==6.0.3`; elan 4.4.0, sha256 `0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2`; `actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7`; `actions/setup-python@6d4fd22b20465ccc0f7354476588e8df7c9ca0e0 # v7` with `python-version: "3.14"`.
- Every subprocess that runs `lake` or `make build` strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR`, `GIT_INDEX_FILE` (R28 for the Makefile; the same rule for the checker and the hook).
- Exit codes of the checker: 0 clean, 1 findings, 2 usage error or lake missing with cells. Success line: `<n> projects checked, <m> cells resolved`.
- `DASH` is U+2014 `—`. A project directory is kebab-case; its library is UpperCamelCase (`fermat-little` → `FermatLittle`).
- Stage-2 tests: lake absent and `CI` unset → skip with `stage-2 tests skipped: lake not found (install elan)`; `CI` present in the environment with any value → fail. Presence, not truthiness.
- The full suite (`make test`) runs in well under the 600 s Bash cap after Task 3 (0 libraries on the real tree, so `build` does not fetch Mathlib). Wave members run scoped gates only; the orchestrator runs `make test` once at each wave close.
- No `.lean` file outside `tests/fixtures/lean-probe/` (N1). No ci-gate, required-check or workflow-policy work (N2). No axiom or statement-fidelity tooling (N3). The checker never parses Lean declarations (N4).

## Verification Planning

- Session-level command: `PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" CI=true make test` in the worktree. Expected: ruff and shellcheck clean, every unittest passes with none skipped (CI=true forbids the stage-2 and pyright skips), `make build: 0 libraries; nothing to build`.
- `python3 scripts/check_project_readmes.py` on the real tree with `lake` removed from PATH: exit 0, `0 projects checked, 0 cells resolved` (V2, run after merge too).
- `python3 scripts/render_project_files.py` exits 0 (no projects, no drift).
- Edge cases that must be exercised: one-project fixture reports `1 projects checked`; stale-artifact `sorry` fails stage 2; `GIT_DIR` decoy never reaches the `lake` stub; `--project nope` exits 2; each of the five import forms fails across projects.
- V1 (CI): the A PR's `scripts.yml` run is green with real lake; one pushed-and-reverted broken fixture cell turns it red. Both run URLs go in the PR body.

---

### Task 1: Root Python tooling

```yaml-task
id: 1
description: Pin ruff, pyright and pyyaml, add a root pyright config, port the pyright scope test, and add lint-python and test-python make targets
role: executor
model: sonnet
tdd: required
requirements: [R22]
acceptance:
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" CI=true python3 -m unittest tests.test_root_pyright_scope'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" make lint'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" CI=true make test-python'
    exit_code: 0
max_retries: 3
files_touched: [requirements-dev.txt, pyrightconfig.json, ruff.toml, .gitignore, Makefile, tests/test_root_pyright_scope.py]
depends_on: []
```

**Files:** `requirements-dev.txt` holds exactly `pyright==1.1.411`, `pyyaml==6.0.3`, `ruff==0.17.4`. `pyrightconfig.json` and `ruff.toml` are copied from math's root files verbatim. `.gitignore` gains `.venv/` beside `.lake/`. Create the venv: `python3 -m venv .venv && .venv/bin/pip install -r requirements-dev.txt`.

`tests/test_root_pyright_scope.py`: port math's file. Keep the engine-pin check reading `requirements-dev.txt`, the `SKIP_LINE` skip when pyright is absent and `CI` is unset, and the presence rule (`"CI" in os.environ` fails). Drop assertions about math-only paths (`typings/`, sub-project configs). Run its RED step first: with the venv off PATH and `CI=true` it must fail.

Makefile (keep PR #2's `GIT_*` changes and every existing target):

```make
RUFF := $(shell command -v ruff 2>/dev/null)
NOGIT := env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE
lint: lint-shell lint-python
lint-python:   # ruff absent: CI set -> exit 1, else print skip line naming `pip install -r requirements-dev.txt`, exit 0
	ruff check . && $(NOGIT) git ls-files -z '*.py' | xargs -0 -r ruff format --check
test-python:
	$(NOGIT) python3 -m unittest discover -s tests -p 'test_*.py'
test: lint test-make test-python build   # PR #2's test-make stays until Task 3 ports it
```

PR #2 defines `LAKE := env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE lake` and `test-make` (runs `tests/make-build-git-env.sh`); keep both untouched here.

**Interfaces:** Produces `make lint-python`, `make test-python`, `.venv` with the pinned tools, `NOGIT` make variable.

### Task 2: Checker core — lakefile, project list, CLI skeleton

```yaml-task
id: 2
description: Create check_project_readmes.py with lakefile and manifest parsing, the naming rule, the project-list correspondence check, the CLI flags and the count line
role: executor
model: sonnet
tdd: required
requirements: [R2, R26]
acceptance:
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" python3 -m unittest tests.test_check_project_readmes'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" ruff check scripts/check_project_readmes.py tests/test_check_project_readmes.py'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" pyright scripts/check_project_readmes.py tests/test_check_project_readmes.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/check_project_readmes.py, tests/test_check_project_readmes.py]
depends_on: [1]
```

**Files:** `scripts/check_project_readmes.py`, stdlib only, `#!/usr/bin/env python3`. Copy from math's checker the generic helpers `_lines`, `_fence_flags`, `_prose`, `_headings`, `_section`, `_raw_links`, `_link_failure`, `_check_links`, `_is_separator_row`, `_EntryCollector`, `_reference_entries`, `_split_row`, `_table_rows`, plus `LINK_RE`, `SCHEME_RE`, `REFERENCE_ID_RE`, `SEPARATOR_CELL_RE`, `DASH`. Drop everything Rust- or Python-symbol specific.

This task adds:

- `lib_name(project: str) -> str`, and `PROJECT_RE = ^[a-z0-9]+(-[a-z0-9]+)*$`.
- `declared_libs(root: Path) -> list[tuple[str, str]]`: `(lib, srcDir)` from `[[lean_lib]]` via `tomllib`. A missing lakefile → `[]`.
- `manifest_has_mathlib(root) -> bool`: `json`, any package named `mathlib`; a missing manifest → False.
- `check_project_list(root) -> list[str]`, findings for:
  - a lib whose `srcDir` differs from the kebab form of its name;
  - a top-level kebab-case dir holding `<Lib>.lean` that is not declared;
  - a declared project missing `README.md`, `CLAUDE.md` or `.github/workflows/<project>.yml`;
  - a workflow `.github/workflows/<kebab>.yml` with no project. Exclude `ci.yml` and `scripts.yml`.
- `main(argv, root=REPO_ROOT) -> int`, argparse with `--root`, `--stage {1,2}` (default both), `--project`, `--list-libs`, `--manifest-has-mathlib`:
  - `--list-libs` prints one lib per line and exits 0;
  - `--manifest-has-mathlib` exits 0 or 1;
  - an undeclared `--project` exits 2 with `check_project_readmes: --project <name> is not a declared project`;
  - findings print one per line and exit 1;
  - success prints `<n> projects checked, <m> cells resolved`.

Tests use a `RepoCase` that builds fixture trees in `tempfile.TemporaryDirectory`. Cover:

- one passing and one failing case per mismatch above, with each finding text asserted;
- the scaffold lakefile, where `--list-libs` prints exactly `MathProofs` (a naive grep counts 3);
- a manifest with mathlib (exit 0) and one without (exit 1);
- R18's first clause: a one-project tree prints `1 projects checked, 0 cells resolved` under `--stage 1`.

**Interfaces:** Produces `declared_libs`, `lib_name`, `manifest_has_mathlib`, `check_project_list`, `main`, and the `RepoCase.write(rel, text)` and `RepoCase.project(name)` test helpers. `project` writes a minimal valid project.

### Task 3: `make build` from the checker, `GIT_*` stripped, root library removed

```yaml-task
id: 3
description: Rewrite make build to take libraries and the Mathlib test from the checker with GIT_* stripped around lake, remove the root MathProofs library, and test every build path with an argv- and env-logging lake stub
role: executor
model: sonnet
tdd: required
requirements: [R1, R15, R27, R28]
parallel_group: wave-2
acceptance:
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" python3 -m unittest tests.test_make_build'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" make build'
    exit_code: 0
    stdout_match: 'make build: 0 libraries; nothing to build'
  - cmd: 'test ! -e MathProofs.lean'
    exit_code: 0
max_retries: 3
files_touched: [Makefile, lakefile.toml, MathProofs.lean, tests/test_make_build.py, tests/make-build-git-env.sh]
depends_on: [2]
```

**Files:** Delete `MathProofs.lean` and the `[[lean_lib]] MathProofs` block, and set `defaultTargets = []`. The Mathlib `[[require]]`, `[leanOptions]` and their comments stay.

Makefile `build` (the comment on `--wfail` stays):

```make
REPO_DIR := $(dir $(lastword $(MAKEFILE_LIST)))   # first line after SHELL, before any include
CHECKER := python3 -I $(REPO_DIR)scripts/check_project_readmes.py --root .
build:
	@libs="$$($(CHECKER) --list-libs)" || exit 1; \
	if [[ -z "$${libs}" ]]; then printf 'make build: 0 libraries; nothing to build\n'; exit 0; fi; \
	command -v lake >/dev/null 2>&1 || { printf 'build: lake not found; install elan (the toolchain comes from lean-toolchain)\n' >&2; exit 1; }; \
	if $(CHECKER) --manifest-has-mathlib; then $(LAKE) exe cache get || exit 1; fi; \
	$(LAKE) build --wfail $(LIB)
```

`tests/test_make_build.py`: each case writes a fixture tree (lakefile, manifest) to a temp dir and copies `scripts/check_project_readmes.py` beside it. Use a `lake` stub at `<tmp>/bin/lake` that appends `argv` and the sorted names of any set `GIT_*` variable to a log. Run `make -C <fixture> -f <repo>/Makefile build` with `PATH=<tmp>/bin:/usr/bin:/bin`. Cases, all from R27:

- zero libraries: the line is printed and the log is absent;
- mathlib in the manifest: `exe cache get`, then `build --wfail Foo` with `LIB=Foo`;
- no mathlib: no `cache get`;
- `LIB` unset: `build --wfail` with no target;
- no lake on PATH: exit 1, stderr `build: lake not found; install elan`.

R28: port PR #2's `tests/make-build-git-env.sh` into this file and delete the bash file and the `test-make` target in this task (`test: lint test-python build`), never keeping both. Keep its semantics: decoys for all four `GIT_*` variables, a one-library mathlib fixture so the stub must run at least 2 times (positive control), and failure naming each variable that reached the stub. Every `lake` call stays on `$(LAKE)`. RED first: the case must fail when any single `-u` is removed from `LAKE` (check each of the four).

**Interfaces:** Consumes `--list-libs`, `--manifest-has-mathlib` (Task 2), `LAKE` (PR #2). Produces `make build [LIB=<Lib>]`.

### Task 4: Checker stage 1 — README structure, cells, imports

```yaml-task
id: 4
description: Add stage-1 README checks (project and root headings, badge, references, links, cell grammar, empty table, cell path) and the cross-project import rule in every module-system form
role: executor
model: sonnet
tdd: required
requirements: [R3, R4, R5, R6, R7, R11, R24, R25]
parallel_group: wave-2
acceptance:
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" python3 -m unittest tests.test_check_project_readmes'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" ruff check scripts/check_project_readmes.py tests/test_check_project_readmes.py'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" pyright scripts/check_project_readmes.py tests/test_check_project_readmes.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/check_project_readmes.py, tests/test_check_project_readmes.py]
depends_on: [2]
```

**Files:**

- `PROJECT_HEADINGS = ("What it proves", "Quick start", "The mathematics", "The proof in Lean", "Axioms", "Statement fidelity", "Build and test", "References")`.
- `REQUIRED_SUBHEADINGS = {"The mathematics": "What it rests on", "The proof in Lean": "From math to Lean"}`.
- `ROOT_HEADINGS = ("Projects", "Quick Reference", "Development Setup", "Architectural Decisions", "License")`.
- Badge before the first `##`: `.github/workflows/<project>.yml/badge.svg?event=pull_request` (port the shape of math's `CI_BADGE`).
- References use math's `REFERENCE_ID_RE` (OEIS, DOI, arXiv, ISBN), applied to every entry.
- Root `## Projects`: `###` topics, tables `Project | Theorem | CI`, the project cell links `<project>/README.md`; a row naming an undeclared project is a finding. Zero projects with an empty `## Projects` passes.
- Cell grammar regex: ``^`([^`:\s]+\.lean):([A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*)`$`` or exactly `—`.
  - R24 message: ``<project>/README.md: From math to Lean cell is neither — nor `<path>:<Name>`: <cell>``.
  - R25 message: `<project>/README.md: From math to Lean table cites no Lean declaration`.
  - A cell path that does not exist under `<project>/` is a finding.
- `IMPORT_RE = ^\s*((?:public|meta|private)\s+)*import\s+(all\s+)?([\w.']+)`, applied to lines before the first non-header line (after an optional `module` line and comments). A module whose first component is another project's lib is a finding.

Tests: one passing and one failing case per rule, each asserting the exact message. Cover:

- a wrong heading order and a missing `###`;
- a missing badge and a reference with no id;
- a bare name, `-` for `—`, and an empty table;
- a missing cell path;
- one cross-project case per form: `import`, `public import`, `meta import`, `private import`, `import all`;
- a passing own-project and Mathlib import;
- a root README with a stray row.

**Interfaces:** Produces `check_project(root, project) -> list[str]`, `check_root(root) -> list[str]`, and `cells(root, project) -> list[tuple[str, str]]` (path, Name; non-`—` only), for Task 5.

### Task 5: Lean-probe fixture and stage 2

```yaml-task
id: 5
description: Add the core-Lean lean-probe fixture and stage-2 cell resolution through make build, per-module builds and a generated Check.lean, with GIT_* stripped and lake-presence rules
role: executor
model: sonnet
tdd: required
requirements: [R8, R9, R10, R17, R18]
parallel_group: wave-3
acceptance:
  - cmd: 'PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" CI=true python3 -m unittest tests.test_check_project_readmes'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" ruff check scripts/check_project_readmes.py tests/test_check_project_readmes.py'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" pyright scripts/check_project_readmes.py tests/test_check_project_readmes.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/check_project_readmes.py, tests/test_check_project_readmes.py, tests/fixtures/lean-probe/lakefile.toml, tests/fixtures/lean-probe/lake-manifest.json, tests/fixtures/lean-probe/lean-toolchain, tests/fixtures/lean-probe/Probe.lean, tests/fixtures/lean-probe/Probe/A.lean, tests/fixtures/lean-probe/Probe/B.lean, tests/fixtures/lean-probe/Probe/Broken.lean]
depends_on: [3, 4]
```

**Fixture:**

- `lakefile.toml`: `name = "probe"`, `defaultTargets = ["Probe"]`, `[[lean_lib]] name = "Probe"`.
- `lake-manifest.json`: version 7, `packages: []`, `name: "probe"`. Generate it with `lake update` in a scratch copy, then commit that file.
- `lean-toolchain` is a copy of the root's.
- `Probe.lean` holds `import Probe.A` only.
- `Probe/A.lean` holds `theorem Probe.a : 1 + 1 = 2 := rfl` and `protected theorem Probe.A.p : 2 + 2 = 4 := rfl`.
- `Probe/B.lean` holds `import Probe.A` and `theorem Probe.b : Probe.a = Probe.a := rfl`.
- `Probe/Broken.lean` holds `theorem Probe.broken : (1 : Nat) = 2 := rfl`.

**Stage 2** (skipped by `--stage 1`; `--project` narrows it to one project):

1. Collect the cells.
2. With none, never touch lake.
3. If lake is absent, exit 2 with `check_project_readmes: lake not found; cells cannot be resolved`.
4. For each lib with cells, run `make -C <root> -f <REPO_ROOT>/Makefile build LIB=<Lib>`.
5. For each cited module (`<path>` minus `.lean`, `/`→`.`), run `lake build --wfail <Module>`.
6. Write `<root>/.lake/readme-check/Check.lean`:
   - `import Lean` and one `import` per module;
   - `set_option autoImplicit false`;
   - an `open Lean in def expectModule (cell : String) (decl mod : Name) : CoreM Unit`. If `(← getEnv).getModuleIdxFor? decl` is `none`, throw `cell <cell>: unknown declaration`. Otherwise compare the module name at that index (`env.header.moduleNames`) with `mod` and throw `cell <cell>: declared in <actual>`.
   - one `#eval expectModule "<Module>:<Name>" `<Name> `<Module>` line per cell.
7. Run `lake env lean .lake/readme-check/Check.lean` from `<root>`. Map `Check.lean:<line>:` errors to cells, giving `<project>/README.md: From math to Lean cell <path>:<Name> does not resolve: <msg>`.
8. Any other non-zero exit, or an unmapped error, gives `check_project_readmes: cell resolution failed: <first error line>`.

Every subprocess gets `env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}`. The Lean API spelling of step 6 was measured on 4.36.0 on 2026-12-03. Adjust the spelling only, never what is checked.

**Tests** (every stage-2 case uses `shutil.copytree` of the fixture into a temp dir first): a resolving cell (ordinary and protected), a missing name (`unknown declaration`), a wrong module (`declared in Probe.A`), a missing path (stage 1), a `Probe.Broken` cell (`cell resolution failed` plus Lean's error text naming `Broken.lean`), a `sorry` appended to the copy's `Probe/A.lean` after one successful run (`declaration uses 'sorry'`), lake absent with cells (exit 2), lake absent without cells (exit 0). The two lake-absent cases run with `PATH` stripped of lake and are never skipped. Others follow the skip/fail rule in Global Constraints. Also cover:

- R18: a one-project tree on the fixture, `--project` → `1 projects checked`, `>= 1 cells resolved`; undeclared `--project` → exit 2;
- the fixture `lean-toolchain` equals the root's;
- a `GIT_DIR` decoy is absent from the subprocess env (patch `subprocess.run`).

**Interfaces:** Consumes Task 3's `make build`, Task 4's `cells`. Produces full `main` stage 2.

### Task 6: Project workflow template, renderer, install-elan action

```yaml-task
id: 6
description: Add the shared install-elan composite action, the project workflow template and render_project_files.py with a drift test over a two-library fixture
role: executor
model: sonnet
tdd: required
requirements: [R12, R13]
parallel_group: wave-2
acceptance:
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" python3 -m unittest tests.test_render_project_files'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" python3 scripts/render_project_files.py'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" ruff check scripts/render_project_files.py tests/test_render_project_files.py'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" pyright scripts/render_project_files.py tests/test_render_project_files.py'
    exit_code: 0
max_retries: 3
files_touched: [.github/actions/install-elan/action.yml, scripts/templates/project.yml, scripts/render_project_files.py, tests/test_render_project_files.py]
depends_on: [2]
```

**Files:**

- `install-elan/action.yml`: a composite action holding the scaffold's `ci.yml` elan step verbatim (`ELAN_VER`, `ELAN_SHA256`, `sha256sum -c`, `elan-init -y --default-toolchain none`, `GITHUB_PATH`). Use `shell: bash`.
- `scripts/templates/project.yml`:
  - `name: @PROJECT@`;
  - `on: pull_request: branches: [master]` with `paths:` exactly R13's list, `@PROJECT@` substituted;
  - `permissions: contents: read`;
  - one `test` job: checkout (pinned), `./.github/actions/install-elan`, `make build LIB=@LIB@`, `python3 scripts/check_project_readmes.py --project @PROJECT@`.
- `render_project_files.py [--write] [--root]` uses `declared_libs` from the checker (import via `sys.path`). It substitutes only `@PROJECT@` and `@LIB@`. Without `--write` it prints `drift: .github/workflows/<project>.yml` per difference (missing counts) and exits 1. It exits 0 with zero projects.

**Tests:** a two-library fixture lakefile (`euclid`/`Euclid`, `fermat-little`/`FermatLittle`):

- `--write` renders both, and the output equals the template with the two substitutions;
- an edited workflow shows drift with exit 1;
- a missing workflow shows drift;
- no `@` placeholder survives;
- parsed with `yaml.safe_load`, `paths` equals R13's list exactly.

RED first: the drift case must fail before the renderer exists.

**Interfaces:** Consumes `declared_libs`. Produces `.github/actions/install-elan` (Task 7 uses it).

### Task 7: `scripts.yml` and `ci.yml`

```yaml-task
id: 7
description: Add scripts.yml (lint and make test-python with CI=true after install-elan and the pinned Python tools) and remove ci.yml's test and auto-merge jobs, with a YAML test pinning both
role: executor
model: sonnet
tdd: required
requirements: [R14, R16]
parallel_group: wave-3
acceptance:
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" python3 -m unittest tests.test_workflows'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" ruff check tests/test_workflows.py'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" pyright tests/test_workflows.py'
    exit_code: 0
max_retries: 3
files_touched: [.github/workflows/scripts.yml, .github/workflows/ci.yml, tests/test_workflows.py]
depends_on: [6]
```

**Files:**

`scripts.yml`:

- `on: pull_request: branches: [master]` with `paths:` exactly R14's list, in that order: `scripts/**`, `tests/**`, `**/README.md`, `**/CLAUDE.md`, `docs/**`, `LICENSE`, `**/*.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `requirements-dev.txt`, `.github/workflows/**`, `.github/actions/**`;
- `permissions: {}`, and job `test` with `contents: read`;
- steps, in order:
  1. checkout;
  2. the pinned shellcheck step copied from `ci.yml`;
  3. `./.github/actions/install-elan`;
  4. setup-python 3.14;
  5. `pip install -r requirements-dev.txt`;
  6. `make lint`;
  7. `make test-python` with `env: CI: "true"`.

`ci.yml`: delete the `test` and `auto-merge` jobs, and the lint job's `make test-make` step that PR #2 added (Task 3 moved that test into `make test-python`, which `scripts.yml` runs). Keep the rest of `lint` and all of `secret-scan` byte-identical.

**`tests/test_workflows.py`** (pyyaml; note that YAML loads the `on` key as `True`):

- `scripts.yml` paths equal the list above;
- the trigger is `pull_request` only;
- `make test-python` runs with `CI` set;
- the install-elan step precedes it;
- `ci.yml`'s jobs are exactly `{lint, secret-scan}`;
- no step in `ci.yml` runs `gh pr merge` (R16). The assertions cover `scripts.yml` and `ci.yml` only: repo-wide workflow-policy tests are sub-project B (N2).

RED first against the current `ci.yml`.

**Interfaces:** None downstream.

### Task 8: CLAUDE.md byte budget

```yaml-task
id: 8
description: Port claude_md_budget.py and its test from math with the 30,000-byte ceiling and ADR-0002 as the amendment path
role: executor
model: sonnet
tdd: required
requirements: [R20]
parallel_group: wave-2
acceptance:
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" python3 -m unittest tests.test_claude_md_budget'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" python3 scripts/claude_md_budget.py HEAD'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" ruff check scripts/claude_md_budget.py tests/test_claude_md_budget.py'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" pyright scripts/claude_md_budget.py tests/test_claude_md_budget.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/claude_md_budget.py, tests/test_claude_md_budget.py]
depends_on: [2]
```

**Files:** Copy both from math. Change three things:

- `ADR_PATH = "docs/adr/0002-project-layout-and-readme-standard.md"`;
- the remedy names `ai-config/docs/knowledge/math-*.md` with the `math-` prefix, since ai-config's fleet list rejects `math-proofs-*`;
- the docstrings, which drop math-only history.

`CEILING = 30_000` is unchanged. The tests' fixture repos keep `unset GIT_DIR …` (core.md git-workflow-042) as math's do.

**Interfaces:** Produces `scripts/claude_md_budget.py <rev>` (exit 0, 1 or 2) for Task 9.

### Task 9: Path-aware pre-push

```yaml-task
id: 9
description: Replace the pre-push trigger with a tested planner that maps the pushed range to stage-1, per-project stage-2 and test-python actions, add the CLAUDE.md budget refusal, and strip GIT_* around every make and checker call
role: executor
model: sonnet
tdd: required
requirements: [R20, R21]
parallel_group: wave-4
acceptance:
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" python3 -m unittest tests.test_pre_push_plan'
    exit_code: 0
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" make lint'
    exit_code: 0
max_retries: 3
files_touched: [scripts/pre-push, scripts/pre_push_plan.py, tests/test_pre_push_plan.py]
depends_on: [5, 7, 8]
```

**Files:** `scripts/pre_push_plan.py --lakefile <file>` reads changed paths on stdin and prints one action per line, deduplicated, in this order: `stage1`, `stage2 <project>`…, `test-python`.

- `stage1` when any path is a `README.md`, a `CLAUDE.md` or a `.lean` file, or is under `docs/` or `.github/workflows/`, or is `lakefile.toml` or `LICENSE`.
- `stage2 <p>` for each top-level dir of a `.lean` or `README.md` path that the given lakefile declares (through `declared_libs` and the naming rule). Every declared project gets one when the range touches `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`.
- `test-python` for `scripts/`, `tests/`, `Makefile` or `requirements-dev.txt`.

`scripts/pre-push` keeps `set -e`, the deletion skip and `--show-toplevel`. Per pushed ref:

1. The range is `remote_sha..local_sha`, or `local_sha --not --remotes` for a new branch. Changed paths come from `git diff --name-only`.
2. Write `git show <local_sha>:lakefile.toml` to a `mktemp` file. A `( )` subshell holds the `EXIT` trap (shell-010).
3. Run math's `check_claude_md_budget` function, ported.
4. Run each action under `env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE`. `stage2` without lake prints `pre-push: stage 2 skipped: lake not found (install elan); <project>.yml checks it in CI` and continues. With lake, any non-zero checker exit (2 included) fails.

**Tests:** table-driven over the planner covering:

- docs-only → `stage1` only;
- `LICENSE` → `stage1`;
- `euclid/Euclid.lean` declared → `stage1` and `stage2 euclid`;
- an undeclared `docs/adr/README.md` → no stage2;
- a deleted project's path → no stage2;
- `lean-toolchain` → stage2 for all;
- `tests/x.py` → `test-python`;
- an empty input → no output.

Hook-level bats tests are sub-project B. Verify the hook once by hand in a throwaway clone (record the output in the task report).

**Interfaces:** Consumes the checker CLI, `claude_md_budget.py`, `make test-python`.

### Task 10: Real-tree test, root README, CLAUDE.md and AGENTS.md

```yaml-task
id: 10
description: Add the real-tree stage-1 test, restructure the root README to the five-heading standard, and update CLAUDE.md and AGENTS.md for the new layout, targets, CI and pre-push
role: executor
model: sonnet
tdd: required
requirements: [R5, R19]
acceptance:
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" python3 -m unittest tests.test_project_readmes'
    exit_code: 0
  - cmd: 'env PATH=/usr/bin:/bin python3 scripts/check_project_readmes.py'
    exit_code: 0
    stdout_match: '^0 projects checked, 0 cells resolved$'
  - cmd: 'PATH="$PWD/.venv/bin:$PATH" python3 scripts/claude_md_budget.py HEAD'
    exit_code: 0
max_retries: 3
files_touched: [tests/test_project_readmes.py, README.md, CLAUDE.md, AGENTS.md]
depends_on: [9]
```

**Files:**

- `tests/test_project_readmes.py` runs `main(["--stage", "1"])` over the real tree, with one subtest per declared project, plus `check_root`. It prints the count line.
- RED: the current root README (headings `Overview`, `Quick Reference`, `License`) fails R5.
- Root README: H1 and a one-line summary, then:
  - `## Projects`: one sentence saying projects arrive from sub-project D, with no table;
  - `## Quick Reference`: the `make` targets;
  - `## Development Setup`: elan, the `.venv` and `make install-hooks`;
  - `## Architectural Decisions`: links to ADR-0001 and ADR-0002;
  - `## License`.
- CLAUDE.md:
  - Layout: projects, `scripts/`, `tests/fixtures/lean-probe/`; remove `MathProofs.lean`.
  - Quick Reference: `lint`, `lint-python`, `test-python`, `build [LIB=]`, `test`.
  - CI: `ci.yml` (lint, secret-scan); `scripts.yml`; `<project>.yml` rendered from `scripts/templates/project.yml` (edit the template, run `--write`, never one copy).
  - Pre-push trigger rules; the 30,000-byte ceiling; the no-auto-merge note.
  - The `GIT_*` rule: every lake call strips the four variables.
- AGENTS.md mirrors CLAUDE.md under its own header line.

### Task 11: ADRs

```yaml-task
id: 11
description: Write ADR-0001 (Lean 4 + Mathlib, pin policy, --wfail) and ADR-0002 (layout, README standard, two-stage checker, import rule, CLAUDE.md ceiling) and index them (docs-only, no behaviour change, so TDD does not apply)
role: executor
model: sonnet
tdd: not-applicable
requirements: [R23]
parallel_group: wave-4
acceptance:
  - cmd: 'test -f docs/adr/0001-lean-4-and-mathlib-toolchain-pin-policy.md && test -f docs/adr/0002-project-layout-and-readme-standard.md'
    exit_code: 0
  - cmd: 'grep -c "0001-lean-4-and-mathlib-toolchain-pin-policy.md\|0002-project-layout-and-readme-standard.md" docs/adr/README.md'
    exit_code: 0
    stdout_match: '^2$'
max_retries: 2
files_touched: [docs/adr/0001-lean-4-and-mathlib-toolchain-pin-policy.md, docs/adr/0002-project-layout-and-readme-standard.md, docs/adr/README.md]
depends_on: [5]
```

**Files:** Use the ADR template (Date 2026-12-04, Status Accepted, Context, Decision, Consequences, Related).

ADR-0001 records:

- Lean 4 v4.36.0 and Mathlib pinned to commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
- Lean and Mathlib move together in one PR, by hand, after the 14-day cooldown;
- `lake build --wfail` is the proof check, with the measured sorry exit codes;
- elan is pinned with a checksum, and the toolchain comes from `lean-toolchain`.

ADR-0002 records the spec's decisions 1–4, the two-stage checker with Lean-resolved cells, the import rule, the `GIT_*` strip, the 30,000-byte ceiling (the amendment path `claude_md_budget.py` names), and the removal of auto-merge until B. Both cite the spec.

## Orchestrator steps

1. Before Task 1: confirm PR #2 is merged (`gh pr view 2 --json state` is MERGED), then create the worktree from `origin/master`.
2. Close each wave (2, 3, 4) with one `PATH="$PWD/.venv/bin:$HOME/.elan/bin:$PATH" CI=true make test` in the worktree.
3. When Phase 2 starts: set `docs/superpowers/README.md` row A to In Progress (a docs commit on master from the main checkout).
4. Phase 3 (`finishing-a-development-branch`). Then push from the worktree (safe once R28 and Task 9 are in) and run `gh pr create --draft`.
5. V1: push one commit that breaks a fixture cell, record the red `scripts.yml` run URL, revert, then record the green URL. Both go in the PR body.
6. `gh pr ready` only after Phase 3 passes and V1 is recorded. A removes auto-merge, so the operator merges.
7. Operator decision needed at merge: master's branch protection requires `lint`, `test`, `secret-scan`. After A, `test` comes only from `scripts.yml` and the project workflows, both path-filtered, so a PR touching neither never reports `test`. Ask the operator whether to set the required contexts to `lint` and `secret-scan` until B adds ci-gate, or to keep `test` and admin-merge such PRs.
8. After merge: run V2 on master, then the post-merge `docs` skill.

## Non-goal check

Reviewer: one fresh Opus subagent, 2026-12-04, with only `plan.md` and `nongoals.md`. Result: 3 CLEAR (N1, N3, N4), 1 CONFLICT (N2).

- **N1 CLEAR, N3 CLEAR, N4 CLEAR.**
- **N2 CONFLICT.** The reviewer quoted Task 7's `tests/test_workflows.py`: "no step in any workflow runs `gh pr merge`" and "every remote `uses:` pins a 40-hex SHA". Those are repo-wide workflow-policy tests, a class N2 reserves for sub-project B.
  - Resolution: plan revised.
  - Before: "no step in any workflow runs gh pr merge" and "every remote uses: pins a 40-hex SHA".
  - After: "no step in ci.yml runs gh pr merge (R16). The assertions cover scripts.yml and ci.yml only: repo-wide workflow-policy tests are sub-project B (N2)."
- **Borderline, judged CLEAR by the reviewer.** Orchestrator step 7 narrows the required contexts rather than adding one, and it is the operator's call.
