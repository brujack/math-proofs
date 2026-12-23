# Mathlib From Source, Checked Against the Cache Implementation Plan

spec: docs/superpowers/specs/2026-12-22-mathlib-from-source-design.md

> **Status: DONE** (#40): V1 to V7 pass; V3 C18 passes on both machines for Euclid (63,945 files, source Lean) and Beal (62,410 files, release Lean).

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** `make audit-mathlib` builds a Mathlib rev from source and pins a manifest of the bytes the downloaded cache must have; audit check C18 holds every run's `pristine/` Mathlib build files to that manifest.

**Architecture:** A new standard-library script `scripts/audit_mathlib.py` holds the builder: pure functions (compared set, comparison, toolchain choice, manifest bytes, log parsing, bwrap argv) and a thin runner-driven orchestration (fetch, build, cache fetch, retry, publish). `scripts/audit_external.py` gains `check_c18`, which reads only the published `MANIFEST.json`, the `audits/tools.json` `mathlib` pin and `pristine/`. `scripts/render_audit_site.py` renders one sentence per C18 result.

**Tech Stack:** Python 3 standard library, `bwrap`, Lake/Lean (release or stage-2 source tree), `unittest`, ruff 0.17.4, pyright 1.1.411.

## Global Constraints

- **Start only after PR #38 merges.** Cut `feat/mathlib-from-source` from `origin/master` with #38 in it; the toolchain rule (R4) reads `stage`, which master lacks before #38.
- `scripts/audit_mathlib.py` imports only the standard library and, of first-party modules, only `scripts/audit_toolchain.py` (R1).
- Every `git` call strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR`, `GIT_INDEX_FILE`; the builder's also set `GIT_CONFIG_GLOBAL=/dev/null` and `GIT_CONFIG_SYSTEM=/dev/null` (R5).
- Compared set: every regular file under each package's `.lake/build` except names ending `.trace`, `.hash`, `.setup.json`, `.c.o.export`, `.rsp` and files under `.lake/build/bin/` (R6, N2).
- Retries: up to 20 per module, the step-2 log's argv, outputs deleted first (R8).
- No change to the pass condition of S0 or C1 to C17 (N1); `make build` unchanged (N3); no Docker (N4); `docs/audits/` untouched (N5); the builder never touches host `~/.cache/mathlib` or `~/.cache/lake` (N6).
- New test file `tests/test_audit_mathlib.py` goes in the `tooling-scripts` shard of `tests/ci_shards.json`.
- Run gates with `PATH=/home/bruce/git-repos/personal/math-proofs/.venv/bin:$PATH` and `< /dev/null`.
- `make test` takes longer than the 600 s Bash cap; task gates are scoped, and the orchestrator runs `make test` once after each task.

## Verification

Session-level proof, run by the orchestrator after Task 7 (V items of the spec):

1. `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.36.0` on `claude` and workstation; `sha256sum` of the tree's `MANIFEST.json` is `ecec6cbc…c339` on both.
2. V1: `make audit-mathlib FAMILY=euclid` on both machines: `"lean": "source"`, byte-identical `MANIFEST.json`, same first-build sha256, no retried module.
3. V2: `make audit-mathlib FAMILY=beal-385` on both: `"lean": "release"`, byte-identical `MANIFEST.json`.
4. V7: `python3 scripts/audit_mathlib.py --family euclid --control-ci-unset` exits 1 naming the 10 `CI`-unset modules.
5. V5: 40 single-module rebuilds per machine (script in Task 7's notes); every run exits 0; ≥1 match per machine; counts recorded.
6. V3: `make audit FAMILY=euclid` and `FAMILY=beal-385` on both machines: C18 `pass`, its file count = MANIFEST entries = `find` count (63,945 at `fc4f59e`).
7. V4 and V6 on a copy of a passing Euclid run (Task 7 notes).

Edge cases the unit tests must cover are listed per task.

---

### Task 1: Compared set, comparison, toolchain choice and manifest bytes

```yaml-task
id: 1
description: pure core of scripts/audit_mathlib.py with its unit tests and shard entry
role: executor
model: sonnet
tdd: required
requirements: [R1, R4, R6, R10]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_mathlib
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_root_pyright_scope.py
    exit_code: 0
  - cmd: python3 -m unittest tests.test_ci_shards
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_mathlib.py, tests/test_audit_mathlib.py, tests/ci_shards.json]
depends_on: []
```

**Files:** create `scripts/audit_mathlib.py`, `tests/test_audit_mathlib.py`; add `test_audit_mathlib.py` to `tooling-scripts` in `tests/ci_shards.json`.

**Behaviour (tests first, one at a time):**

- `compared_set(packages_root: Path) -> dict[str, str]`: key `<package>/<path below .lake/build>`, value sha256; includes `.ir.sig`, `.c` and an unknown suffix; excludes exactly the five endings and `.lake/build/bin/`; raises `BuildError` on a symlink or non-regular entry and on a non-UTF-8 name.
- `packages_with_build(root) -> set[str]`.
- `compare(source: dict, cache: dict, with_build: set[str]) -> Comparison` (fields `differing: list[str]`, `one_sided: list[str]`, `problems: list[str]`): empty set, a package in `with_build` with no key, and any one-sided key are problems; a package without a build directory on either side is not.
- `select_toolchain(tools: Path, toolchain: str, cache_root: Path, elan_root: Path) -> Toolchain` (`kind: "source"|"release"`, `bin_dir: Path`, `tree_manifest_sha256: str|None`): reads `audit_toolchain.load_source_pins`; stage 2 checks `file_sha256(tree/"MANIFEST.json") == pins.manifest_sha256` and `audit_toolchain.verify_tree(tree) is None`, else `BuildError("run: make audit-toolchain TOOLCHAIN=<tc>")`; stage 1 gives the release `bin/`; a missing `source` pin or a loader refusal raises `BuildError` naming the toolchain. Test against the real `audits/tools.json` (v4.36.0 stage 2, v4.34.1 stage 1) and a temp tree.
- `manifest_bytes(rev, toolchain, tc: Toolchain, packages: list[tuple[str,str]], files: dict[str,str]) -> bytes`: sorted-key JSON with exactly the R10 fields; byte-identical for equal inputs regardless of dict order; `list_sha256(files)` is the sha256 of the sorted `key sha256` lines.
- A test asserts the module's imports are standard library plus `audit_toolchain` only (parse with `ast`).

**Interfaces — Produces:** `BuildError`, `compared_set`, `packages_with_build`, `compare`, `Comparison`, `select_toolchain`, `Toolchain`, `manifest_bytes`, `list_sha256`, `EXCLUDED_SUFFIXES`.

### Task 2: Layout, sandbox argv and the build log

```yaml-task
id: 2
description: generated root project, package list from Mathlib's manifest, bwrap argv per step and lean-command parsing from the lake -v log
role: executor
model: sonnet
tdd: required
requirements: [R2, R3, R5]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_mathlib
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_root_pyright_scope.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_mathlib.py, tests/test_audit_mathlib.py]
depends_on: [1]
```

**Behaviour:**

- `read_packages(manifest_json: bytes) -> list[Package]` (`name`, `url`, `rev`): exit-2 `UsageError` when a `rev` is not 40 lowercase hex.
- `write_root(dest: Path, rev: str, packages)`: a `lakefile.toml` requiring Mathlib and a `lake-manifest.json` listing Mathlib at `rev` and each package at its commit, `packageDir` `.lake/packages`.
- `git_env() -> dict[str, str]`: no `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR`, `GIT_INDEX_FILE`; `GIT_CONFIG_GLOBAL` and `GIT_CONFIG_SYSTEM` are `/dev/null`.
- `bwrap_argv(step: "build"|"retry"|"fetch", tc: Toolchain, tree: Path, home: Path, cmd: list[str]) -> list[str]`: `home` is the run's `~/.cache/math-proofs/audit-tools/mathlib-src/.scratch-<pid>/home/`, bound at `/home/builder`; a test asserts no bind source is or lies under the host's `~/.cache/mathlib` or `~/.cache/lake`, and that `~/.elan` is bound (read-only) only when `tc.kind == "release"`; exactly the §3 options; `--setenv` only `PATH`, `LANG=C.UTF-8`, `CI=true`, `HOME=/home/builder` (with `ci=False` omitting `CI`, for R16); build and retry have no `--share-net` and bind the tree and not a `cache/` path; fetch has `--share-net`, `/etc/ssl` and `/etc/resolv.conf`. Assert the whole list, so a stray option fails.
- `parse_lean_commands(log: str) -> list[LeanCommand]` (`module`, `lean_path`, `argv`), in log order, from lines `trace: .> LEAN_PATH=<p> <lean> <src> ... --setup <x>.setup.json --json`; a fixture copied from the measured line (`/var/tmp/v5-walk/run1.log` on `claude`, the `Walk/Operations` line) must parse.

**Interfaces — Consumes:** Task 1's `Toolchain`. **Produces:** `Package`, `read_packages`, `write_root`, `git_env`, `bwrap_argv`, `LeanCommand`, `parse_lean_commands`, `UsageError`.

### Task 3: Build orchestration, retry, lock and publish, CLI and make target

```yaml-task
id: 3
description: runner-driven build, cache fetch, retry loop, lock and sweep, publish, --control-ci-unset and make audit-mathlib
role: executor
model: sonnet
tdd: required
requirements: [R1, R7, R8, R9, R16]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_mathlib
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_root_pyright_scope.py
    exit_code: 0
  - cmd: make audit-mathlib
    exit_code: 2
    stderr_match: 'FAMILY=<family> is required'
max_retries: 3
files_touched: [scripts/audit_mathlib.py, tests/test_audit_mathlib.py, Makefile]
depends_on: [2]
```

**Behaviour** (a fake `Runner` that records argv and writes files; no real Lean):

- `build(family, cache_root, runner, ci=True) -> int`: lock `mathlib-src/.lock` (`fcntl.flock`, non-blocking; held → exit 2 naming it), sweep `.scratch-*`, fetch, `lake build -v Mathlib cache`, record source hashes in memory, copy checkouts without `.lake/build` to `cache/`, `lake exe cache get`, record cache hashes, compare (Task 1).
- Retry per differing module in log order: delete its compared files, run its argv, count only rc 0 with every cache-side file written, keep on full match (files stay in `src/`, hashes replace the first-build ones), up to 20; continue past an exhausted module; then exit 1 naming each, with outputs copied to `failed-<rev>-<UTC>/`. Tests: match on attempt 2 (BUILD records 2), exactly 20 misses, a non-zero attempt not counted, dependency order, kept files read by the next module, no dependent rebuilt.
- Provenance test: fake cache differs in one byte, comparison stubbed to pass, `MANIFEST.json` carries the source hash; with no retry the first-build sha equals `list_sha256` of the manifest's files.
- Publish: `MANIFEST.json` then `BUILD.json` via `.tmp` + `os.replace`; nothing on failure; scratch deleted always; prints `"mathlib": {"<rev>": {"toolchain": ..., "manifest_sha256": ...}}`.
- `main(argv)`: `--family`, `--control-ci-unset` (`ci=False`, prints `control run: CI unset, nothing published`, never publishes); exit codes 2 usage, 3 fetch, 1 build/compare.
- `Makefile`: `audit-mathlib` requires `FAMILY` (exit 2 printing `make audit-mathlib: FAMILY=<family> is required`) and runs `$(NOGIT) python3 scripts/audit_mathlib.py --family "$$FAMILY"`; add it to `.PHONY` and the help comment.

### Task 4: Pin loader and check C18

```yaml-task
id: 4
description: load the tools.json mathlib pin and add check C18 after C2, in ALWAYS_FIRST and STOP_ON_NOT_PASS
role: executor
model: sonnet
tdd: required
requirements: [R12, R13, R14]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_mathlib tests.test_audit_external
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_root_pyright_scope.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [1]
```

**Behaviour:** `CHECKS` gains `"C18"` after `"C2"`; `ALWAYS_FIRST = ("S0", "C1", "C14", "C2", "C18", "C3", "C4")`; `STOP_ON_NOT_PASS = ("S0", "C1", "C2", "C18")`. Update every test that pins those tuples (`grep -n 'ALWAYS_FIRST\|STOP_ON_NOT_PASS\|"C2", "C3"' tests/test_audit_external.py`) in this task. `check_c18(ctx)` uses `audit_mathlib.compared_set` (import it; `audit_external` may import first-party modules) and reads only `mathlib-src/<rev>/MANIFEST.json` and `pristine/`:

- the four R13 `error` reasons, each ending with R13's exact text;
- `fail` rows of R14: hash differs or one-sided (reason ends `if this machine's ~/.cache/mathlib served the file, clear it and re-run the audit`), symlink, empty set, package with a build directory and no file, a regular file in `pristine/.lake/build`, a file outside coverage (allowed: compared set, excluded kinds inside a package `.lake/build`, `pristine/.lake/config/<digits>/lakefile.olean` and its `.trace`), a `packages/` entry not in the manifest or missing, an ignored entry other than `.lake/` (`git status --porcelain --ignored`; `Cli` with none passes);
- `pass` with counts `{"files": n}` and detail `lean=source|release`.
- A test proves `BUILD.json` is never opened (absent and unreadable both pass).

### Task 5: Site sentence

```yaml-task
id: 5
description: render the C18 sentence in both lean forms on the audit site
role: executor
model: sonnet
tdd: required
requirements: [R15]
acceptance:
  - cmd: python3 -m unittest tests.test_render_audit_site
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_root_pyright_scope.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/render_audit_site.py, tests/test_render_audit_site.py]
depends_on: [4]
```

**Behaviour:** a run whose `results.json` has C18 renders, escaped, exactly R15's source or release sentence with `<rev>`, `<toolchain>` and `<n>` from the recorded result and the run's `audit.json`; a run without C18 renders byte-identical to master (existing golden tests stay green); a `mathlib` key in the recorded `tools.json` does not change `_source_toolchains_of`.

### Task 6: Documentation

```yaml-task
id: 6
description: CLAUDE.md layout and quick reference, ADR-0007 C18 amendment, plan index row (docs-only, no behaviour change)
role: executor
model: sonnet
tdd: not-applicable
acceptance:
  - cmd: python3 scripts/check_project_readmes.py
    exit_code: 0
  - cmd: python3 scripts/claude_md_budget.py
    exit_code: 0
  - cmd: 'grep -q "make audit-mathlib" CLAUDE.md'
    exit_code: 0
  - cmd: 'grep -q "C18" docs/adr/0007-external-proof-audit.md'
    exit_code: 0
max_retries: 2
files_touched: [CLAUDE.md, docs/adr/0007-external-proof-audit.md, docs/superpowers/README.md]
depends_on: [3, 4, 5]
```

**Content:** `CLAUDE.md` layout gains `scripts/audit_mathlib.py` (one line); Quick Reference gains `make audit-mathlib FAMILY=<family>` with the tree path `~/.cache/math-proofs/audit-tools/mathlib-src/<rev>/`. ADR-0007 gains a dated amendment: C18, its place after C2, the source/release toolchain rule and the shared-`stage0` limit. The plan index row moves to "In progress".

### Task 7: Pins from the real builds

```yaml-task
id: 7
description: add the fc4f59e and d13f23b mathlib pins from the builder's printed entries and test them
role: executor
model: sonnet
tdd: required
requirements: [R11]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_mathlib
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 2
files_touched: [audits/tools.json, tests/test_audit_mathlib.py]
depends_on: [3, 4]
```

**Before dispatch, the orchestrator** runs Verification steps 1 to 3 and gives the implementer the two printed entries, which must agree between machines. The test pins both `manifest_sha256` values and toolchains. After this task the orchestrator runs Verification steps 4 to 7 and records the results in the PR body.

**V4/V6 notes:** V4 edits one byte of `pristine/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Nat/Prime/Defs.olean` (then of its `.ir.sig`, then adds `pristine/.lake/packages/mathlib/.lake/stray`) in a copy of a passing run and runs `make audit FAMILY=euclid CHECKS=C18` against it. V5 reuses `/tmp/claude-1000/s/782190994469/scratchpad/v5j.sh` with 40 runs and `--setenv`/binds from `bwrap_argv("retry", …)`.

## Orchestrator steps

- [ ] After PR #38 merges: `git fetch`, branch `feat/mathlib-from-source` in `.worktrees/mathlib-src` from `origin/master`.
- [ ] Tasks 1 to 6 in order; `make test < /dev/null` after each, in the background.
- [ ] Verification 1 to 3, Task 7, Verification 4 to 7.
- [ ] `gh pr create --draft`; Phase 3 (`finishing-a-development-branch`); `gh pr ready` after V1 to V7 are in the body.

## Non-goal check

Reviewer verdicts (one fresh reviewer, 2026-12-22): N1 CLEAR, N2 CLEAR, N3 CLEAR, N4 CLEAR, N5 CLEAR, N6 UNCLEAR.

- **N6 UNCLEAR.** Quote: "Task 2's `bwrap_argv(..., home: Path, ...)` runs the fetch step (`lake exe cache get`), and that writes under `$HOME/.cache/mathlib`. The plan never says which host path is bound at `/home/builder`." Resolution, plan revision in Task 2. Before: "`bwrap_argv(step: …, home: Path, cmd: list[str]) -> list[str]`: exactly the §3 options;". After: "`home` is the run's `~/.cache/math-proofs/audit-tools/mathlib-src/.scratch-<pid>/home/`, bound at `/home/builder`; a test asserts no bind source is or lies under the host's `~/.cache/mathlib` or `~/.cache/lake`, and that `~/.elan` is bound (read-only) only when `tc.kind == "release"`; exactly the §3 options;".
