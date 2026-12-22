# v4.36.0 Source Toolchain Stage2 Implementation Plan

> **Status: DONE** (#38, f5dd943). Post-merge: default-root v4.36.0 stage-2 tree rebuilt on both machines, MANIFEST.json `ecec6cbc…` on each (claude 2,540 s, workstation 1,905 s); Euclid V3 record follows in its own PR.

spec: docs/superpowers/specs/2026-12-21-source-toolchain-stage2-design.md

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Build the v4.36.0 source toolchain at stage 2, check its `lib/lean` against the pinned release byte for byte, and state each tree's stage on the audit site, so Euclid's C16 passes.

**Architecture:** `audits/tools.json` gains `stage` on every source entry, and `release_lib_sha256` and `parity_allow` on stage-2 entries; `audit_toolchain.py` parses them. One listing function backs preflight, the post-build comparison, the `release-digest` and `parity` subcommands. `audit_toolchain_inner.build_lean` picks the stage's commands; `render_audit_site.py` reads the recorded `stage`.

**Tech Stack:** Python 3 stdlib, unittest, the existing Docker builder; Lean v4.36.0 elan release as the reference.

## Global Constraints

- Release listing: one line `"<file sha256 lowercase hex>  <path>\n"` per file under `lib/lean` ending in `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir` or `.sig`; `<path>` relative, `/` separators, no `./`; ordered by `<path>` as UTF-8 bytes; every line ends in `\n`. v4.36.0 digest `dd99754c56e33dc1502ab428ac06ccd7e2e9b4e29b4a8ff1cd769b4d8eee5562` over 15,534 files.
- v4.36.0 `parity_allow`: `["Leanc.ilean", "Leanc.olean"]`. Stage: v4.36.0 `2`; v4.34.1 and v4.33.0 `1`.
- Stage-1 build commands stay exactly today's; v4.33.0 and v4.34.1 trees, manifests and pins do not change (N5). `v4330_manifest_sha256` stays `e32429d57d8552a29139419f5bf37c2dad15a318b2b623e1faec3b405d997abf`.
- Preflight refusals exit 3; a comparison refusal exits 1. No default-cache-root tree is replaced before V1 to V4 pass (N6).
- No network during the container build; no new host packages (N3). No globs in `parity_allow` (N4). Recorded runs under `docs/audits/` untouched (N2).
- Every `lake`/git call strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR`, `GIT_INDEX_FILE`.
- `make test` takes about 20 minutes, over the 600 s tool cap: tasks gate on their own test classes, `make lint` and the pyright scope test; the orchestrator runs `make test` once after Task 5.

## Verification (session level)

Run by the orchestrator, in order, after Task 5 and before the PR is marked ready. Results and commands go in the PR body.

1. **V4:** `audit_toolchain_cli.py parity --toolchain leanprover/lean4:v4.36.0 --tree ~/.cache/math-proofs/audit-tools/lean-src/leanprover--lean4---v4.36.0` on `claude` (today's stage-1 tree) exits 1, first line names `Init.ir`, last line `12948 paths refused`.
2. **V5:** `make audit-release-digest TOOLCHAIN=leanprover/lean4:v4.36.0` prints `15534 dd99754c56e33dc1502ab428ac06ccd7e2e9b4e29b4a8ff1cd769b4d8eee5562` on `claude` and workstation.
3. **V1:** on each machine, `env -u GIT_DIR -u GIT_WORK_TREE -u GIT_COMMON_DIR -u GIT_INDEX_FILE python3 scripts/audit_toolchain_cli.py build --toolchain <t> --cache-root <scratch>` for v4.33.0, v4.34.1 and v4.36.0. v4.33.0 manifest SHA-256 equals `e32429d5…7abf` and v4.34.1's equals its `manifest_sha256` in `audits/tools.json` (N5); v4.36.0 `release_parity` is `compared` 15,534, `identical` 15,532, `allowed` `["Leanc.ilean","Leanc.olean"]`; `bin/leanchecker-paranoid`, `bin/nanoda_bin`, `bin/con-ron` exist; the two v4.36.0 manifests are byte-identical. Then Task 6.
4. **V2:** `audit_external.py --family euclid --cache-root <scratch>` on both machines: 17 checks pass, C16 exports equal; render the run's page and find the stage-2 sentence of R8.
5. **V3:** `audit_external.py --family beal-385 --cache-root <scratch>` on one machine: 17 pass, the four reference hashes.
6. After merge (operator-merged), build v4.36.0 into the default cache root on each machine; its manifest SHA-256 equals the pin.

Edge cases: a stage-1 entry with `parity_allow` refused; a symlink in the built `lib/lean` refused; an allowed path identical refused; release missing refused before any clone; a per-directory walk detected by the `Init.ir` / `Init/X.olean` test pair.

## PR boundaries (orchestrator)

One PR, branch `feat/toolchain-stage2`, worktree `.worktrees/toolchain-stage2`, opened with `gh pr create --draft` after Task 5's gates and the orchestrator's `make test`; Task 6 is pushed after V1; `gh pr ready` after V2 and V3 pass and Phase 3 completes.

---

### Task 1: Source entry stage and parity keys

```yaml-task
id: 1
description: parse stage, release_lib_sha256 and parity_allow on source entries and set them in audits/tools.json
role: executor
model: sonnet
tdd: required
requirements: [R1, R3]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_toolchain.SourceStageTests
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_toolchain
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_root_pyright_scope.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_toolchain.py, tests/test_audit_toolchain.py, audits/tools.json]
depends_on: []
```

**Files:** `audit_toolchain.SourcePins` gains `stage: int`, `release_lib_sha256: str | None`, `parity_allow: tuple[str, ...] | None`; `load_source_pins` (line 211) reads them through `_keys`. `audits/tools.json`: `stage` on all three source entries; v4.36.0 also `release_lib_sha256` and `parity_allow` (Global Constraints).

- [ ] Tests (class `SourceStageTests`): the real `audits/tools.json` loads with stages 1, 1, 2 and v4.36.0's digest and allow list; refusals for a missing `stage`, `stage` `3`, `true` and `"2"`; a stage-2 entry missing either key; a stage-1 entry carrying either; a digest not 64 lowercase hex; `parity_allow` not a list, absolute, with `..`, with `*`, `?` or `[`, or with a suffix outside the six.
- [ ] Implement; run gates; commit.

**Interfaces:** Produces `SourcePins.stage`, `.release_lib_sha256`, `.parity_allow`.

### Task 2: Release listing, digest, preflight and release-digest

```yaml-task
id: 2
description: one release listing function, preflight checks with --elan-dir, and the release-digest subcommand and make target
role: executor
model: sonnet
tdd: required
requirements: [R4]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_toolchain.ReleaseListingTests tests.test_audit_toolchain_cli.ReleaseDigestTests
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_toolchain tests.test_audit_toolchain_cli
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_root_pyright_scope.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_toolchain.py, scripts/audit_toolchain_cli.py, tests/test_audit_toolchain.py, tests/test_audit_toolchain_cli.py, Makefile]
depends_on: [1]
```

**Files:** `audit_toolchain.py`: `ARTIFACT_SUFFIXES`, `release_lib(elan_dir, toolchain) -> Path` (`<elan_dir>/toolchains/<elan_name>/lib/lean`), `release_listing(lib) -> list[tuple[str, str]]` (path, sha256; byte-ordered), `listing_digest(listing) -> str`; `preflight` (line 648) gains `elan_dir` and refuses per R4 for stage-2 pins. `audit_toolchain_cli.py`: `--elan-dir` (default `~/.elan`) on `build`; subcommand `release-digest --toolchain <t> [--elan-dir]` printing `<count> <digest>`, exit 3 on a missing release. `Makefile`: `audit-release-digest` target, `TOOLCHAIN` validated like `audit-toolchain`, run through `NOGIT`.

- [ ] Tests (`ReleaseListingTests`, `ReleaseDigestTests`): fixture `lib/lean` whose digest is computed independently in the test by the Global Constraints serialization; ordering on two paths whose hash order and path order disagree; the pair `Init.ir`, `Init/X.olean` (byte order puts `Init.ir` first); non-artifact files ignored; preflight refusal messages of R4 exactly, each exit 3, raised before any clone (assert the clone function is not called); stage-1 pins skip the release checks.
- [ ] Implement; run gates; commit.

**Interfaces:** Consumes Task 1's `SourcePins`. Produces `release_lib`, `release_listing`, `listing_digest`, `ARTIFACT_SUFFIXES`, `preflight(..., elan_dir: Path)`, `Request.elan_dir`.

### Task 3: Parity comparison, parity subcommand and manifest key

```yaml-task
id: 3
description: compare a built lib/lean with the release, refuse per R5, record release_parity in stage-2 manifests and check it
role: executor
model: sonnet
tdd: required
requirements: [R5, R6]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_toolchain.ParityTests tests.test_audit_toolchain_cli.ParitySubcommandTests
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_toolchain tests.test_audit_toolchain_cli
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_root_pyright_scope.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_toolchain.py, scripts/audit_toolchain_cli.py, tests/test_audit_toolchain.py, tests/test_audit_toolchain_cli.py]
depends_on: [2]
```

**Files:** `audit_toolchain.py`: `parity(tree_lib, release_lib, allow) -> ParityResult` (`problems: list[str]`, `compared`, `identical`, `allowed`), walking both sides in byte order, regular files only via `_open_regular`/`hash_regular` (no symlink following); `write_manifest` (line 1026) adds `release_parity` for stage-2 plans only; `provenance_problem` (line 610) refuses a stage-2 manifest without the key and a stage-1 manifest with it. `audit_toolchain_cli.py`: `_finish` (line 132) recomputes the release digest, runs `parity` for stage-2 plans before `install`, prints every problem line then `<n> paths refused`, exits 1 with nothing published; subcommand `parity --toolchain <t> --tree <dir> [--elan-dir]`.

- [ ] Tests: one case per R5 refusal (differs, only in tree, only in release, allowed but identical, unexpected type, symlink, not a regular file) with exact message text; ordering of lines; counts; release digest drift between preflight and comparison refused; nothing under the cache root after a refusal; `release_parity` present only for stage 2; the subcommand builds nothing.
- [ ] Implement; run gates; commit.

**Interfaces:** Consumes Task 2's listing functions. Produces `parity`, `ParityResult`, `Manifest.release_parity`.

### Task 4: Stage-selected build commands

```yaml-task
id: 4
description: carry stage in the build job and run stage-2 or today's stage-1 commands in build_lean
role: executor
model: sonnet
tdd: required
requirements: [R2]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_toolchain_inner.BuildStageTests tests.test_audit_toolchain.JobStageTests
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_toolchain tests.test_audit_toolchain_inner
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_root_pyright_scope.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_toolchain.py, scripts/audit_toolchain_inner.py, tests/test_audit_toolchain.py, tests/test_audit_toolchain_inner.py]
depends_on: [3]
```

**Files:** `audit_toolchain.write_job` (line 770) writes `"stage"`; `audit_toolchain_inner.Job` and `load_job` (line 95) require it (integer 1 or 2); `build_lean` (line 416): stage 2 runs `make -C build/release -j<n> stage2`, `make -C build/release/stage2 -j<n> <targets>` when targets, `make -C build/release/stage2 install`; stage 1 runs today's three commands verbatim.

- [ ] Tests (`BuildStageTests`, `JobStageTests`): the exact argv lists for both stages with and without targets (capture `run`); a job missing `stage` or with `stage` `3` refused; `write_job` output carries the plan's stage; a stage-1 `write_manifest` output has exactly today's key set (`cargo_locks`, `commits`, `dockerfile_sha256`, `files`, `githash`, `image`, `lean_patch_sha256`, `links`, `packages_sha256`, `root`, `source_date_epoch`, `version`, plus `v4330_manifest_sha256` where today's has it), so the job's `stage` never reaches a stage-1 manifest (N5).
- [ ] Implement; run gates; commit.

### Task 5: Per-tree stage on the audit site, ADR-0007 amendment, docs

```yaml-task
id: 5
description: render each source tree's stage from the recorded tools.json, amend ADR-0007 and document the new commands
role: executor
model: sonnet
tdd: required
requirements: [R8]
acceptance:
  - cmd: python3 -m unittest tests.test_render_audit_site.SourceStageTrustTests
    exit_code: 0
  - cmd: python3 -m unittest tests.test_render_audit_site
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_root_pyright_scope.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/render_audit_site.py, tests/test_render_audit_site.py, docs/adr/0007-external-proof-audit.md, CLAUDE.md]
depends_on: [4]
```

**Files:** `render_audit_site._source_trust` (line 1386) and `_source_toolchains_of` (line 1344) read `stage` (missing is 1); all-stage-1 runs render today's text byte for byte; a run with a stage-2 tree lists per tree the two R8 sentences, the allowed paths from the recorded `parity_allow` joined `", "`. ADR-0007: one amendment line (2026-12-21). `CLAUDE.md` Quick Reference: `make audit-release-digest TOOLCHAIN=<t>` and the `parity` subcommand, within the 30,000-byte ceiling (currently 21,982).

- [ ] Tests: the real Beal recorded run renders unchanged (compare with origin/master's renderer output); a synthetic run with v4.34.1 stage 1 and v4.36.0 stage 2 shows both sentences; a stage-2-only run shows `leanprover/lean4:v4.36.0: a stage-2 build of the pinned commit whose Lean library matches the shipped release in every artifact file except Leanc.ilean, Leanc.olean`.
- [ ] Implement; run gates; commit.

### Task 6: Pin the stage-2 tree

```yaml-task
id: 6
description: set v4.36.0 manifest_sha256 to the V1 scratch tree's manifest hash (data, measured by the orchestrator; TDD not applicable)
role: executor
model: haiku
tdd: not-applicable
requirements: [R7]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_toolchain
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 2
files_touched: [audits/tools.json]
depends_on: [5]
```

**Files:** only `audits/tools.json`'s `leanprover/lean4:v4.36.0` `manifest_sha256`, set to the value the orchestrator measured in Verification step 3 (`sha256sum <scratch>/audit-tools/lean-src/leanprover--lean4---v4.36.0/MANIFEST.json`, equal on both machines). v4.34.1's `manifest_sha256` and every other key unchanged.

## Non-goal check

Reviewer verdicts (2026-12-21, fresh reviewer-role subagent, `nongoal-check.md`): N1 CLEAR, N2 CLEAR, N3 CLEAR, N4 CLEAR, N6 CLEAR.

- **N5 UNCLEAR.** Quote: "Task 4: `audit_toolchain.write_job` (line 770) writes `\"stage\"`; `audit_toolchain_inner.Job` and `load_job` (line 95) require it (integer 1 or 2)". Why: the job file changes for stage-1 builds too; if the manifest records job contents the v4.33.0 and v4.34.1 manifests change, and V1 re-checked only v4.33.0.
  Resolution: checked `write_manifest` (`scripts/audit_toolchain.py` line 1026): its keys come from the plan, the build facts and the provenance, never from `job.json`. Plan revised so this is measured, not asserted. V1 before: "for v4.33.0 then v4.36.0. v4.33.0 manifest SHA-256 equals `e32429d5…7abf`;" after: "for v4.33.0, v4.34.1 and v4.36.0. v4.33.0 manifest SHA-256 equals `e32429d5…7abf` and v4.34.1's equals its `manifest_sha256` in `audits/tools.json` (N5);". Task 4's tests gain the stage-1 manifest key-set assertion.
