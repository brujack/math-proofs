# Reproducible Source Toolchains Implementation Plan

> **Status: DONE** (#33)

spec: docs/superpowers/specs/2026-12-20-reproducible-source-toolchains-design.md

> **For agentic workers:** REQUIRED SUB-SKILL: Use subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Make `make audit-toolchain` produce byte-identical trees on any linux/amd64 host, pin them, and disclose the one local Lean patch on the audit site.

**Architecture:** `audits/tools.json` gains a per-toolchain `source.lean_patch`; the host verifies and stages it, the container applies it before CMake, and `SOURCE_DATE_EPOCH` comes from the pinned Lean commit. The manifest records both, and one shared check (`provenance_problem`) refuses a tree built otherwise, in both `_pin_reason` and `_require_v433_tree`. The site picks its source-toolchain text from each run's own `tools.json`.

**Tech Stack:** Python 3 stdlib, unittest, Docker, GNU make.

## Global Constraints

- linux/amd64 only; the image is `ubuntu:26.04@sha256:59ece4bf6b7ecc5850550e13c2703fd252715fa4b0108bddb402651f68274c4c`.
- Patch path `audits/patches/lean4-readdir-sorted.patch`, SHA-256 `6f0e225d9a00bc0226de4939a965ad86e3e29f1a43cc0143f6dd619499af3f4c` (generated 2026-12-20 from v4.33.0's `io.cpp` with the experiment's text; `git apply --check` passes at all three pinned Lean commits).
- No network in the build step, no host packages, no toolchain or Mathlib bump, no local mirrors in the shipped code (N2, N3, N5).
- Every `git` and `lake` call strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR`, `GIT_INDEX_FILE`.
- `make test` takes over 30 min; task gates run the named test files plus `make lint` and `pyright` on the touched files. The orchestrator runs `make test` once after Task 6 and again after Task 7.
- Unit test module names: run `python3 -m unittest tests.<module>` from the repo root, except `tests/test_audit_source_checks.py`, which imports a sibling and runs as `python3 -m unittest discover -s tests -p test_audit_source_checks.py`.

## Verification (session level)

- `make test` passes (unittest `Ran N tests ... OK`, `make build` line).
- V1: on `claude` and the 7950X, `make audit-toolchain` for v4.33.0, then v4.34.1, then v4.36.0, from this branch; `sha256sum` of each `MANIFEST.json` equal across machines, equal file counts, `bin/lean` present. The clones may come from the local mirrors through the experiment wrapper (`toolchain_clone` redirected, `origin` reset); the pinned-commit check is unchanged and no byte comes from the clone source.
- V2: v4.33.0 with `--cpuset-cpus=0-1` and `BUILD_JOBS=2`, the build log showing `jobs: 2`. V3: v4.33.0 with the work directory on tmpfs, `findmnt -no FSTYPE` recorded. V4: v4.33.0 by a second host account, `id -u` recorded (operator runs it). Each equals V1's hash and file count.
- V5: the unit tests of Tasks 1 and 2 (each named refusal), plus V1's trees accepted by `make audit-pins FAMILY=beal-385`.
- V6: `render_audit_site.py render --no-fetch --audits docs/audits --out <dir>` at `origin/master` and at the branch head; `diff -r` empty.
- V7: no pin drops `lean_patch` in this plan, so nothing to run; the spec carries the rule.
- V8: before the first run whose `tools.json` carries `lean_patch` is published by `make audit-site`, one v4.33.0 build on a non-AMD amd64 host (operator's choice of host) equals V1. It is not part of this PR; the orchestrator records it as a Backlog row if it is still open at merge.

---

### Task 1: Per-toolchain `lean_patch` pins and the manifest provenance check

```yaml-task
id: 1
description: Load an optional source.lean_patch, record the manifest's two provenance keys, and refuse a tree whose provenance differs, in _pin_reason and _require_v433_tree
role: executor
model: sonnet
tdd: required
requirements: [R4, R7]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_toolchain tests.test_audit_external
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_toolchain.py scripts/audit_external.py tests/test_audit_toolchain.py tests/test_audit_external.py tests/test_audit_source_checks.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_audit_source_checks.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_toolchain.py, scripts/audit_external.py, tests/test_audit_toolchain.py, tests/test_audit_external.py, tests/test_audit_source_checks.py]
depends_on: []
```

**Files:** `scripts/audit_toolchain.py` (`SourcePins`, `load_source_pins`, `Manifest`, `_load_manifest`, `_require_v433_tree`, `preflight`), `scripts/audit_external.py` (`_pin_reason`), their tests.

- [ ] Write failing tests, one behaviour at a time:
  - `load_source_pins` with no `lean_patch` returns `lean_patch=None`.
  - With `{"path": "audits/patches/x.patch", "sha256": <file's hash>}` (file written under a temp repo whose `audits/tools.json` is the `tools_path`) it returns `LeanPatch(path, sha256)`.
  - Refused with `ToolchainError`: a path not matching `^audits/patches/[A-Za-z0-9._-]+\.patch$` (try `audits/patches/../x.patch`, `x.patch`); `sha256` not 64 lowercase hex; an extra key; a missing file; a file whose hash differs, message containing `lean_patch: sha256 differs from audits/patches/x.patch`.
  - `provenance_problem(manifest, pins)`: None when the manifest's `lean_patch_sha256` equals `pins.lean_patch.sha256` (or is null with no `lean_patch`) and `source_date_epoch` is an int; otherwise one of `manifest has no lean_patch_sha256`, `manifest lean_patch_sha256 <got> differs from audits/tools.json <want>`, `manifest source_date_epoch is missing or not an integer` (a `bool` counts as not an integer).
  - `_require_v433_tree(cache_root, tools_path)` raises with `run make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0` for a clean tree whose manifest lacks `lean_patch_sha256`.
  - `_pin_reason` returns a reason containing the provenance message when the hash pin and commits match but provenance differs (fixture: pin the altered manifest's own hash, as external review F1.3 requires).
- [ ] Implement:
  - `@dataclass(frozen=True) class LeanPatch: path: str; sha256: str`; `SourcePins.lean_patch: LeanPatch | None = None`; `"lean_patch"` joins the optional keys in `load_source_pins`; the file is read at `tools_path.parent.parent / path`.
  - `Manifest.provenance: dict[str, Any]`, holding exactly those of `lean_patch_sha256`, `source_date_epoch` present in the document.
  - `provenance_problem(manifest: Manifest, pins: SourcePins) -> str | None`.
  - `_require_v433_tree` takes `tools_path` and checks provenance after `verify`; `preflight` passes it. `_pin_reason` checks provenance after commits.
- [ ] Run the gates; commit with `caveman:caveman-commit`.

- [ ] (Added in Phase 2, plan defect.) `tests/test_audit_source_checks.py` builds its own pinned trees (`build_tree`, `write_tree`); give them the provenance keys consistent with their fixture `tools.json`, so `_pin_reason` accepts them.

**Interfaces:** Produces `LeanPatch`, `SourcePins.lean_patch`, `Manifest.provenance`, `provenance_problem`, `_require_v433_tree(cache_root: Path, tools_path: Path)`.

### Task 2: Host side: platform check, patch staging, epoch, jobs, manifest fields

> (Annotated in Phase 3.) Superseded in part by the spec's amendments: the refusal messages carry no `audit-toolchain:` prefix (amended R2), and the patch is staged in `work/job/lean.patch` and mounted read-only at `/job` (amended R5, R13), not `work/rw/lean.patch`; Task 3's path-based `git apply` became stdin with `--whitespace=nowarn`.

```yaml-task
id: 2
description: Refuse a non-x86_64 or unreachable Docker daemon, stage the verified patch, pass SOURCE_DATE_EPOCH, take --jobs and log it, and write the two provenance keys
role: executor
model: sonnet
tdd: required
requirements: [R2, R5, R6, R8]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_toolchain tests.test_audit_toolchain_cli
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_toolchain.py scripts/audit_toolchain_cli.py tests/test_audit_toolchain.py tests/test_audit_toolchain_cli.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_toolchain.py, scripts/audit_toolchain_cli.py, tests/test_audit_toolchain.py, tests/test_audit_toolchain_cli.py]
depends_on: [1]
```

**Files:** `scripts/audit_toolchain.py`, `scripts/audit_toolchain_cli.py`, their tests.

- [ ] Write failing tests, then implement, one at a time:
  - `check_platform(info: Callable[[], tuple[int, str]]) -> None`: rc != 0 raises `audit-toolchain: cannot reach the Docker daemon (docker info exited <rc>)`; rc 0 and stripped output != `x86_64` raises `audit-toolchain: linux/amd64 only (the Docker daemon reports <arch>); build on an x86_64 Linux host, not under emulation`. The CLI's `build` calls it first, before `preflight`, with `docker info --format '{{.Architecture}}'`; a test asserts no clone runs on refusal.
  - `stage_lean_patch(plan: Plan, tools_path: Path, work: Path) -> str | None`: re-hashes the file, refuses a mismatch as in Task 1, copies its bytes to `work/rw/lean.patch`, returns the SHA-256; None without `lean_patch`.
  - `source_date_epoch(work: Path, commit: str, runner: Runner) -> int`: runs `git -C <work>/in/lean4 log -1 --format=%ct <commit>` after `clone_all`; refuses output that is not a decimal integer.
  - `write_job(plan, work, jobs, lean_patch: bool)`: job gains `"lean_patch": "/work/lean.patch"` or `null`.
  - `build_argv(plan, work, v4330_root, epoch: int)` adds `-e SOURCE_DATE_EPOCH=<epoch>`.
  - `write_manifest(..., epoch: int)` writes `lean_patch_sha256` (the pin's sha256 or null) and `source_date_epoch`; a test reads them back through `read_manifest` and `provenance_problem` returns None.
  - CLI `build --jobs <n>` (argparse type refusing values below 1 or non-integers; default `os.cpu_count() or 1`); `_run` writes `jobs: <n>\n` as the build log's first line.
- [ ] Run the gates; commit.

**Interfaces:** Consumes Task 1. Produces the job field `lean_patch` and the CLI flag `--jobs`.

### Task 3: Container applies the patch; `make audit-toolchain BUILD_JOBS=`

```yaml-task
id: 3
description: Apply /work/lean.patch with git apply --check then git apply before CMake, and pass BUILD_JOBS from make to --jobs
role: executor
model: sonnet
tdd: required
requirements: [R5, R8]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_toolchain_inner tests.test_audit_toolchain_cli
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_toolchain_inner.py tests/test_audit_toolchain_inner.py
    exit_code: 0
  - cmd: make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0 BUILD_JOBS=0 NOGIT=false
    exit_code: 2
    stderr_match: 'BUILD_JOBS must be a positive integer'
  - cmd: python3 -m unittest tests.test_audit_toolchain
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_toolchain_inner.py, tests/test_audit_toolchain_inner.py, Makefile, scripts/audit_toolchain.py, tests/test_audit_toolchain.py, scripts/audit_toolchain_cli.py, tests/test_audit_toolchain_cli.py, tests/test_audit_external.py]
depends_on: [2]
```

**Files:** `scripts/audit_toolchain_inner.py` (`Job`, `load_job`, new `apply_lean_patch`, `build`), its test, `Makefile` (`audit-toolchain`).

- [ ] Failing tests (fake `run` as the existing inner tests do): `load_job` reads `lean_patch` as `str | None`, refusing other types; `build` with `lean_patch` runs `["git", "apply", "--check", path]` then `["git", "apply", path]` with `cwd=src/lean4` before the first `cmake`; a failing `--check` raises `StepError` whose text starts `lean_patch: does not apply`; with `null` no `git apply` runs.
- [ ] Implement `apply_lean_patch(layout, job, env)` and call it in `build` after `copy_inputs`.
- [ ] (Added in Phase 2, review.) The container passes the hashed bytes to `git apply --check -` and `git apply -` on stdin, so the reported digest is what git applied; `load_job` accepts only `null` or the literal `/work/lean.patch`, read with `O_NOFOLLOW` and an `S_ISREG` check. `tests/test_audit_external.py::MakeTargetTests` pins the Makefile: `BUILD_JOBS=3` appends `--jobs 3`, unset appends nothing, and `0`, `abc`, `01`, `-1` exit 2 with the message and run nothing.
- [ ] (Added in Phase 2, security review.) The manifest must record a measured value, and nothing the networked fetch container can write may be trusted. `apply_lean_patch` hashes the exact file it applies, and `facts` writes it as `facts.json`'s `lean_patch_sha256` (null when the job names no patch). On the host, `check_facts(plan, facts, staged)` takes the digest `stage_lean_patch` returned and refuses a missing or different `lean_patch_sha256` with `facts: lean_patch_sha256 <got> differs from the staged patch <want>` (values rendered with `json.dumps`); the CLI passes the staged digest through. Tests cover a tampered `/work/lean.patch` between staging and build (the fake driver reports a different hash) and the unpatched case (null on both sides).
- [ ] Makefile: `audit-toolchain: export BUILD_JOBS := $(BUILD_JOBS)`; when set, it must match `^[1-9][0-9]*$` or the recipe prints `make audit-toolchain: BUILD_JOBS must be a positive integer` to stderr and exits 2; then it appends `--jobs "$$BUILD_JOBS"`. `JOBS` is not read.
- [ ] The last gate overrides `NOGIT=false` so no build can start: on the base tree it exits 2 without the message (fails), with the check it exits 2 with it.
- [ ] Run the gates; commit.

### Task 4: The patch file, the pins and the amd64 image

```yaml-task
id: 4
description: Add audits/patches/lean4-readdir-sorted.patch, carry lean_patch in all three toolchains, and pin the amd64 image digest
role: executor
model: sonnet
tdd: not-applicable
requirements: [R1, R3, R4]
acceptance:
  - cmd: 'bash -c "echo \"6f0e225d9a00bc0226de4939a965ad86e3e29f1a43cc0143f6dd619499af3f4c  audits/patches/lean4-readdir-sorted.patch\" | sha256sum -c -"'
    exit_code: 0
  - cmd: python3 -m unittest tests.test_audit_toolchain
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_audit_source_checks.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 2
files_touched: [audits/patches/lean4-readdir-sorted.patch, audits/tools.json, audits/toolchain/Dockerfile, tests/test_audit_toolchain.py, tests/test_audit_source_checks.py]
depends_on: [3]
```

Data only (TDD waived: the loader and its tests are Task 1's; this task's gates run them on the real files).

- [ ] Copy `/tmp/claude-1000/s/444920976748/scratchpad/patchgen/lean4-readdir-sorted.patch` to `audits/patches/lean4-readdir-sorted.patch` byte for byte; the first gate checks the hash.
- [ ] `audits/tools.json`: add `"lean_patch": {"path": "audits/patches/lean4-readdir-sorted.patch", "sha256": "6f0e225d9a00bc0226de4939a965ad86e3e29f1a43cc0143f6dd619499af3f4c"}` to the `source` of v4.33.0, v4.34.1 and v4.36.0; set `builder.image` to the amd64 digest and `builder.dockerfile_sha256` to `sha256sum audits/toolchain/Dockerfile` after the next step.
- [ ] `audits/toolchain/Dockerfile` line 1: `FROM ubuntu:26.04@sha256:59ece4bf6b7ecc5850550e13c2703fd252715fa4b0108bddb402651f68274c4c`.
- [ ] `tests/test_audit_toolchain.py` `IMAGE` constant: the same digest.
- [ ] The two `manifest_sha256` pins stay as they are until Task 7.
- [ ] (Added in Phase 2, re-plan.) `tests/test_audit_source_checks.py` builds its fixture repo from the real `tools.json`: copy the real patch into the fixture repo and record its SHA-256 as `lean_patch_sha256` in the fixture manifests, so the fixture stays consistent with the real pins.
- [ ] Run the gates; commit.

### Task 5: The patch is a recorded and required input

```yaml-task
id: 5
description: List each lean_patch path of the run's tools.json in _input_paths, audit_external._required_inputs and the renderer's _patch_inputs
role: executor
model: sonnet
tdd: required
requirements: [R9]
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external tests.test_render_audit_site
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py scripts/render_audit_site.py tests/test_audit_external.py tests/test_render_audit_site.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, scripts/render_audit_site.py, tests/test_audit_external.py, tests/test_render_audit_site.py, tests/test_audit_toolchain.py]
depends_on: [4]
```

- [ ] Failing tests: for a `tools.json` whose `leanprover/lean4:*` entries carry `source.lean_patch`, each listing includes the path once; for one without (the shape of the three recorded runs) the lists are unchanged; a run doc whose `toolchain` is v4.34.1 still lists v4.33.0's and v4.36.0's patch paths when they differ from v4.34.1's.
- [ ] Implement `_lean_patches(tools: dict[str, Any]) -> list[str]` in both modules: every key starting `leanprover/lean4:` whose `source.lean_patch.path` is a string, in key order, de-duplicated. `_input_paths` reads the repo's `audits/tools.json` (through `ctx.frozen_blobs` when present, else the file) and appends it; `_required_inputs` (both modules) appends it.
- [ ] Run the gates; commit.

### Task 6: Site text for patched runs

```yaml-task
id: 6
description: Choose the source-trust and pin text from the run's own tools.json; patched runs get R10's and R11's text, others keep today's
role: executor
model: sonnet
tdd: required
requirements: [R10, R11]
acceptance:
  - cmd: python3 -m unittest tests.test_render_audit_site
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/render_audit_site.py tests/test_render_audit_site.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/render_audit_site.py, tests/test_render_audit_site.py]
depends_on: [5]
```

- [ ] Failing tests: a run whose recorded `tools.json` has no `lean_patch` renders exactly today's `SOURCE_TRUST` (run section and trust section) and `PIN_NOTE`; one where all source toolchains carry it renders `SOURCE_TRUST_PATCHED` and `PIN_NOTE_PATCHED` verbatim; one where only some carry it renders `plus, for <joined toolchains>, one local runtime patch,` in place of `plus one local runtime patch,`.
- [ ] Add the constants with the exact text of spec R10 (the quoted paragraph) and R11 (with `{pinned}` and `{unpinned}`).
- [ ] `_patched_toolchains(tools: object) -> list[str]`, `_source_trust(tools: object) -> str`; `_pin_note` picks the constant; `_trust_html(doc, audit, tools)`; `_run_section` reads the recorded `tools.json` through `reader.recorded(...)` and passes it to `_source_tree_section(run, doc, tools)`. A run with no recording commit gets today's text.
- [ ] Run the gates; commit.

**Orchestrator, after Task 6:** run `make test`; push the branch; open the PR as a draft; run V6; run V1 on `claude` and the 7950X (`ssh workstation`, checkout `~/git-repos/personal/math-proofs` at the branch head) for all three toolchains; then V2 and V3 on `claude`; ask the operator to run V4. Record every hash, file count, condition line and timing.

### Task 7: Pin the reproduced manifests

```yaml-task
id: 7
description: Set v4.34.1's and v4.36.0's manifest_sha256 to the V1 hashes and update the pinned-literal test
role: executor
model: sonnet
tdd: not-applicable
requirements: [R12]
acceptance:
  - cmd: 'python3 -c "import json,hashlib,pathlib,sys; t=json.load(open(\"audits/tools.json\")); c=pathlib.Path.home()/\".cache/math-proofs/audit-tools/lean-src\"; sys.exit(any(t[k][\"source\"][\"manifest_sha256\"]!=hashlib.sha256((c/(k.replace(\"/\",\"--\").replace(\":\",\"---\"))/\"MANIFEST.json\").read_bytes()).hexdigest() for k in (\"leanprover/lean4:v4.34.1\",\"leanprover/lean4:v4.36.0\")))"'
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_audit_source_checks.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 2
files_touched: [audits/tools.json, tests/test_audit_source_checks.py]
depends_on: [6]
```

Data only (TDD waived: the pin's consumer is tested in Task 1). Runs only after V1 shows equal hashes on both machines; the installed trees on `claude` are V1's.

- [ ] Write each tree's `MANIFEST.json` SHA-256 into its `source.manifest_sha256`, and the same two values into `PinsAndRecordTests.test_tools_json_pins_both_manifests`.
- [ ] Run the gates; commit.

**Orchestrator, after Task 7:** `make test`; V5's acceptance half: `make audit-pins FAMILY=beal-385` exits 0; mark the PR ready only after Phase 3.

## Non-goal check

Reviewer output: 3 CLEAR (N2, N3, N4), 2 UNCLEAR, no CONFLICT.

- N1 UNCLEAR: "Task 1 adds a provenance refusal to `_pin_reason` in `scripts/audit_external.py`, which is the pin check on the trees C15 to C17 use." Resolution: spec amendment N1 names R7's refusal in `_pin_reason` and `_require_v433_tree` as allowed; plan unchanged.
- N5 UNCLEAR: "the V1 verification says the clones 'may come from the local mirrors through the experiment wrapper'." Resolution: spec amendment N5 limits the non-goal to shipped code and allows mirror clones in evidence builds through a harness outside the repo; plan unchanged.

