# Audit source toolchain (C15 to C17) Implementation Plan

> **Status: DONE** (2026-12-19): PR 1 #24 and PR 2 #25 merged. Spec V2 (a full beal-385 run from master) and V3 (tamper tests) remain.

spec: docs/superpowers/specs/2026-12-17-audit-source-toolchain-design.md

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Build Lean v4.33.0, v4.34.1 and v4.36.0 and every C12 kernel from pinned source in Docker (`make audit-toolchain`), then add C15 to C17, which repeat C9, the C3/C11 exports and C12 with those binaries, alongside the release-binary checks.

**Architecture:** Two PRs. PR 1 is the builder. A new stdlib module `scripts/audit_toolchain.py` holds the pins loader, the manifest format and the host side of the build: tag checks, host clones, the two `docker run`s, the post-build checks, the manifest and the atomic install. A second stdlib module, `scripts/audit_toolchain_inner.py`, runs inside the container and does the build steps, the library bundling and the `DT_RPATH` binding. Between the PRs, spec V1 builds the three trees from master and compares the two `lean4export` builds with `cmp`. PR 2 wires the trees into `scripts/audit_external.py`: attestation, `/src-tc` binds, C15 to C17 and the R16 pins. It also changes the record and the family page (`scripts/render_audit_site.py`). C15 to C17 reuse C9's, the exports' and C12's helpers, given the binary paths as arguments, so N1 holds by construction and the existing C9, C11 and C12 tests guard it.

**Tech Stack:** Python 3 stdlib, `unittest`, Docker (builder only), bubblewrap, git. Lean appears only in V1 to V3.

## Global Constraints

- Stdlib only in every `scripts/audit_*.py` and `scripts/render_audit_site.py`. Extend `tests/test_audit_external.py` `StdlibOnlyTests` to cover `audit_toolchain.py` and `audit_toolchain_inner.py`. `audit_external.py` may import `audit_sources` and `audit_toolchain` and nothing else first-party.
- `docker` is invoked only from `scripts/audit_toolchain.py` (R9, N3). `scripts/audit_external.py` never names `docker`.
- Tests never run real `docker`, `cmake`, `make` (Lean's), `ldd`, `patchelf` or `lean`. Each fake is an executable written into a temp directory put first on `PATH` (the `write_exec` pattern of `tests/test_audit_external.py`). Each test redirects `HOME` and the cache root to a temp directory.
- Every git call strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE`; reuse `audit_external._outside`, `_git` and `_clone_at`.
- Directory names: `elan_name(toolchain)` turns `leanprover/lean4:v4.34.1` into `leanprover--lean4---v4.34.1`. It is defined once in `audit_toolchain.py`, and `audit_external._leanchecker_path` uses it.
- Tree layout: `<cache_root>/audit-tools/lean-src/<elan_name>/` holds `MANIFEST.json` and `prefix/`. The manifest's `root` is relative to the tree directory, for example `prefix` or `prefix/lean-4.34.1-linux`. The build log is `<cache_root>/audit-tools/lean-src/<elan_name>.build.log`, and the work directory is `<cache_root>/audit-tools/lean-src/work/<random>/`.
- In the sandbox, `<tree>/<root>` is bound read-only at `/src-tc/<elan_name>`.
- R11 and R13 decide where they conflict with the Design prose. C16 runs `/src-tc/<v4.34.1>/bin/lake -f lakefile.toml env <absolute path of the source lean4export>`, so the binary is named by absolute path and never looked up on `PATH`.
- Every new test file goes into the `tooling-scripts` shard of `tests/ci_shards.json`.
- No `noqa` and no analyzer suppressions. Use ruff 0.17.4 and pyright 1.1.411 from `.venv/bin`.
- `make test` takes about 19 min here, above the 600 s Bash cap, so task gates are scoped. The orchestrator runs `make test </dev/null` in the background once per PR, after that PR's last task.

## Verification Planning

- **Per PR:** `make test </dev/null` passes on the branch head: bats, `Ran N tests ... OK`, and the build and check-proofs lines.
- **Spec V1, after PR 1 merges, on `claude` from master:**
  - `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0`, then `v4.34.1`, then `v4.36.0`, each exit 0.
  - Record each build's time, compiler and manifest `root` in the PR 2 body.
  - `cmp` the source and release `lean4export` outputs on the C3 and C11 inputs of run `20261218T175746Z`. If they differ, stop: C16's rule is amended before Task 7.
  - Done 2026-12-19 from master 8af0aa3: all three builds exit 0 (2199 s, 2282 s, 1941 s; GNU 15.2.0; `root` `prefix`); manifest SHA-256s `fea0a43b…d471`, `436ad48d…6e0e`, `480ba571…3026`; all four `lean4export` outputs identical to the release ones, so R13 stands unamended.
- **Spec V2, after PR 2 merges:** a full `make audit FAMILY=beal-385` from master has C15, C16 and C17 `pass`. C16 reports all four exports byte-identical, and C17's log shows five kernels accepting each comparator.
- **Spec V3:** on a copy of the V2 setup, C15 to C17 are `error`:
  - with one byte of one tree file changed, with the R10 reason;
  - with one bundled library removed, with the `<binary> loads <path> from outside the tree` reason.

  Restored, they pass.

- **Edge cases covered by unit tests:**
  - a lightweight tag;
  - a moved tag, caught before any clone;
  - a Dockerfile hash mismatch;
  - a missing v4.33.0 tree;
  - a githash mismatch, which leaves no tree;
  - a changed byte, an extra file and an unpinned manifest;
  - a library resolving outside the tree;
  - a fake `lean` on `PATH` that must not run;
  - argv for C9 and C12 naming only release binaries in the same run as C15 to C17.

---

## PR 1: the builder

### Task 1: pins, loader and Dockerfile

```yaml-task
id: 1
description: tools.json source/builder pins with a stdlib loader, the pinned Dockerfile, and load_tools accepting the new keys
model: sonnet
tdd: required
requirements: [R1, R2, R16]
acceptance:
  - cmd: PYTHONPATH=tests .venv/bin/python -m unittest tests.test_audit_toolchain tests.test_audit_external.LoadToolsTests tests.test_audit_external.StdlibOnlyTests tests.test_ci_shards -q
    exit_code: 0
  - cmd: .venv/bin/ruff check scripts/audit_toolchain.py scripts/audit_external.py tests/test_audit_toolchain.py tests/test_audit_external.py
    exit_code: 0
  - cmd: .venv/bin/ruff format --check scripts/audit_toolchain.py scripts/audit_external.py tests/test_audit_toolchain.py tests/test_audit_external.py
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_toolchain.py scripts/audit_external.py tests/test_audit_toolchain.py tests/test_audit_external.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_toolchain.py, tests/test_audit_toolchain.py, audits/tools.json, audits/toolchain/Dockerfile, scripts/audit_external.py, tests/test_audit_external.py, tests/ci_shards.json]
depends_on: []
```

**Interfaces (Produces):**

- `class ToolchainError(Exception)`: the setup error the CLI maps to exit 3.
- `elan_name(toolchain: str) -> str`.
- `@dataclass(frozen=True) External: url: str; commit: str; tag: str | None`.
- `@dataclass(frozen=True) SourcePins: url: str; commit: str; targets: tuple[str, ...]; externals: dict[str, External]; manifest_sha256: str | None`.
- `@dataclass(frozen=True) Builder: image: str; dockerfile_sha256: str; leantar: External; con_leche: External`.
- `load_source_pins(path: Path, toolchain: str) -> SourcePins` and `load_builder(path: Path) -> Builder`, implementing R1. The checks:
  - every key is from an allow-list;
  - URLs are `https://`;
  - commits are 40 hex characters;
  - `image` matches `[^@\s]+@sha256:[0-9a-f]{64}`;
  - `manifest_sha256` is optional and is 64 hex characters when present.

  A missing or malformed field raises `ToolchainError` naming `tools.json: <toolchain>: <field>`.

- `audits/tools.json` carries the exact R2 values. Its new `leanprover/lean4:v4.33.0` and `v4.36.0` entries hold only `source`, and its top-level `builder` holds `dockerfile_sha256` = sha256 of the Dockerfile.
- `audits/toolchain/Dockerfile` has these lines:
  - `FROM ubuntu:26.04@sha256:a8417def3fc37c2d8cf513fe69ef871d415a45a27847779fae461c5047710edd`;
  - `apt-get install -y --no-install-recommends cmake gcc g++ make libgmp-dev libuv1-dev libssl-dev pkgconf git cargo rustc python3 patchelf ca-certificates`;
  - `ENV CC=gcc CXX=g++`.

  It installs no `elan` (N5).

- `audit_external.load_tools` accepts an optional `source` key beside `lean4export` and `lean4lean`. Its result is unchanged (N1).
- Tests:
  - the real `tools.json` loads for all three toolchains with the R2 values;
  - `builder.dockerfile_sha256` equals the Dockerfile's sha256;
  - the Dockerfile's `FROM` line equals `builder.image`, and no line names `elan`;
  - one malformed case per field.

### Task 2: in-container driver

```yaml-task
id: 2
description: audit_toolchain_inner.py, run inside the container, does the build steps, bundles libraries, sets DT_RPATH and writes facts.json, tested with fake tools
model: sonnet
tdd: required
requirements: [R5, R6, R7]
acceptance:
  - cmd: PYTHONPATH=tests .venv/bin/python -m unittest tests.test_audit_toolchain_inner tests.test_ci_shards -q
    exit_code: 0
  - cmd: .venv/bin/ruff check scripts/audit_toolchain_inner.py tests/test_audit_toolchain_inner.py
    exit_code: 0
  - cmd: .venv/bin/ruff format --check scripts/audit_toolchain_inner.py tests/test_audit_toolchain_inner.py
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_toolchain_inner.py tests/test_audit_toolchain_inner.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_toolchain_inner.py, tests/test_audit_toolchain_inner.py, tests/ci_shards.json]
depends_on: [1]
```

**Interfaces (Produces):**

- The CLI is `python3 /driver/inner.py fetch|build /work/job.json`. The job file holds `toolchain`, `version` (for example `4.34.1`), `commit`, `targets`, `externals` and `jobs`.
- `fetch` mode runs `cargo fetch --locked --manifest-path /in/<name>/Cargo.toml` for `leangz` (always; a missing clone fails) and, for v4.36.0, `nanoda` and `con-ron`, with `CARGO_HOME=/work/cargo`, and does nothing else. It reads the read-only host clones under `/in`: only `build` copies them into `/work/src`, once. (Amended 2026-12-18, Task 2 spec review: the fetch run has nothing in `/work/src`.)
- `build` mode runs these steps in order. Each step is a function that raises `StepError("<step>: exited <rc>")`.
  1. `copy_inputs`: `cp -a /in/<name> /work/src/<name>` for each clone.
  2. `build_leantar`: `cargo build --release --locked --offline` in `leangz`, then prepend its `target/release` directory to `PATH`.
  3. `build_lean`: three commands:
     - `cmake --preset release -B build/release -DCMAKE_INSTALL_PREFIX=/work/prefix -DCMAKE_C_COMPILER=gcc -DCMAKE_CXX_COMPILER=g++`;
     - `make -C build/release -j<jobs>`;
     - if `targets` is non-empty, `make -C build/release/stage1 -j<jobs> <targets>`.

     Then `make -C build/release install`.

  4. `find_root(prefix) -> Path`: the one directory at depth 0 or 1 under `/work/prefix` that contains `bin/lean`. Zero or several fail.
  5. Per toolchain:
     - v4.36.0: `con_leche`, which runs `lake build con-leche` in `/work/src/con-leche` with `PATH=/v4330/bin:<PATH without lake or elan>`, then copies `.lake/build/bin/con-leche` to `<root>/bin/`;
     - v4.34.1: `lean4export`, which runs `lake build` with `<root>/bin` first on `PATH`, then copies the binary to `<root>/lean4export/lean4export`.
  6. `bundle_libraries(root)`, implementing R7:
     - ELF files are found by the `\x7fELF` magic;
     - `ldd` output is parsed with `parse_ldd(text) -> list[tuple[str, str | None]]`, where `None` stands for `not found`;
     - every resolved path outside `root` whose name is not in `GLIBC = {"linux-vdso.so.1","libc.so.6","libm.so.6","libdl.so.2","libpthread.so.0","librt.so.1","ld-linux-x86-64.so.2"}` is copied to `<root>/lib/bundled/`;
     - this repeats until no new library is found;
     - every ELF under the root then gets `patchelf --force-rpath --set-rpath '$ORIGIN/<rel to lib/bundled>[:<old rpath>]'`.

     `LD_LIBRARY_PATH` is never set.

  7. `facts`: write `/work/facts.json` with these keys:
     - `root` (relative to `/work`);
     - `githash` (`<root>/bin/lean --githash`) and `version` (`--version`);
     - `checkouts`, mapping `{url: [commit, ...]}` for every `.git` under `/work/src` and `build/`, read with `git config remote.origin.url` and `rev-parse HEAD`;
     - `cargo_locks`, mapping `{rel path: sha256}`;
     - `packages_sha256`, the sha256 of the `dpkg-query -W` output.
- Tests:
  - `parse_ldd` on the `=>`, bare, `not found` and vdso forms;
  - bundling over a fake tree, with fake `ldd` and `patchelf` scripts that log their argv;
  - `find_root` with 0, 1 and 2 candidates;
  - the step order of `build` under fake `cmake`, `make`, `cargo`, `lake` and `lean`;
  - a failing step names itself.

### Task 3: host preflight, clones and docker runs

```yaml-task
id: 3
description: audit_toolchain.py build preflight (refusals, tag check, Dockerfile hash), host clones and the two docker run argvs
model: sonnet
tdd: required
requirements: [R3, R4]
acceptance:
  - cmd: PYTHONPATH=tests .venv/bin/python -m unittest tests.test_audit_toolchain -q
    exit_code: 0
  - cmd: .venv/bin/ruff check scripts/audit_toolchain.py tests/test_audit_toolchain.py
    exit_code: 0
  - cmd: .venv/bin/ruff format --check scripts/audit_toolchain.py tests/test_audit_toolchain.py
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_toolchain.py tests/test_audit_toolchain.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_toolchain.py, tests/test_audit_toolchain.py]
depends_on: [2]
```

**Interfaces (Produces):**

- `tag_commit(url: str, tag: str, runner) -> str` implements R3 as amended. It runs `git ls-remote <url> refs/tags/<tag> refs/tags/<tag>^{}` and prefers the `^{}` line. With no line it raises `ToolchainError("<project>: tag <tag> not found")`.
- `preflight(toolchain, tools_path, cache_root) -> Plan` runs, in this order:
  1. refuse a toolchain with no `source` pin;
  2. for each tagged external, compare `tag_commit` with the pin, before any clone;
  3. check the Dockerfile sha256;
  4. for v4.36.0, require the v4.33.0 tree to pass `verify_tree`, or name `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0`.

  `verify_tree(tree: Path) -> str | None` belongs to this task: it re-hashes every file against `MANIFEST.json` and returns the first difference.

- `clone_all(plan, work: Path)` uses `audit_external._clone_at` for Lean, every external, `leangz`, `con-leche` (v4.36.0) and `lean4export` at its existing v4.34.1 pin (v4.34.1). Clones land in `work/in/<name>`.
- `git_config(plan, work) -> str`: one `[url "file:///in/<name>"] insteadOf = <url>` per clone, written to `work/rw/gitconfig`.
- `image_argv(builder, dockerfile_dir) -> list[str]`: `docker build -t math-proofs-audit-toolchain:<sha12> -f <Dockerfile> <dir>`.
- `fetch_argv(plan, work) -> list[str]` and `build_argv(plan, work, v4330_root: Path | None) -> list[str]` produce argvs of this shape:

  ```
  docker run --rm --user <uid>:<gid>
    -v <work>/in:/in:ro -v <work>/rw:/work -v <scripts>/audit_toolchain_inner.py:/driver/inner.py:ro
    [-v <v4330 root>:/v4330:ro]
    -e HOME=/work/home -e GIT_CONFIG_GLOBAL=/work/gitconfig -e GIT_ALLOW_PROTOCOL=file
    -e CARGO_HOME=/work/cargo
  ```

  `build_argv` adds `--network none` and `-e CARGO_NET_OFFLINE=true`. `fetch_argv` adds neither.

- Tests use a fake `git` and a fake `docker` that log argv:
  - a moved tag stops the build before any `clone`;
  - a lightweight tag is accepted;
  - a missing tag is refused;
  - a Dockerfile hash mismatch is refused;
  - v4.36.0 without a v4.33.0 tree is refused, with the remedy named;
  - `build_argv` contains `--network none`, and `/work` is its only writable mount.

### Task 4: post-build checks, manifest, install and make target

```yaml-task
id: 4
description: the build CLI end to end with commit and githash checks (R6), MANIFEST.json and atomic install (R8), work cleanup, make audit-toolchain, and docker never in make audit (R9)
model: sonnet
tdd: required
requirements: [R6, R8, R9]
acceptance:
  - cmd: PYTHONPATH=tests .venv/bin/python -m unittest tests.test_audit_toolchain tests.test_audit_toolchain_cli tests.test_audit_external.StdlibOnlyTests tests.test_ci_shards -q
    exit_code: 0
  - cmd: .venv/bin/ruff check scripts/audit_toolchain.py scripts/audit_toolchain_cli.py tests/test_audit_toolchain.py tests/test_audit_toolchain_cli.py
    exit_code: 0
  - cmd: .venv/bin/ruff format --check scripts/audit_toolchain.py scripts/audit_toolchain_cli.py tests/test_audit_toolchain.py tests/test_audit_toolchain_cli.py
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_toolchain.py scripts/audit_toolchain_cli.py tests/test_audit_toolchain.py tests/test_audit_toolchain_cli.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_toolchain.py, scripts/audit_toolchain_cli.py, tests/test_audit_toolchain.py, tests/test_audit_toolchain_cli.py, tests/ci_shards.json, tests/test_audit_external.py, Makefile]
depends_on: [3]
```

**Interfaces (Produces):**

- `check_facts(plan, facts: dict) -> None` implements R6:
  - every pinned external URL appears in `checkouts`, and all its commits equal the pin;
  - so do `leangz`, `con-leche` and `lean4export`;
  - `githash == source.commit`;
  - `version` contains `version <x.y.z>`.

  It raises `ToolchainError("<project or lean>: <found> differs from pin <pin>")`.

- `write_manifest(tree_tmp, root_rel, facts, plan) -> str` writes `MANIFEST.json` with these keys and returns its sha256:
  - `root`;
  - `files`, mapping `{rel: sha256}` for every regular file under the root, bundled libraries included;
  - `image`, `dockerfile_sha256` and `packages_sha256`;
  - `commits`: Lean, every external and the builder pins;
  - `cargo_locks`, `githash` and `version`;
  - for v4.36.0, `v4330_manifest_sha256`.
- `install(tree_tmp, final) -> None`: rename an existing `final` aside to `<final>.old-<pid>`, rename `tree_tmp` to `final`, then remove the aside copy.
- `main(argv) -> int` lives in a new `scripts/audit_toolchain_cli.py` (amended 2026-12-18 after Task 3's review: `audit_toolchain.py` stays stdlib-only with no first-party import, so the CLI wires `audit_external.toolchain_git` and `toolchain_clone` into `preflight` and `clone_all`; `docker` stays out of `audit_external.py`). It catches `ToolchainError` and `audit_external.SetupError` (exit 3). Add the new test file to the `tooling-scripts` shard and extend `StdlibOnlyTests` to allow the CLI's first-party imports (`audit_toolchain`, `audit_external`):
  - `build --toolchain <t>` runs `preflight`, `clone_all`, the image build, fetch, build, `check_facts`, then `write_manifest` into a temp sibling, then `install`;
  - it prints `manifest sha256 <hex>`;
  - the work directory is removed in a `finally`;
  - all output is teed to the build log;
  - exit codes: 0 ok, 1 build step failed (naming the step), 3 setup error.
- The Makefile target `audit-toolchain` validates `TOOLCHAIN` against `^leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+$`, then runs `$(NOGIT) python3 scripts/audit_toolchain_cli.py build --toolchain "$$TOOLCHAIN"`. Add it to `.PHONY`.
- Tests:
  - a githash mismatch leaves no tree under the final name, and `work/` is removed;
  - an external at a different commit fails, naming it;
  - an existing tree is replaced;
  - the manifest lists bundled libraries;
  - `make audit-toolchain` without `TOOLCHAIN` exits 2, naming the variable;
  - R9: `scripts/audit_external.py` contains no `docker` token, and the Makefile `audit:` recipe does not name `audit_toolchain`.

### Task 5: PR 1 docs

```yaml-task
id: 5
description: CLAUDE.md layout and quick reference, README quick reference for make audit-toolchain (docs-only, no behaviour change, so no TDD)
model: sonnet
tdd: not-applicable
requirements: [R3]
acceptance:
  - cmd: python3 scripts/check_project_readmes.py --stage 1
    exit_code: 0
  - cmd: '[ "$(wc -c < CLAUDE.md)" -le 30000 ]'
    exit_code: 0
  - cmd: grep -q 'make audit-toolchain' CLAUDE.md README.md
    exit_code: 0
max_retries: 2
files_touched: [CLAUDE.md, README.md]
depends_on: [4]
```

- CLAUDE.md Layout lists:
  - `scripts/audit_toolchain.py`: the source-toolchain builder (`make audit-toolchain`), the only caller of `docker`;
  - `scripts/audit_toolchain_inner.py`: run inside the container;
  - `audits/toolchain/Dockerfile`.
- Quick Reference: `make audit-toolchain TOOLCHAIN=<toolchain>`, which builds Lean and the C12 kernels from pinned source in Docker into `~/.cache/math-proofs/audit-tools/lean-src/`; build `v4.33.0` before `v4.36.0`.
- The README Quick Reference gets the same line. Keep CLAUDE.md under 30,000 bytes.

**Orchestrator, PR 1:** run `make test </dev/null` in the background, run Phase 3, open the PR as a draft, mark it ready once the gates pass, and watch CI. The operator merges.

**Orchestrator, V1 (after PR 1 merges, from master, background, hours):**

1. Run the three builds in order; record each one's time, `gcc --version` and the manifest `root`.
2. On a copy of run `20261218T175746Z`, run the source `lean4export` through `/src-tc/<v4.34.1>/bin/lake -f lakefile.toml env`. This is a scratch driver calling `audit_external.run_sandboxed`, with `--ro-bind <tree>/<root> /src-tc/leanprover--lean4---v4.34.1` added to the options. Write the same four exports, then `cmp` each against the release export.
3. Act on the result:
   - any difference: stop and amend R13 before Task 7;
   - all identical: record `cmp` exit 0 for all four.

---

## PR 2: the checks

### Task 6: attestation, src-tc binds and R16 pins

```yaml-task
id: 6
description: Sandbox binds source trees at /src-tc, the audit attests them (re-hash, manifest pin, commits, ldd in the sandbox) before C15 to C17, results.json source_toolchains, and the R16 manifest_sha256 pins from V1
model: sonnet
tdd: required
requirements: [R10, R11, R16]
acceptance:
  - cmd: PYTHONPATH=tests .venv/bin/python -m unittest tests.test_audit_source_checks tests.test_audit_external.BwrapArgvTests tests.test_audit_external.ResultsFileTests tests.test_audit_toolchain tests.test_ci_shards -q
    exit_code: 0
  - cmd: .venv/bin/ruff check scripts/ tests/test_audit_source_checks.py
    exit_code: 0
  - cmd: .venv/bin/ruff format --check scripts/ tests/test_audit_source_checks.py
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_external.py scripts/audit_toolchain.py scripts/render_audit_site.py tests/test_audit_source_checks.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, scripts/audit_toolchain.py, scripts/render_audit_site.py, audits/tools.json, tests/test_audit_source_checks.py, tests/ci_shards.json]
depends_on: [5]
```

**Interfaces (Produces):**

- `Sandbox.src_trees: tuple[tuple[Path, str], ...] = ()`. `bwrap_options` emits `--ro-bind <host root> /src-tc/<name>` for each entry after the `/tools` bind. The default empty tuple leaves today's argv unchanged (N1; the existing `BwrapArgvTests` pass unchanged).
- `Sandbox.bind_elan: bool = True`. When false, `bwrap_options` emits neither `--dir /home/audit` nor the `--ro-bind <elan> /home/audit/.elan` pair (R11 amendment): every C15 to C17 sandbox, the R10 `ldd` sandbox included, is built with `bind_elan=False` and non-empty `src_trees`. The default keeps today's argv. A test asserts no `.elan` path appears in a `bind_elan=False` argv.
- `SOURCE_TOOLCHAINS = ("leanprover/lean4:v4.34.1", "leanprover/lean4:v4.36.0")`.
- `attest_sources(ctx) -> str | None` returns the first R10 reason. It runs once, before the first of C15 to C17, and caches its result in `ctx.source_attestation`. It checks:
  - `verify_tree`;
  - `sha256(MANIFEST.json) == manifest_sha256`, else `source toolchain <t>: manifest not pinned`, or the "differs" form;
  - the manifest's `commits` against `tools.json`;
  - inside a sandbox with `src_trees`, `/usr/bin/ldd` on `lake`, `lean`, `leanchecker` and `lean4export` (v4.34.1), and on `lake`, `lean`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche` and `con-ron` (v4.36.0).

  Every library must lie under `/src-tc/<name>/` or be in `GLIBC`, else `<binary> loads <path> from outside the tree`.

- `results.json` gains `source_toolchains`, mapping `{toolchain: manifest sha256}`. `_input_paths`, `_required_inputs` and the renderer's `_required_inputs` add `scripts/audit_toolchain.py`.
- `audits/tools.json` gets `manifest_sha256` for v4.34.1 and v4.36.0: the values V1 printed.
- Tests use fake trees and a fake `ldd`, and cover:
  - pass;
  - a missing tree;
  - a changed byte;
  - an extra file;
  - a commit differing from `tools.json`;
  - an unpinned and a mismatching `manifest_sha256`;
  - an outside library;
  - a `not found` library.

### Task 7: C15 and C16

```yaml-task
id: 7
description: C15 (source leanchecker --fresh) and C16 (source lean4export, byte comparison) through the source lake env, reusing C9 and export helpers parameterised by binary paths
model: sonnet
tdd: required
requirements: [R11, R12, R13]
acceptance:
  - cmd: PYTHONPATH=tests .venv/bin/python -m unittest tests.test_audit_source_checks tests.test_audit_external.C9Tests tests.test_audit_external.C3Tests tests.test_audit_external.C11Tests -q
    exit_code: 0
  - cmd: .venv/bin/ruff check scripts/audit_external.py tests/test_audit_source_checks.py
    exit_code: 0
  - cmd: .venv/bin/ruff format --check scripts/audit_external.py tests/test_audit_source_checks.py
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_external.py tests/test_audit_source_checks.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_source_checks.py]
depends_on: [6]
```

**Interfaces (Produces):**

- `_c9_one(ctx, index, module, evidence, *, lake: str = "lake", checker: str | None = None, sandbox_trees=())` keeps its defaults, which reproduce today's C9 argv.
- `check_c15(ctx)` behaves as follows:
  - an `attest_sources` reason makes it `error`;
  - `_manifest_gate` runs first;
  - per solution module, it runs `["/src-tc/<v4.34.1>/bin/lake", "-f", "lakefile.toml", "env", "/src-tc/<v4.34.1>/bin/leanchecker", "-v", "--fresh", module]` in `sol` with `src_trees`, under C9's pass rule.
- `_export_cmd(..., lake="lake", exporter=None)` keeps today's defaults. `check_c16(ctx)`:
  - errors on an attestation reason;
  - for each comparator, exports the challenge (`pristine`, `C3_WRITABLE` with `exports/source/challenge`) and the solution (`sol`, `exports/source/solution`) with the source `lake` and `/src-tc/<v4.34.1>/lean4export/lean4export`;
  - fails with `<name>: source-built export missing` or `<name>: source-built export differs from release export (<src sha> vs <rel sha>)`, where `<name>` is `exports/<kind>/<cmp>.ndjson`.
- Tests:
  - C15 and C16 pass and fail on their rules with fake binaries;
  - C16 reports missing when the fake writes nothing, and differs on one byte, with both digests;
  - a fake `lean` first on `PATH` exits 99 if called, and the C15 and C16 runs stay green;
  - the env seen by the fake has `LEAN_SYSROOT` starting with `/src-tc/` (the fake `lake env` sets it from its own path);
  - fake release `lake`, `lean`, `lean4export` and `leanchecker` in the elan directory exit 99 if run, and C15 and C16 stay green (R11 amendment).

### Task 8: C17, registry and the argv test

```yaml-task
id: 8
description: C17 (source lake comparator with bin_dir under /src-tc) reusing C12 helpers; CHECKS order C12, C15, C16, C17, C13 and prerequisites; one run's argv shows C9/C12 on release binaries and C15 to C17 on /src-tc only
model: sonnet
tdd: required
requirements: [R11, R14, R15]
acceptance:
  - cmd: PYTHONPATH=tests .venv/bin/python -m unittest tests.test_audit_source_checks tests.test_audit_external.C12Tests tests.test_audit_external.PlanChecksTests tests.test_audit_external.PrerequisiteTests tests.test_audit_external.RunSequenceTests -q
    exit_code: 0
  - cmd: .venv/bin/ruff check scripts/audit_external.py tests/test_audit_source_checks.py tests/test_audit_external.py
    exit_code: 0
  - cmd: .venv/bin/ruff format --check scripts/audit_external.py tests/test_audit_source_checks.py tests/test_audit_external.py
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_external.py tests/test_audit_source_checks.py tests/test_audit_external.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_source_checks.py, tests/test_audit_external.py]
depends_on: [7]
```

**Interfaces (Produces):**

- `_comparator_cmd(name, bin_dir=COMPARATOR_BIN)` and `_write_configs(ctx, bin_dir=COMPARATOR_BIN, subdir="cmp")` keep today's defaults. `check_c17(ctx)`:
  - errors on an attestation reason;
  - writes configs to `cmp-source/` with `bin_dir=/src-tc/<v4.36.0>/bin`;
  - runs `/src-tc/<v4.36.0>/bin/lake comparator` per comparator with `src_trees`, with C12's judge, timeout rule and kernel evidence.
- `CHECKS` gains `C15`, `C16` and `C17` between `C12` and `C13`. `PREREQUISITES` adds `C15: (C5,)`, `C16: (C3, C11)` and `C17: (C3, C11, C16)`. Update the existing tests that pin `CHECKS` or `PREREQUISITES` in the same task.
- Tests:
  - C17 pass and fail with a fake `lake` (reuse the C12 fake's output vocabulary);
  - in one fake run of C9, C12, C15, C16 and C17, every argv that C9 and C12 log starts with `/home/audit/.elan/` or `lake`, and every argv that C15 to C17 log names only `/src-tc/` binaries;
  - `plan_checks({"C17"})` includes C3, C5, C11 and C16;
  - fake release `lake`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche` and `con-ron` in the elan directory exit 99 if run, and C17 stays green; C17's argv has no `.elan` path (R11 amendment).
- Remove the duplicate `"scripts/audit_toolchain.py"` entry from `RecordRequiredInputTests.REQUIRED` in `tests/test_audit_external.py` (PR 1 review leftover).

### Task 9: record and family page

```yaml-task
id: 9
description: record copies source_toolchains and manifests, publishes C15 and C16 by id and status and C17's log filtered like C12's; the family page lists source-run kernels with commits and the trusted base
model: sonnet
tdd: required
requirements: [R15, R17]
acceptance:
  - cmd: PYTHONPATH=tests .venv/bin/python -m unittest tests.test_audit_source_checks tests.test_render_audit_site tests.test_audit_external.RecordContentTests tests.test_audit_external.RecordC12Tests -q
    exit_code: 0
  - cmd: .venv/bin/ruff check scripts/ tests/test_audit_source_checks.py tests/test_render_audit_site.py
    exit_code: 0
  - cmd: .venv/bin/ruff format --check scripts/ tests/test_audit_source_checks.py tests/test_render_audit_site.py
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_external.py scripts/render_audit_site.py tests/test_audit_source_checks.py tests/test_render_audit_site.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, scripts/render_audit_site.py, tests/test_audit_source_checks.py, tests/test_render_audit_site.py]
depends_on: [8]
```

**Interfaces (Produces):**

- `RECORD_LOGGED` adds `C17`, filtered by `_c12_vocabulary`. C15 and C16 are not in `RECORD_PUBLIC`.
- `record` copies each tree's `MANIFEST.json` to `source_toolchains/<elan_name>.MANIFEST.json`, after checking its sha256 against `results.json`'s `source_toolchains`.
- The family page gets a `<h4>kernels from source</h4>` table (`toolchain | commit | kernels`), built from the recorded `source_toolchains` and manifests. Below it is one paragraph that states the R15 text: an independent, unstamped stage-1 build, not a reproduction of the shipped stage-2 binaries; and the trusted list (`stage0/`, base image and Ubuntu packages including bundled GMP, libuv and OpenSSL, crates under each `Cargo.lock`'s checksums, host glibc). A run without `source_toolchains` shows neither.
- R17 on the page: the C12 heading and kernel list say five kernel configurations of four implementations (Lean's kernel twice: comparator's default check and `leanchecker-paranoid`; then nanoda, con-leche, con-ron), with `leanchecker --fresh` and the patched lean4lean named as separate replays; a run without `source_toolchains` gets a note that its kernels are Lean's release binaries, not built from source by this audit (a run with them does not); beside `dupskips: <n>` one sentence explains the patch (a definition or theorem structurally identical to one already loaded is skipped; any declaration that differs still goes to the kernel) and links `audits/patches/lean4lean-dupskip.patch` on GitHub at the recorded commit; the check table gets a fixed `C8: retired (a strict subset of C9's --fresh replay)` row in id order.
- Tests: the record keeps C17's vocabulary lines only, keeps C15's and C16's details out, and copies the manifests; the page renders the table and the paragraph, and omits both for an old run; the release-binary note appears for a run without `source_toolchains` and not for one with them; the dupskip sentence and patch link, the C8 row and the four-implementation wording render.

### Task 10: PR 2 docs

```yaml-task
id: 10
description: ADR-0007 amendment for source-built kernels and Docker, CLAUDE.md checks list, README kernel wording, plan index row (docs-only, no behaviour change, so no TDD)
model: sonnet
tdd: not-applicable
requirements: [R15, R17]
acceptance:
  - cmd: python3 scripts/check_project_readmes.py --stage 1
    exit_code: 0
  - cmd: '[ "$(wc -c < CLAUDE.md)" -le 30000 ]'
    exit_code: 0
  - cmd: grep -q 'C17' docs/adr/0007-external-proof-audit.md
    exit_code: 0
max_retries: 2
files_touched: [docs/adr/0007-external-proof-audit.md, docs/adr/README.md, CLAUDE.md, README.md, docs/superpowers/README.md]
depends_on: [9]
```

- ADR-0007 gains a dated amendment. It covers:
  - C15 to C17 and why they run alongside the release checks;
  - Docker for the builder only;
  - the unstamped stage-1 trust statement and the trusted base;
  - `DT_RPATH` bundling;
  - the manifest pin.
- Update the ADR index row and the CLAUDE.md audit lines to name C15 to C17.
- README (R17): "Five independent kernels" becomes five kernel configurations of four implementations, Lean's kernel listed once with both modes, `leanchecker --fresh` and the patched lean4lean as separate replays; the release-binary sentence says the source-built re-check is C15 to C17.
- `docs/superpowers/README.md`: the plan row reads `In progress (PR 2)` until merge.

**Orchestrator, PR 2:** run `make test </dev/null`, run Phase 3, open a draft PR (whose body carries the V1 build times, compiler, roots and `cmp` result), mark it ready, and watch CI. After the merge, run V2 (a full run from master, then `make audit-record` and `make audit-site`) and V3 (on a copy).

## Non-goal check

Reviewer (fresh Opus subagent, 2026-12-18), on this plan against N1 to N5: 5 CLEAR, 0 CONFLICT, 0 UNCLEAR.

- N1 CLEAR: the new parameters of `_c9_one`, `_export_cmd`, `_comparator_cmd`, `_write_configs` and `Sandbox.src_trees` default to today's argv; the existing C9, C11 and C12 tests guard it.
- N2 CLEAR: every build package is installed by `apt-get` inside the image; nothing on the host.
- N3 CLEAR: Task 4 tests that `audit_external.py` has no `docker` token and that the `audit:` recipe does not name `audit_toolchain`.
- N4 CLEAR: stage 1 is built from the in-tree `stage0/`, which is never rebuilt.
- N5 CLEAR: only the `fetch` run has network (`cargo fetch`); `build_argv` adds `--network none` and `CARGO_NET_OFFLINE=true`; the Dockerfile names no `elan`.

No resolution needed. Plan-time amendment: R3 (lightweight tags), in the spec's `## Amendments`.
