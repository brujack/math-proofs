# External proof audit: kernels built from source

- **Date:** 2026-12-17
- **Status:** Draft
- **Related:** `docs/superpowers/specs/2026-12-16-external-proof-audit-design.md` (the audit tool; C9, C11 and C12), `docs/superpowers/specs/2026-12-17-audit-statement-source-design.md` (C14), ADR-0007 (the audit sandbox and publication policy)

## Problem

Every kernel in the audit runs from a binary elan downloaded: Lean v4.34.1's `leanchecker` in C9, its `lean4export` build in C3 and C11, and v4.36.0's `lake comparator` with its five kernels (Lean paranoid, Lean default, nanoda, con-leche, con-ron) in C12. A pass therefore trusts that those release binaries were built from the source they claim. The audit already builds `lean4export` and `lean4lean` from pinned source; the kernels themselves it takes on trust.

This spec builds both toolchains, and every kernel C12 uses, from pinned source in a Docker image, and adds three checks that repeat C9, the C3 and C11 exports, and C12 with the source-built binaries, alongside the release-binary checks (operator, 2026-12-17: scope C, Docker, alongside, a separate build target).

## Measurements (2026-12-17, on `claude`)

| What                           | Command                                                             | Result                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
| ------------------------------ | ------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Lean tags                      | `gh api repos/leanprover/lean4/git/ref/tags/<tag>`                  | `v4.34.1` → commit `5045d0056413266e57c625dcd7c365b10e377c52`; `v4.36.0` → commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`                                                                                                                                                                                                                                                                                                                                                |
| Kernels in v4.36.0's own build | `src/CMakeLists.txt` at `611c117b` (lines 385–395, 1045–1135)       | `ExternalProject_Add` fetches and builds `libuv` (tag `v1.48.0`), `lean4lean` from `https://github.com/Kha/lean4lean` (tag `lean4-bundle-4.35`), `nanoda_lib` (`4c544ed4099c8227f07d5de77ad1e69fb0740a27`, `cargo build --release --locked`), `con-leche` (`b46cb0e6138d975e657857526839a3c7d8a1df20`, `lake build`), `con-ron` (`cb54c9a4e5f604a678b0230f96b8358b9fd73c82`, `cargo build --release --locked`) and `lean-beam` (`10c7238efd7915bba2a7cca951c32b8485b8fa2e`) |
| Tags those pins name           | `gh api .../git/ref/tags/...`                                       | `lean4-bundle-4.35` → commit `456abe5015fc8f54ea595561fc39523d7733c93f`; libuv `v1.48.0` → annotated tag of commit `e9f29cb984231524e3931aa0ae2c5dae1a32884e`; both are movable refs                                                                                                                                                                                                                                                                                        |
| v4.34.1's external projects    | `src/CMakeLists.txt` at `5045d005`                                  | only `libuv` (tag `v1.48.0`)                                                                                                                                                                                                                                                                                                                                                                                                                                                |
| How comparator finds kernels   | `src/lake/Lake/CLI/Check.lean` at `611c117b`, lines 575–579 and 632 | each kernel is an executable named relative to the toolchain's sysroot: `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`; a source-built sysroot therefore supplies all five                                                                                                                                                                                                                                                                       |
| Build instructions             | `doc/make/index.md` at `611c117b`                                   | needs CMake, GMP and libuv; `cmake --preset release`; official releases use Clang                                                                                                                                                                                                                                                                                                                                                                                           |
| Host build tools               | `which cmake`; `dpkg -l libgmp-dev libuv1-dev`                      | none installed; Docker 29.10.2, native amd64                                                                                                                                                                                                                                                                                                                                                                                                                                |
| Base image                     | `docker buildx imagetools inspect ubuntu:26.04`                     | `sha256:a8417def3fc37c2d8cf513fe69ef871d415a45a27847779fae461c5047710edd`                                                                                                                                                                                                                                                                                                                                                                                                   |
| Times of the counterparts      | V1 run from `9d48b8b` and the C12 probe                             | C9 2,694 s; C12 1 h 26 min                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
| Kernels are not in the default build | `src/CMakeLists.txt` at `611c117b`; `.github/workflows/build-template.yml` lines 235–271 | `lean4lean`, `nanoda`, `con-leche`, `con-ron` and `lean-beam` are `EXCLUDE_FROM_ALL ON`; `leanchecker-paranoid` is a non-`ALL` target; release CI runs `make leanchecker-paranoid`, then installs elan and runs `make lean4lean con-leche`, then `make nanoda con-ron` |
| Toolchains the Lean-written kernels pin | `lean-toolchain` at each pin | `con-leche@b46cb0e6`: `leanprover/lean4:v4.33.0`; `lean4lean@456abe50`: `leanprover/lean4-nightly:nightly-2026-09-06` |
| con-leche under v4.36.0 | `lake build con-leche` at `b46cb0e6` with the release v4.36.0 `lake`, in bwrap, offline (con-leche has no Lake dependencies) | exit 1: `ConLeche/Kernel/Expr.lean:802:17: Application type mismatch`, `stuck at solving universe constraint` |
| Other fetches of Lean's build | root `CMakeLists.txt` at each tag | `cadical` tag `rel-2.1.2` → `3ff42f04384489916f017acd6d5e7cbfa7257be7` (all three); `mimalloc` tags `v3.4.5` → `acf2fdd329f9dc2a7ffe3f12a133fe7175e39378` (v4.36.0), `v3.4.4` → `1f06f694972279bbc7ec72902e8570f5784d0fc9` (v4.34.1), `v2.2.3` → `94036de6fe20bfd8a73d4a6d142fcf532ea604d9` (v4.33.0); `leantar` `v0.1.20` downloaded prebuilt from GitHub releases with no checksum unless `find_program(LEANTAR leantar)` finds one; `leangz` tag `v0.1.20` → `46485d0eca748ed2d2678e70d59949bbc602f32c` |
| v4.33.0 tag | `gh api repos/leanprover/lean4/git/ref/tags/v4.33.0` | commit `d8b18978322de05a8f3dba51ef03cf5461676c17`; its `src/CMakeLists.txt` fetches only `libuv` (`v1.48.0`) |
| Source write at stage 1 | `src/CMakeLists.txt:1334` at `611c117b`; `CMakePresets.json` | `configure_file(... ${LEAN_SOURCE_DIR}/lakefile.toml)`; the `release` preset's `binaryDir` is `${sourceDir}/build/release`: the build writes into the source tree |

Populations: the toolchains the beal-385 family uses, and v4.33.0 for con-leche, on this machine. Build times are not measured yet (V1).

## Design

### What is built, and with what

Three Lean toolchains are built from tagged source: v4.34.1 (the audited toolchain: `leanchecker` for C15 and `lean4export` for C16), v4.36.0 (`lake comparator` and the kernels C12 uses: Lean default, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`) and v4.33.0, built only because `con-leche` at its pin declares `leanprover/lean4:v4.33.0` and does not compile with v4.36.0 (measured: `ConLeche/Kernel/Expr.lean:802:17: Application type mismatch`). `lean4lean` and `lean-beam` are not built: C12 uses neither.

Lean's build fetches more than its kernels (root `CMakeLists.txt`): `cadical` (tag `rel-2.1.2`) and `mimalloc` (a tag per version) by git, and a prebuilt `leantar` binary from GitHub releases with no checksum unless a `leantar` is already on `PATH`. Every git fetch is pinned to a commit and checked after the build; `leantar` is built from source (`digama0/leangz`, `cargo build --release --locked` at the commit its `v0.1.20` tag names) and put first on `PATH`, so Lean's build finds it and downloads nothing prebuilt.

### Pins

`audits/tools.json` gains, for each of the three toolchains, a `source` object: `url` (`https://github.com/leanprover/lean4`), `commit` (the tag's commit), `targets` (the extra `make` targets beyond the default build), and `externals`, a map from each fetched project's name to its 40-hex commit. A top-level `builder` object pins `image` (`ubuntu:26.04@sha256:a8417def…10edd`), `dockerfile_sha256`, `leantar` (`https://github.com/digama0/leangz` at `46485d0eca748ed2d2678e70d59949bbc602f32c`) and `con-leche` (`https://github.com/leanprover/con-leche` at `b46cb0e6138d975e657857526839a3c7d8a1df20`, built with the v4.33.0 tree). All are reviewed inputs.

### Build: `make audit-toolchain TOOLCHAIN=<toolchain>`

1. The tool clones `source.url` at `source.commit`, and `leangz` at its pin, on the host with the existing clone helper into a fresh directory under `~/.cache/math-proofs/audit-tools/lean-src/`.
2. It builds the image from `audits/toolchain/Dockerfile` (hash checked against `dockerfile_sha256` first), `FROM` the pinned digest, installing CMake, a C and C++ compiler, GMP, git, `cargo` and `rustc`, and Python from Ubuntu's archive; the installed package list (`dpkg-query -W`) is saved with the build.
3. It runs one `docker run --rm --user <uid>:<gid>` with `HOME` set inside the one writable mount; the clones are mounted read-only and copied into the writable mount first, since Lean's build writes into its source tree (`lakefile.toml` at stage 1). Network is allowed for the git fetches and cargo's crates; `--locked` checks crates against each `Cargo.lock`. Inside: `leantar` is built and put first on `PATH`; then `cmake --preset release`, the default build, the `source.targets` (`leanchecker-paranoid nanoda con-ron` for v4.36.0, none for the others), and `cmake --install` into a prefix; for v4.34.1, `lake build` of `lean4export` at its existing pin against the new prefix; for v4.36.0, `con-leche` at its pin is built by `lake build con-leche` with the attested v4.33.0 prefix first on `PATH` and no `elan` present, and its binary is placed in the v4.36.0 prefix's `bin/`, where comparator resolves it.
4. After the run the tool reads each fetched project's checked-out commit from the build tree and requires it to equal `externals[<name>]` (and `con-leche`'s and `leangz`'s to equal their `builder` pins); a moved tag therefore fails the build. It records each `Cargo.lock`'s SHA-256.
5. On success it writes the install prefix to `~/.cache/math-proofs/audit-tools/lean-src/<toolchain>/` with a `MANIFEST.json`: every file's relative path and SHA-256, the image digest, the Dockerfile hash, the package list's SHA-256, every pinned commit and the `Cargo.lock` hashes. The tree is written to a temporary sibling and renamed into place, so a failed build never leaves a half tree under the final name. A build failure exits non-zero and names the failing step. Building v4.36.0 refuses to start unless the v4.33.0 tree is present and matches its manifest, naming `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0`.

Docker is used only by this target, never by `make audit`.

### Attestation in an audit

Before the first of C15 to C17, the audit re-hashes every file of the v4.34.1 and v4.36.0 trees against their `MANIFEST.json` and checks the manifests' commits against `audits/tools.json`. A missing tree, a file whose hash differs, an extra file, or a commit that differs makes C15, C16 and C17 `error` with reason `source toolchain <toolchain>: <what differs>; run make audit-toolchain TOOLCHAIN=<toolchain>`. The SHA-256 of each `MANIFEST.json` is recorded in `results.json` as `source_toolchains`; a run whose C15 to C17 are `error` is not `pass` (the parent spec's verdict rule).

### The checks

All three run in the existing audit sandbox. For them, the source tree is bound read-only at the path where the sandbox binds the elan toolchain of the same version (`/home/audit/.elan/toolchains/<toolchain dir>`), and the release toolchain of that version is not bound at all, so every call site that names a binary by that absolute path, and comparator's sysroot resolution, reaches the source build. Nothing else changes.

- **C15** (counterpart of C9, prerequisite C5): the source-built v4.34.1 `leanchecker -v --fresh` on each comparator's `solution_module`, with C9's pass rule (exit 0 and `replaying <solution_module> with --fresh`).
- **C16** (counterpart of the C3 and C11 exports, prerequisites C3 and C11): for each export name C3 and C11 wrote, the source-built `lean4export` writes the same export (challenge in `pristine/`, solution in `sol/`) into `exports/source/`; each named file must exist and equal the release export byte for byte, else `fail` with reason `<name>: source-built export missing` or `<name>: source-built export differs from release export (<sha256> vs <sha256>)`.
- **C17** (counterpart of C12, prerequisites C3, C11 and C16): the source-built v4.36.0 `lake comparator`, with C12's generated config, on the C3 and C11 exports; C12's pass rule (all five kernels accept), timeout rule and log vocabulary filter.

C15 to C17 run after C12 and before C13, so C13's end-of-run integrity check still comes last. Their timeouts follow the parent spec's rule (no recorded pass, so 6 h).

### Publication

C15 and C16 publish like C9 to C11 (coded `<id>: <status>`), and C17's log is filtered like C12's. `source_toolchains` and the manifests are copied into the record. The family page lists the kernels that ran from source with their commits, and states what stays trusted: Lean's `stage0/` (compiler output committed in Lean's own repository), the base image and Ubuntu's packages (compilers, `cargo`, `rustc`), and the crates `cargo` fetched under each `Cargo.lock`'s checksums.

## Testing

Unit tests with fake tools: the attestation passes on a matching tree and errors on a missing tree, a changed byte, an extra file and a manifest commit that differs from `tools.json`, each with its reason; C15, C16 and C17 pass and fail on their rules with fake binaries; C16 fails when the source `lean4export` writes nothing (`missing`) and on one differing byte (both digests); the C15 to C17 bwrap arguments bind the source tree at the toolchain path and contain no bind of the release toolchain directory; the build step refuses a Dockerfile whose hash differs, a fetched project or `con-leche` or `leangz` checkout whose commit differs from its pin, and a v4.36.0 build without an attested v4.33.0 tree, and leaves no tree under the final name on failure; `make audit` never calls `docker` (a test runs its paths with a `docker` that fails if called). The real builds and runs are V1 to V3.

## Requirements

- **R1.** `audits/tools.json` gives each built toolchain a `source` object with `url`, a 40-hex `commit`, a `targets` list and an `externals` map of fetched-project names to 40-hex commits, and a top-level `builder` with `image` (a reference with an `@sha256:` digest), `dockerfile_sha256`, and `leantar` and `con-leche` objects each with `url` and a 40-hex `commit`; a missing or malformed field is a setup error (exit 3).
- **R2.** `audits/tools.json` pins v4.33.0 to `d8b18978322de05a8f3dba51ef03cf5461676c17` with `externals` `cadical` `3ff42f04384489916f017acd6d5e7cbfa7257be7`, `mimalloc` `94036de6fe20bfd8a73d4a6d142fcf532ea604d9`, `libuv` `e9f29cb984231524e3931aa0ae2c5dae1a32884e`; v4.34.1 to `5045d0056413266e57c625dcd7c365b10e377c52` with `cadical` `3ff42f04384489916f017acd6d5e7cbfa7257be7`, `mimalloc` `1f06f694972279bbc7ec72902e8570f5784d0fc9`, `libuv` `e9f29cb984231524e3931aa0ae2c5dae1a32884e`; v4.36.0 to `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` with `targets` `["leanchecker-paranoid", "nanoda", "con-ron"]` and `cadical` `3ff42f04384489916f017acd6d5e7cbfa7257be7`, `mimalloc` `acf2fdd329f9dc2a7ffe3f12a133fe7175e39378`, `libuv` `e9f29cb984231524e3931aa0ae2c5dae1a32884e`, `nanoda` `4c544ed4099c8227f07d5de77ad1e69fb0740a27`, `con-ron` `cb54c9a4e5f604a678b0230f96b8358b9fd73c82`; `builder.image` `ubuntu:26.04@sha256:a8417def3fc37c2d8cf513fe69ef871d415a45a27847779fae461c5047710edd`, `builder.leantar` `https://github.com/digama0/leangz` at `46485d0eca748ed2d2678e70d59949bbc602f32c`, `builder.con-leche` `https://github.com/leanprover/con-leche` at `b46cb0e6138d975e657857526839a3c7d8a1df20`.
- **R3.** `make audit-toolchain TOOLCHAIN=<toolchain>` refuses a `TOOLCHAIN` without a `source` pin, checks `audits/toolchain/Dockerfile` against `dockerfile_sha256` before building the image, builds the image `FROM` the pinned digest, and for v4.36.0 refuses to start unless the v4.33.0 tree is present and matches its manifest, naming `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0`.
- **R4.** The build runs in one `docker run --rm --user <uid>:<gid>` with the clones mounted read-only and copied into one writable mount, the only writable mount, with `HOME` inside it; `leantar` is built from its pin and is first on `PATH` before Lean's CMake configure, so no prebuilt `leantar` is downloaded.
- **R5.** The build runs `cmake --preset release`, the default build, each `targets` entry and `cmake --install` into a prefix; for v4.34.1 it builds `lean4export` at its existing pin against that prefix; for v4.36.0 it builds `con-leche` at its pin with `lake build con-leche`, the v4.33.0 prefix first on `PATH` and no `elan` on `PATH`, and places the binary in the v4.36.0 prefix's `bin/`.
- **R6.** After the build, every fetched project's checked-out commit must equal its `externals` entry, and `con-leche`'s and `leangz`'s their `builder` pins, else the build fails naming the project and both commits and writes no tree under the final name.
- **R7.** A successful build writes `~/.cache/math-proofs/audit-tools/lean-src/<toolchain>/` by renaming a temporary sibling into place, holding the install prefix and `MANIFEST.json` with every file's relative path and SHA-256, the image digest, `dockerfile_sha256`, the SHA-256 of the installed package list, every pinned commit and each `Cargo.lock`'s SHA-256.
- **R8.** `make audit` never invokes `docker`.
- **R9.** Before the first of C15, C16 and C17, the audit re-hashes the v4.34.1 and v4.36.0 trees against their `MANIFEST.json` and compares the manifests' commits with `audits/tools.json`; a missing tree, a differing or extra file, or a differing commit makes C15, C16 and C17 `error` with reason `source toolchain <toolchain>: <what differs>; run make audit-toolchain TOOLCHAIN=<toolchain>`, and `results.json` records each manifest's SHA-256 under `source_toolchains`.
- **R10.** For C15 to C17 the sandbox binds the source tree read-only at the path where it binds the elan toolchain of the same version and binds no directory of that release toolchain.
- **R11.** C15 runs the source-built v4.34.1 `leanchecker -v --fresh` on each comparator's `solution_module` and passes only on exit 0 and the line `replaying <solution_module> with --fresh` for each.
- **R12.** C16 writes, for every export name C3 and C11 wrote, the same export with the source-built `lean4export` into `exports/source/`, and fails with reason `<name>: source-built export missing` when a named file is absent and `<name>: source-built export differs from release export (<sha256> vs <sha256>)` when it differs from the release export byte for byte.
- **R13.** C17 runs the source-built v4.36.0 `lake comparator` with C12's generated config on the C3 and C11 exports, with C12's pass rule, timeout rule and log vocabulary filter; its prerequisites are C3, C11 and C16.
- **R14.** C15 to C17 run after C12 and before C13; C15 and C16 publish as `<id>: <status>` and C17's log is published filtered like C12's; each `MANIFEST.json` is copied into the record.
- **R15.** The family page lists the kernels that ran from source with their commits, and states that Lean's `stage0/`, the base image and Ubuntu's packages, and the crates under each `Cargo.lock`'s checksums are trusted.
- **V1.** `make audit-toolchain` succeeds for `leanprover/lean4:v4.33.0`, `leanprover/lean4:v4.34.1` and `leanprover/lean4:v4.36.0` on `claude`, in that order; the build times and the compiler used are recorded in the PR body.
- **V2.** A full beal-385 run from master has C15, C16 and C17 `pass`, with C16 reporting every challenge and solution export byte-identical to the release exports, and C17's log showing all five kernels accepting.
- **V3.** With one byte of one file in a source tree changed, a run's C15 to C17 are `error` with the R9 reason; restored, they pass.
- **N1.** No change to C9, C11, C12 or their inputs: the release-binary checks run as before.
- **N2.** No host package installation: every build dependency comes from the Docker image.
- **N3.** No source build during `make audit`.
- **N4.** `stage0/` is not rebuilt from an older compiler; it stays trusted.
- **N5.** No `elan` in the build image, and no prebuilt binary downloaded by the build.

## Multi-Lens Review

Reviewed at commit: `df8f96d` (round 1, before the revision above)

### Goal-Fit

Finding: the build as written builds none of C12's external kernels (all `EXCLUDE_FROM_ALL`, `leanchecker-paranoid` a non-`ALL` target), and release CI compiles `lean4lean` and `con-leche` with elan-fetched toolchains pinned in their own repos (`nightly-2026-09-06`, `v4.33.0`), so "every kernel from source" was false for those two; nanoda and con-ron are pure Rust and need no Lean.
Assumption: `lean4lean` and `con-leche` build with the source-built v4.36.0 and no elan; measured for con-leche: they do not (Measurements).
Disposition: Addressed (operator, 2026-12-17: "1 a"): v4.33.0 is built from source to compile con-leche; explicit `targets`; `lean4lean` dropped (C12 does not use it); N5 forbids elan in the image.

### Ergonomics

Finding: the same missing targets and elan dependency; the read-only source mount contradicts Lean's in-tree writes (`binaryDir`, `lakefile.toml` at stage 1); C16 could pass on no output; "the stage 1 tree" undefined (hash the install prefix instead); a moved tag caught only after hours of build.
Assumption: con-leche builds with v4.36.0; refuted by the probe.
Disposition: Addressed (operator, 2026-12-17: "1 a"): clones copied into the writable mount, `HOME` set; C16 iterates over C3's and C11's export names and fails on a missing file; the install prefix is the hashed tree; tag movement still checked after the build (R6), accepted as rare.

### Risk

Finding: the same two-toolchain gap, plus fetches the spec did not count (`cadical` and `mimalloc` by movable tag, a prebuilt `leantar` downloaded with no checksum and run during the build), and nothing proved C15 to C17 actually ran source binaries: call sites name the elan toolchain by absolute path.
Assumption: lean4lean and con-leche compile with the source v4.36.0 stage 1; refuted for con-leche.
Disposition: Addressed (operator, 2026-12-17: "1 a"): every git fetch pinned to a commit and checked (R2, R6); `leantar` built from `leangz` at its pin and first on `PATH` (R4, N5); the source tree is bound at the elan toolchain's path with the release tree unbound, and a test asserts it (R10).

### Adversarial Spec Review (comparison/judge designs only)

N/A — C15 to C17 are pass/fail checks with fixed rules and one byte comparison (C16); no judge model and no arms to compare.

