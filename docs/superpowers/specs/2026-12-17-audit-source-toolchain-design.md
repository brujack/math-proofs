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

Populations: the two toolchains the beal-385 family uses, on this machine. Build times are not measured yet (V1).

## Design

### Pins

`audits/tools.json` gains, for each audited toolchain, a `source` object: `url` (`https://github.com/leanprover/lean4`), `commit` (the tag's 40-hex commit above), and `externals`, a map from each external project's `ExternalProject_Add` name to its 40-hex commit (for v4.36.0: `libuv`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `lean-beam`; for v4.34.1: `libuv`). A top-level `builder` object pins `image` (`ubuntu:26.04@sha256:a8417def…10edd`) and `dockerfile_sha256`, the SHA-256 of `audits/toolchain/Dockerfile`. All are reviewed inputs.

### Build: `make audit-toolchain TOOLCHAIN=<toolchain>`

1. The tool clones `source.url` at `source.commit` on the host with the existing clone helper into a fresh directory under `~/.cache/math-proofs/audit-tools/lean-src/`.
2. It builds the image from `audits/toolchain/Dockerfile` (its hash checked against `dockerfile_sha256` first), `FROM` the pinned digest, which installs CMake, a C and C++ compiler, GMP, git, Rust's `cargo` and Python from Ubuntu's archive; the installed package list (`dpkg-query -W`) is saved with the build.
3. It runs the build with `docker run --rm --user <uid>:<gid>`, the source mounted read-only and an empty output directory as the only writable mount, network allowed: Lean's build fetches its external projects and cargo fetches crates, and `--locked` checks crates against each `Cargo.lock`. The build is `cmake --preset release` and the release build of stage 1, then, for a toolchain with a `lean4export` pin, `lake build` of `lean4export` at that pin against the new stage 1.
4. After the run the tool reads each external project's checked-out commit from the build tree and requires it to equal `externals[<name>]`; a moved tag therefore fails the build. It also records the SHA-256 of each `Cargo.lock`.
5. On success it writes the stage 1 tree (and `lean4export`) to `~/.cache/math-proofs/audit-tools/lean-src/<toolchain>/` with a `MANIFEST.json`: every file's relative path and SHA-256, the image digest, the Dockerfile hash, the package list's SHA-256, the source and external commits and the `Cargo.lock` hashes. The tree is written to a temporary sibling and renamed into place, so a failed build never leaves a half tree under the final name. A build failure exits non-zero and names the failing step.

Docker is used only by this target, never by `make audit`.

### Attestation in an audit

Before the first of C15 to C17, the audit re-hashes every file of each needed source tree against its `MANIFEST.json`, and checks the manifest's commits against `audits/tools.json`. A missing tree, a file whose hash differs, an extra file, or a commit that differs makes C15, C16 and C17 `error` with reason `source toolchain <toolchain>: <what differs>; run make audit-toolchain TOOLCHAIN=<toolchain>`. The SHA-256 of each `MANIFEST.json` is recorded in `results.json` as `source_toolchains`. Because the checks are `error`, a run that cannot attest them is not `pass` (the parent spec's verdict rule).

### The checks

All three run in the existing audit sandbox, with the source tree bound read-only in place of the elan toolchain for the binaries they run, and nothing else changed:

- **C15** (counterpart of C9, prerequisite C5): the source-built v4.34.1 `leanchecker -v --fresh` on each comparator's `solution_module`, with C9's pass rule (exit 0 and `replaying <solution_module> with --fresh`).
- **C16** (counterpart of the C3 and C11 exports, prerequisites C3 and C11): the source-built `lean4export` writes each comparator's challenge export (in `pristine/`, as C3) and solution export (in `sol/`, as C11) into `exports/source/`; each file must equal, byte for byte, the C3 or C11 export of the same name, else `fail` with reason `<name>: source-built export differs from release export (<sha256> vs <sha256>)`.
- **C17** (counterpart of C12, prerequisites C3, C11 and C16): the source-built v4.36.0 `lake comparator`, with the same generated config as C12 and every kernel taken from the source tree's sysroot, on the C3 and C11 exports; C12's pass rule, timeout rule and log vocabulary filter.

C15 to C17 run after C12 and before C13, so C13's end-of-run integrity check still comes last. Their timeouts follow the parent spec's rule (no recorded pass, so 6 h).

### Publication

C15 and C16 publish like C9 to C11 (coded `<id>: <status>`), and C17's log is filtered like C12's. `source_toolchains` (each `MANIFEST.json`'s SHA-256) and the manifests themselves are copied into the record. The family page lists, under the verification, which kernels ran from source and at which commits, and states the limits: Lean's `stage0/` (compiler output committed in Lean's own repository), the base image, Ubuntu's compilers and cargo's crates are trusted.

## Testing

Unit tests with fake tools: the attestation passes on a matching tree and errors on a missing tree, a changed byte, an extra file and a manifest commit that differs from `tools.json`, each with its reason; C15, C16 and C17 pass and fail on their rules with fake binaries; C16's byte comparison fails on one differing byte with both digests in the reason; the build step refuses a Dockerfile whose hash differs and an external checkout whose commit differs from `externals`, and leaves no tree under the final name on failure; `docker` is invoked only by `audit-toolchain` (a test runs `make audit` paths with a `docker` that fails if called). The real builds and runs are V1 to V3.

## Requirements

- **R1.** `audits/tools.json` gives each audited toolchain a `source` object with `url`, a 40-hex `commit` and an `externals` map of `ExternalProject_Add` names to 40-hex commits, and a top-level `builder` with `image` (a reference with an `@sha256:` digest) and `dockerfile_sha256`; a missing or malformed field is a setup error (exit 3).
- **R2.** `audits/tools.json` pins v4.34.1 to `5045d0056413266e57c625dcd7c365b10e377c52` with `externals` `{"libuv": "e9f29cb984231524e3931aa0ae2c5dae1a32884e"}`, v4.36.0 to `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` with `externals` `libuv` `e9f29cb984231524e3931aa0ae2c5dae1a32884e`, `lean4lean` `456abe5015fc8f54ea595561fc39523d7733c93f`, `nanoda` `4c544ed4099c8227f07d5de77ad1e69fb0740a27`, `con-leche` `b46cb0e6138d975e657857526839a3c7d8a1df20`, `con-ron` `cb54c9a4e5f604a678b0230f96b8358b9fd73c82` and `lean-beam` `10c7238efd7915bba2a7cca951c32b8485b8fa2e`, and `builder.image` to `ubuntu:26.04@sha256:a8417def3fc37c2d8cf513fe69ef871d415a45a27847779fae461c5047710edd`.
- **R3.** `make audit-toolchain TOOLCHAIN=<toolchain>` refuses a `TOOLCHAIN` not in `audits/tools.json`, checks `audits/toolchain/Dockerfile` against `dockerfile_sha256` before building the image, and builds the image `FROM` the pinned digest.
- **R4.** The build runs in `docker run --rm --user <uid>:<gid>` with the source clone mounted read-only and one empty output directory as the only writable mount.
- **R5.** After the build, each external project's checked-out commit must equal its `externals` entry, else the build fails naming the project, both commits, and writes no tree under the final name.
- **R6.** A successful build writes `~/.cache/math-proofs/audit-tools/lean-src/<toolchain>/` by renaming a temporary sibling into place, with `MANIFEST.json` holding every file's relative path and SHA-256, the image digest, `dockerfile_sha256`, the SHA-256 of the installed package list, the source and external commits and each `Cargo.lock`'s SHA-256.
- **R7.** `make audit` never invokes `docker`.
- **R8.** Before the first of C15, C16 and C17, the audit re-hashes each needed source tree against its `MANIFEST.json` and compares the manifest's commits with `audits/tools.json`; a missing tree, a differing or extra file, or a differing commit makes C15, C16 and C17 `error` with reason `source toolchain <toolchain>: <what differs>; run make audit-toolchain TOOLCHAIN=<toolchain>`, and `results.json` records each manifest's SHA-256 under `source_toolchains`.
- **R9.** C15 runs the source-built v4.34.1 `leanchecker -v --fresh` on each comparator's `solution_module` in the audit sandbox and passes only on exit 0 and the line `replaying <solution_module> with --fresh` for each.
- **R10.** C16 writes each comparator's challenge and solution export with the source-built `lean4export` into `exports/source/` and fails with reason `<name>: source-built export differs from release export (<sha256> vs <sha256>)` unless each equals, byte for byte, the C3 or C11 export of the same name.
- **R11.** C17 runs the source-built v4.36.0 `lake comparator` with C12's generated config, every kernel resolved from the source tree's sysroot, on the C3 and C11 exports, with C12's pass rule, timeout rule and log vocabulary filter; its prerequisites are C3, C11 and C16.
- **R12.** C15 to C17 run after C12 and before C13; C15 and C16 publish as `<id>: <status>` and C17's log is published filtered like C12's; each `MANIFEST.json` is copied into the record.
- **R13.** The family page lists which kernels ran from source with their commits, and states that Lean's `stage0/`, the base image, Ubuntu's compilers and cargo's crates are trusted.
- **V1.** `make audit-toolchain` succeeds for `leanprover/lean4:v4.34.1` and `leanprover/lean4:v4.36.0` on `claude`; the build times and the compiler used are recorded in the PR body.
- **V2.** A full beal-385 run from master has C15, C16 and C17 `pass`, with C16 reporting every challenge and solution export byte-identical to the release exports.
- **V3.** With one byte of one file in a source tree changed, a run's C15 to C17 are `error` with the R8 reason; restored, they pass.
- **N1.** No change to C9, C11, C12 or their inputs: the release-binary checks run as before.
- **N2.** No host package installation: every build dependency comes from the Docker image.
- **N3.** No source build during `make audit`.
- **N4.** `stage0/` is not rebuilt from an older compiler; it stays trusted.
