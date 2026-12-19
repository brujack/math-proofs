# External proof audit: kernels built from source

- **Date:** 2026-12-17
- **Status:** Approved
- **Approved:** 2026-12-18, operator: "yes"
- **Related:** `docs/superpowers/specs/2026-12-16-external-proof-audit-design.md` (the audit tool; C9, C11 and C12), `docs/superpowers/specs/2026-12-17-audit-statement-source-design.md` (C14), ADR-0007 (the audit sandbox and publication policy)

## Problem

Every kernel in the audit runs from a binary elan downloaded: Lean v4.34.1's `leanchecker` in C9, its `lean4export` build in C3 and C11, and v4.36.0's `lake comparator` with its five kernels (Lean paranoid, Lean default, nanoda, con-leche, con-ron) in C12. A pass therefore trusts that those release binaries were built from the source they claim. The audit already builds `lean4export` and `lean4lean` from pinned source; the kernels themselves it takes on trust.

This spec builds both toolchains, and every kernel C12 uses, from pinned source in a Docker image, and adds three checks that repeat C9, the C3 and C11 exports, and C12 with the source-built binaries, alongside the release-binary checks (operator, 2026-12-17: scope C, Docker, alongside, a separate build target).

## Measurements (2026-12-17, on `claude`)

| What                           | Command                                                             | Result                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
| ------------------------------ | ------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Lean tags                      | `gh api repos/leanprover/lean4/git/ref/tags/<tag>`                  | `v4.34.1` → commit `5045d0056413266e57c625dcd7c365b10e377c52`; `v4.36.0` → commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`                                                                                                                                                                                                                                                                                                                                                |
| Kernels in v4.36.0's own build | `src/CMakeLists.txt` at `611c117b` (lines 1045–1135) | `ExternalProject_Add` builds `lean4lean` (`https://github.com/Kha/lean4lean`, tag `lean4-bundle-4.35`), `nanoda_lib` (`4c544ed4099c8227f07d5de77ad1e69fb0740a27`, `cargo build --release --locked`), `con-leche` (`b46cb0e6138d975e657857526839a3c7d8a1df20`, `lake build`), `con-ron` (`cb54c9a4e5f604a678b0230f96b8358b9fd73c82`, `cargo build --release --locked`) and `lean-beam` (`10c7238efd7915bba2a7cca951c32b8485b8fa2e`) |
| Tags those pins name | `gh api .../git/ref/tags/...` | `lean4-bundle-4.35` → commit `456abe5015fc8f54ea595561fc39523d7733c93f` (a movable ref; lean4lean is not built) |
| How comparator finds kernels   | `src/lake/Lake/CLI/Check.lean` at `611c117b`, lines 575–579 and 632 | each kernel is an executable named relative to the toolchain's sysroot: `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`; a source-built sysroot therefore supplies all five                                                                                                                                                                                                                                                                       |
| Build instructions             | `doc/make/index.md` at `611c117b`                                   | needs CMake, GMP and libuv; `cmake --preset release`; official releases use Clang                                                                                                                                                                                                                                                                                                                                                                                           |
| Host build tools               | `which cmake`; `dpkg -l libgmp-dev libuv1-dev`                      | none installed; Docker 29.10.2, native amd64                                                                                                                                                                                                                                                                                                                                                                                                                                |
| Base image                     | `docker buildx imagetools inspect ubuntu:26.04`                     | `sha256:a8417def3fc37c2d8cf513fe69ef871d415a45a27847779fae461c5047710edd`                                                                                                                                                                                                                                                                                                                                                                                                   |
| Times of the counterparts      | V1 run from `9d48b8b` and the C12 probe                             | C9 2,694 s; C12 1 h 26 min                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
| Kernels are not in the default build | `src/CMakeLists.txt` at `611c117b`; `.github/workflows/build-template.yml` lines 235–271 | `lean4lean`, `nanoda`, `con-leche`, `con-ron` and `lean-beam` are `EXCLUDE_FROM_ALL ON`; `leanchecker-paranoid` is a non-`ALL` target; release CI runs `make leanchecker-paranoid`, then installs elan and runs `make lean4lean con-leche`, then `make nanoda con-ron` |
| Toolchains the Lean-written kernels pin | `lean-toolchain` at each pin | `con-leche@b46cb0e6`: `leanprover/lean4:v4.33.0`; `lean4lean@456abe50`: `leanprover/lean4-nightly:nightly-2026-09-06` |
| con-leche under v4.36.0 | `lake build con-leche` at `b46cb0e6` with the release v4.36.0 `lake`, in bwrap, offline (con-leche has no Lake dependencies) | exit 1: `ConLeche/Kernel/Expr.lean:802:17: Application type mismatch`, `stuck at solving universe constraint` |
| Other fetches of Lean's build | root `CMakeLists.txt` at each tag | `cadical` tag `rel-2.1.2` → `3ff42f04384489916f017acd6d5e7cbfa7257be7` (all three); `mimalloc` tags `v3.4.5` → `acf2fdd329f9dc2a7ffe3f12a133fe7175e39378` (v4.36.0), `v3.4.4` → `1f06f694972279bbc7ec72902e8570f5784d0fc9` (v4.34.1), `v2.2.3` → `94036de6fe20bfd8a73d4a6d142fcf532ea604d9` (v4.33.0); `leantar` `v0.1.20` downloaded prebuilt from GitHub releases with no checksum unless `find_program(LEANTAR leantar)` finds one; `leangz` tag `v0.1.20` → `46485d0eca748ed2d2678e70d59949bbc602f32c` |
| v4.33.0 tag | `gh api repos/leanprover/lean4/git/ref/tags/v4.33.0` | commit `d8b18978322de05a8f3dba51ef03cf5461676c17` |
| Source write at stage 1 | `src/CMakeLists.txt:1334` at `611c117b`; `CMakePresets.json` | `configure_file(... ${LEAN_SOURCE_DIR}/lakefile.toml)`; the `release` preset's `binaryDir` is `${sourceDir}/build/release`: the build writes into the source tree |
| libuv, GMP and OpenSSL on Linux | `src/CMakeLists.txt` at `611c117b` lines 342–418 (and the same branches at `5045d005` lines 353–417 and `d8b18978` 311–375, read by the round-2 risk lens) | `ExternalProject_Add(libuv)` sits under `if(CMAKE_SYSTEM_NAME MATCHES "Emscripten")` ("Only on WebAssembly we compile LibUV ourselves"); otherwise `find_package(LibUV 1.0.0 REQUIRED)` and `find_package(OpenSSL 3 REQUIRED ...)`; without `LEAN_STANDALONE` GMP, libuv and OpenSSL are linked dynamically; `doc/make/ubuntu.md` lists `libgmp-dev libuv1-dev libssl-dev ... pkgconf` |
| What the release kernels load | `ldd` and `readelf -d` on the release v4.36.0 `lean`, `con-leche`, `leanchecker-paranoid`, `con-ron`, `nanoda_bin` (round-2 lenses) | only `libleanshared`/`libInit_shared` (for `lean`) and libc, libm, libdl, librt, libpthread, libgcc_s: no GMP, libuv or OpenSSL |
| Install and stage 1 targets | root `CMakeLists.txt` at `611c117b`; `build-template.yml` lines 151, 235–271 | the root install runs `make -C stage1 install` with stage 1's configure-time prefix (release CI passes `-DLEAN_INSTALL_PREFIX`); the kernel targets exist only in `build/release/stage1` (`make -C build/$TARGET_STAGE ...`); `src/CMakeLists.txt:1192` installs all of `stage1/bin` |

Populations: the toolchains the beal-385 family uses, and v4.33.0 for con-leche, on this machine. Build times are not measured yet (V1).

## Design

### What is built, and with what

Three Lean toolchains are built from tagged source: v4.34.1 (the audited toolchain: `leanchecker` for C15 and `lean4export` for C16), v4.36.0 (`lake comparator` and the kernels C12 uses: Lean default, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`) and v4.33.0, built only because `con-leche` at its pin declares `leanprover/lean4:v4.33.0` and does not compile with v4.36.0 (measured). `lean4lean` and `lean-beam` are not built: C12 uses neither.

On Linux, Lean's build links Ubuntu's GMP, libuv and OpenSSL 3 (`find_package`; it compiles libuv itself only for WebAssembly) and fetches `cadical` and `mimalloc` by git tag; v4.36.0's kernel targets fetch `nanoda` and `con-ron` by commit; and Lean's build downloads a prebuilt `leantar` unless one is on `PATH`. The design pins every one of these and removes every download of a prebuilt binary:

- `cadical`, `mimalloc`, `nanoda`, `con-ron`, `leangz` (the `leantar` source) and `con-leche` are cloned on the host, at their pinned commits, with the existing clone helper, before the container starts; inside the container, git's `url.<local clone>.insteadOf <upstream URL>` makes Lean's `ExternalProject` and `FetchContent` steps check out those local clones, so the commit check happens before any fetched code runs. Network inside the container serves only `apt` (image build) and cargo's crates, which `--locked` checks against each `Cargo.lock`.
- Before cloning, `git ls-remote <url> refs/tags/<tag>^{}` for each tag Lean's CMake names (`rel-2.1.2`, the `mimalloc` tag) is compared with its pin; a moved tag stops the build in seconds with `<project>: tag <tag> now names <commit>, pinned <commit>: update the reviewed pin`, since a rebuild cannot fix a moved tag.
- `leantar` is built from `leangz` and put first on `PATH`.
- The run is split in two. A first `docker run` with network runs `cargo fetch --locked` for each Cargo project (`nanoda`, `con-ron`, `leangz`) into the writable mount, and nothing else. The build itself is a second `docker run --network none` with `CARGO_NET_OFFLINE=true`, so any fetch or download this design missed fails loudly instead of succeeding quietly; the `insteadOf` redirections serve the git fetches from the local clones.
- What is built is an independent, unstamped stage-1 build of each pinned commit, not a reproduction of the shipped binaries: Lean's releases are packed from stage 2 with `-DCHECK_OLEAN_VERSION=ON`. Staying unstamped is what lets the source `leanchecker` load the release-built `.olean` files the audit already produced; C15 to C17 therefore show that a second, separately compiled toolchain from the same source reaches the same verdicts.

### Libraries the kernels load

The release toolchains link GMP, libuv and OpenSSL statically; a source build without `LEAN_STANDALONE` links them dynamically, and inside the audit sandbox `/usr` is the host's, so the kernels' arithmetic would run on whatever `libgmp` the host last upgraded to. The build therefore bundles them and binds them into the files: after install, every library in a binary's `ldd` closure inside the container that resolves outside the tree root, except the glibc set (`linux-vdso.so.1`, `libc.so.6`, `libm.so.6`, `libdl.so.2`, `libpthread.so.0`, `librt.so.1` and `ld-linux-x86-64.so.2`), is copied from the pinned image into `<root>/lib/bundled/`; then every ELF file under the root gets a `DT_RPATH` naming that directory relative to itself (`$ORIGIN`-based, set with the image's `patchelf --force-rpath`, its existing `RUNPATH` entries kept after it). `DT_RPATH` applies to transitive loads and comes before `LD_LIBRARY_PATH`, so the binding is a hashed property of the files and holds for every process comparator spawns, whatever environment it passes; no `LD_LIBRARY_PATH` is set anywhere. The tree's own Lean libraries (`lib/lean/libleanshared*.so`, `libInit_shared.so`, `libLake_shared.so`) resolve inside the root and are not copied. glibc stays the host's (Ubuntu 26.04, the image's release).

### Pins

`audits/tools.json` gains, for each of the three toolchains, a `source` object: `url` (`https://github.com/leanprover/lean4`), `commit`, `targets` (the stage 1 `make` targets beyond the default build), and `externals`, a map from each fetched project's name to an object with `url`, the 40-hex `commit`, and `tag` when Lean's CMake names it by tag. A top-level `builder` object pins `image` (`ubuntu:26.04@sha256:a8417def…10edd`), `dockerfile_sha256`, `leantar` (`https://github.com/digama0/leangz` at `46485d0eca748ed2d2678e70d59949bbc602f32c`) and `con-leche` (`https://github.com/leanprover/con-leche` at `b46cb0e6138d975e657857526839a3c7d8a1df20`, built with the v4.33.0 tree). All are reviewed inputs.

### Build: `make audit-toolchain TOOLCHAIN=<toolchain>`

1. Check each tag against its pin (`git ls-remote`), then clone Lean at `source.commit` and every external, `leangz` and (for v4.36.0) `con-leche` at their pins on the host into a fresh directory under `~/.cache/math-proofs/audit-tools/lean-src/work/`. For v4.36.0, refuse unless the v4.33.0 tree is present and matches its manifest, naming `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0`.
2. Build the image from `audits/toolchain/Dockerfile` (hash checked against `dockerfile_sha256` first), `FROM` the pinned digest, installing CMake, a C and C++ compiler, GMP, `libuv1-dev`, `libssl-dev`, `pkgconf`, git, `cargo`, `rustc` and Python from Ubuntu's archive; save `dpkg-query -W`'s output.
3. Run one `docker run --rm --user <uid>:<gid>`: the clones mounted read-only and copied into the one writable mount, `HOME` inside it, for v4.36.0 the attested v4.33.0 tree bound read-only, the `insteadOf` redirections in a git config file named by `GIT_CONFIG_GLOBAL`, the compiler `gcc`/`g++` as named in the Dockerfile, and the whole output kept as `~/.cache/math-proofs/audit-tools/lean-src/<toolchain>.build.log` outside `work/`. Inside: build `leantar` and put it first on `PATH`; `cmake --preset release -B build/release -DCMAKE_INSTALL_PREFIX=<prefix>`; `make -C build/release`; `make -C build/release/stage1 <targets>` (`leanchecker-paranoid nanoda con-ron` for v4.36.0, none for the others); `make -C build/release install`. The tree root is the directory that contains the installed `bin/lean` (Lean's stage 1 may append `lean-<version>-linux` to the prefix; whichever it is, it is recorded in the manifest as `root`, and every later path is relative to it). Then, for v4.36.0, `lake build con-leche` in the `con-leche` copy with the v4.33.0 tree's `bin/` first on `PATH` and no `elan`, its binary copied into `<root>/bin/`; for v4.34.1, `lake build` of `lean4export` at its existing pin against the root, into `<root>/lean4export/`; then bundle the libraries and set `DT_RPATH` (above).
4. After the run, read each external's checked-out commit from the build tree and require it to equal its pin (a second check behind the redirection); record each `Cargo.lock`'s SHA-256.
5. On success, rename a temporary sibling into `~/.cache/math-proofs/audit-tools/lean-src/<toolchain>/` holding the prefix and `MANIFEST.json`: every file's relative path and SHA-256 (bundled libraries included), the image digest, the Dockerfile hash, the package list's SHA-256, every pinned commit and the `Cargo.lock` hashes. The `work/` directory is removed on exit, success or failure. A build failure exits non-zero and names the failing step.

Docker is used only by this target, never by `make audit`.

### Attestation in an audit

Before the first of C15 to C17, the audit re-hashes every file of the v4.34.1 and v4.36.0 trees against their `MANIFEST.json` and checks the manifests' commits against `audits/tools.json`. Then, inside the sandbox C15 to C17 use (same binds, no `LD_LIBRARY_PATH`), it runs `ldd` (the host's `/usr/bin/ldd`, which the sandbox already binds) on each binary C15 to C17 invoke: every resolved library must lie under `/src-tc/<toolchain>/` or be in the glibc set, and none may be `not found`. Any failure makes C15, C16 and C17 `error` with reason `source toolchain <toolchain>: <what differs>; run make audit-toolchain TOOLCHAIN=<toolchain>` (or, for a library, `<binary> loads <path> from outside the tree`). `results.json` records each manifest's SHA-256 under `source_toolchains`; a run whose C15 to C17 are `error` is not `pass`.

### The checks

The source trees are bound read-only at `/src-tc/<toolchain>` (the same name as the elan toolchain directory), and C15 to C17 start every process from the source tree: C15 and C16 through the source `lake env` (which sets `LEAN_SYSROOT`, `LEAN_PATH`, the front of `PATH` and, on Linux, an `LD_LIBRARY_PATH` that every file's `DT_RPATH` outranks), C17 through the source `lake comparator`; no release `lake` or `lean` is started by them, as C9 and C12 already pass explicit paths (`_leanchecker_path`, `comparator_config`'s `bin_dir`); comparator's default kernel and `leanexport` come from the sysroot of the `lake` binary invoked. The release toolchains stay bound for C9 and C12, and each check's command line shows which binary it ran.

- **C15** (counterpart of C9, prerequisite C5): `/src-tc/<v4.34.1>/bin/lake -f lakefile.toml env /src-tc/<v4.34.1>/bin/leanchecker -v --fresh` on each comparator's `solution_module`, with C9's pass rule (exit 0 and `replaying <solution_module> with --fresh`). The source `lake env` supplies `LEAN_PATH` and a `LEAN_SYSROOT` under `/src-tc/`, so `leanchecker`'s sysroot lookup never reaches the release `lean` through `PATH`.
- **C16** (counterpart of the C3 and C11 exports, prerequisites C3 and C11): for each export name C3 and C11 wrote, `/src-tc/<v4.34.1>/bin/lake -f lakefile.toml env <absolute path of the source-built lean4export>` writes the same export (challenge in `pristine/`, solution in `sol/`) into `exports/source/`; each named file must exist and equal the release export byte for byte, else `fail` with reason `<name>: source-built export missing` or `<name>: source-built export differs from release export (<sha256> vs <sha256>)`.
- **C17** (counterpart of C12, prerequisites C3, C11 and C16): `/src-tc/<v4.36.0>/bin/lake comparator`, with C12's generated config with `bin_dir` set to `/src-tc/<v4.36.0>/bin`, on the C3 and C11 exports; C12's pass rule (all five kernels accept), timeout rule and log vocabulary filter.

C15 to C17 run after C12 and before C13. `CHECKS=C17` also runs its prerequisites, so it re-runs C3, C5, C11 and C16, not C17 alone. Timeouts follow the parent spec's rule (no recorded pass, so 6 h).

C16's whole-file rule assumes the source-built v4.34.1 `lean4export` writes exports byte-identical to the release one's. V1 measures it directly: both `lean4export` builds export the same C3 and C11 inputs, compared with `cmp` (comparing library `.olean` hashes would not decide it: each header embeds a githash the copied clone may or may not reproduce). If they differ, C16's rule is amended to compare declarations before implementation goes on. C16 calls the source `lean4export` by absolute path, never through `lake env` or any `PATH` lookup, since the sandbox's `PATH` starts with the release toolchain.

### Publication

C15 and C16 publish like C9 to C11 (coded `<id>: <status>`), and C17's log is filtered like C12's. `source_toolchains` and the manifests are copied into the record. The family page lists the kernels that ran from source with their commits, and states what stays trusted: Lean's `stage0/`, the base image and Ubuntu's packages (compilers, `cargo`, `rustc`, and the GMP, libuv and OpenSSL bundled from it), the crates under each `Cargo.lock`'s checksums, and the host's glibc.

## Testing

Unit tests with fake tools: the attestation passes on a matching tree and errors on a missing tree, a changed byte, an extra file, a manifest commit differing from `tools.json`, and a binary resolving a non-glibc library outside the bundle, each with its reason; C15, C16 and C17 pass and fail on their rules with fake binaries; C16 fails when the source `lean4export` writes nothing (`missing`) and on one differing byte (both digests); a fake `lean` first on `PATH` that fails if called during C15 or C16, and an assertion that their `LEAN_SYSROOT` starts with `/src-tc/`; the build's second `docker run` argv contains `--network none`; a build whose `lean --githash` differs from the pin fails; an unpinned or mismatching `manifest_sha256` makes C15 to C17 `error`; the argv of C15 to C17 names only `/src-tc/` binaries and that of C9 and C12 only release ones, in the same run; the build step refuses a Dockerfile whose hash differs, a moved tag (before any clone), a checked-out commit differing from its pin, and a v4.36.0 build without an attested v4.33.0 tree, removes `work/` and leaves no tree under the final name on failure; `make audit` never calls `docker`. The real builds and runs are V1 to V3.

## Requirements

- **R1.** `audits/tools.json` gives each built toolchain a `source` object with `url`, a 40-hex `commit`, a `targets` list and an `externals` map of project names to objects with `url`, a 40-hex `commit` and an optional `tag`, and a top-level `builder` with `image` (a reference with an `@sha256:` digest), `dockerfile_sha256`, and `leantar` and `con-leche` objects each with `url` and a 40-hex `commit`; a missing or malformed field is a setup error (exit 3).
- **R2.** `audits/tools.json` pins v4.33.0 to `d8b18978322de05a8f3dba51ef03cf5461676c17` with `externals` `cadical` (`https://github.com/arminbiere/cadical`, `3ff42f04384489916f017acd6d5e7cbfa7257be7`, tag `rel-2.1.2`) and `mimalloc` (`https://github.com/microsoft/mimalloc`, `94036de6fe20bfd8a73d4a6d142fcf532ea604d9`, tag `v2.2.3`); v4.34.1 to `5045d0056413266e57c625dcd7c365b10e377c52` with `cadical` (same pin) and `mimalloc` (`1f06f694972279bbc7ec72902e8570f5784d0fc9`, tag `v3.4.4`); v4.36.0 to `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` with `targets` `["leanchecker-paranoid", "nanoda", "con-ron"]`, `cadical` (same pin), `mimalloc` (`acf2fdd329f9dc2a7ffe3f12a133fe7175e39378`, tag `v3.4.5`), `nanoda` (`https://github.com/ammkrn/nanoda_lib`, `4c544ed4099c8227f07d5de77ad1e69fb0740a27`) and `con-ron` (`https://github.com/leanprover/con-ron`, `cb54c9a4e5f604a678b0230f96b8358b9fd73c82`); `builder.image` `ubuntu:26.04@sha256:a8417def3fc37c2d8cf513fe69ef871d415a45a27847779fae461c5047710edd`, `builder.leantar` `https://github.com/digama0/leangz` at `46485d0eca748ed2d2678e70d59949bbc602f32c`, `builder.con-leche` `https://github.com/leanprover/con-leche` at `b46cb0e6138d975e657857526839a3c7d8a1df20`.
- **R3.** `make audit-toolchain TOOLCHAIN=<toolchain>` refuses a `TOOLCHAIN` without a `source` pin; before cloning, compares `git ls-remote <url> refs/tags/<tag>^{}` with the pin of each external that names a `tag` and stops with `<project>: tag <tag> now names <commit>, pinned <commit>: update the reviewed pin` on a difference; checks `audits/toolchain/Dockerfile` against `dockerfile_sha256` before building the image `FROM` the pinned digest; and for v4.36.0 refuses to start unless the v4.33.0 tree is present and matches its manifest, naming `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0`.
- **R4.** Lean, every external, `leangz`, `con-leche` and `lean4export` are cloned on the host at their pins before the container starts; a first `docker run` with network runs only `cargo fetch --locked` for `nanoda`, `con-ron` and `leangz` into the writable mount; the build is a second `docker run --rm --user <uid>:<gid> --network none` with `CARGO_NET_OFFLINE=true`, the clones mounted read-only and copied (each copy keeping its `.git` with HEAD at the pin) into one writable mount, the only writable mount, with `HOME` inside it, for a v4.36.0 build the attested v4.33.0 tree bound read-only, and a git config (`GIT_CONFIG_GLOBAL`) whose `url.<local clone>.insteadOf <upstream URL>` entries redirect every external fetch to its local clone; the Dockerfile installs and names `gcc` and `g++` as the compiler; `leantar` is built from `leangz` and is first on `PATH` before Lean's CMake configure; the build's whole output is written to `~/.cache/math-proofs/audit-tools/lean-src/<toolchain>.build.log`, outside `work/`.
- **R5.** The build runs `cmake --preset release -B build/release -DCMAKE_INSTALL_PREFIX=<prefix>`, `make -C build/release`, `make -C build/release/stage1 <targets>` and `make -C build/release install`; the tree root is the directory containing the installed `bin/lean`, recorded in the manifest as `root`; for v4.36.0 it builds `con-leche` at its pin with `lake build con-leche`, the v4.33.0 tree's `bin/` first on `PATH` and no `elan` on `PATH`, and copies the binary into `<root>/bin/`; for v4.34.1 it builds `lean4export` at its existing pin against the root.
- **R6.** After the build, every external's checked-out commit, and `con-leche`'s, `leangz`'s and `lean4export`'s, must equal its pin, and inside the container `<root>/bin/lean --githash` must equal `source.commit` and `<root>/bin/lean --version` must report the tag's version; otherwise the build fails naming the project or binary and both values, and writes no tree under the final name.
- **R7.** After install, every library in an ELF file's `ldd` closure inside the container that resolves outside the tree root, other than `linux-vdso.so.1`, `libc.so.6`, `libm.so.6`, `libdl.so.2`, `libpthread.so.0`, `librt.so.1` and `ld-linux-x86-64.so.2`, is copied into `<root>/lib/bundled/`, and every ELF file under the root gets a `DT_RPATH` naming `<root>/lib/bundled` relative to itself (`$ORIGIN`-based) ahead of its existing `RUNPATH` entries, set with `patchelf --force-rpath` from the image; no step sets `LD_LIBRARY_PATH`.
- **R8.** A successful build writes `~/.cache/math-proofs/audit-tools/lean-src/<toolchain>/` by renaming a temporary sibling into place (an existing tree is first renamed aside, then removed once the new one is in place), holding the tree root and `MANIFEST.json` with `root`, every file's relative path and SHA-256 (bundled libraries included), the image digest, `dockerfile_sha256`, the SHA-256 of the installed package list, every pinned commit, each `Cargo.lock`'s SHA-256, `lean --githash` and `--version` output, and for v4.36.0 the SHA-256 of the v4.33.0 tree's `MANIFEST.json`; the host working directory under `lean-src/work/` is removed on exit, success or failure; the build prints the new manifest's SHA-256 so it can be pinned (R16).
- **R9.** `make audit` never invokes `docker`.
- **R10.** Before the first of C15, C16 and C17, the audit re-hashes the v4.34.1 and v4.36.0 trees against their `MANIFEST.json`, requires each `MANIFEST.json` to hash to its `source.manifest_sha256` pin (R16), compares the manifests' commits with `audits/tools.json`, and, inside the sandbox C15 to C17 use and under the environment the source `lake env` sets, checks with `ldd` that every library loaded by each of `lake`, `lean`, `leanchecker`, `lean4export`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche` and `con-ron` resolves under `/src-tc/<toolchain directory name>/` or is in the R7 glibc set and that none is `not found`; any failure makes C15, C16 and C17 `error` with reason `source toolchain <toolchain>: <what differs>; run make audit-toolchain TOOLCHAIN=<toolchain>`, `source toolchain <toolchain>: manifest not pinned` or `<binary> loads <path> from outside the tree`, and `results.json` records each manifest's SHA-256 under `source_toolchains`.
- **R11.** For C15 to C17 the sandbox binds each source tree's root read-only at `/src-tc/<toolchain directory name>`; C15 and C16 run their binaries through `/src-tc/<v4.34.1>/bin/lake -f lakefile.toml env <absolute binary>` and C17 runs `/src-tc/<v4.36.0>/bin/lake comparator`; no release `lake` or `lean` is invoked by C15 to C17 directly or through a `PATH` lookup, `LD_LIBRARY_PATH` is only what the source `lake env` sets, and C9 and C12 invoke only release binaries.
- **R12.** C15 runs `/src-tc/<v4.34.1>/bin/leanchecker -v --fresh` on each comparator's `solution_module` and passes only on exit 0 and the line `replaying <solution_module> with --fresh` for each.
- **R13.** C16 writes, for every export name C3 and C11 wrote, the same export with the source-built `lean4export` into `exports/source/`, and fails with reason `<name>: source-built export missing` when a named file is absent and `<name>: source-built export differs from release export (<sha256> vs <sha256>)` when it differs from the release export byte for byte.
- **R14.** C17 runs `/src-tc/<v4.36.0>/bin/lake comparator` with C12's generated config with `bin_dir` set to `/src-tc/<v4.36.0>/bin`, on the C3 and C11 exports, with C12's pass rule, timeout rule and log vocabulary filter; its prerequisites are C3, C11 and C16.
- **R15.** C15 to C17 run after C12 and before C13; C15 and C16 publish as `<id>: <status>` and C17's log is published filtered like C12's; each `MANIFEST.json` is copied into the record; the family page lists the kernels that ran from source with their commits, states that C15 to C17 check an independent, unstamped stage-1 build of the pinned commit, not a reproduction of the shipped stage-2 binaries, and states that Lean's `stage0/`, the base image and Ubuntu's packages (including the bundled GMP, libuv and OpenSSL), the crates under each `Cargo.lock`'s checksums, and the host's glibc are trusted.
- **R16.** `audits/tools.json`'s `source` object for v4.34.1 and v4.36.0 gains `manifest_sha256`, the SHA-256 of the tree's `MANIFEST.json`, pinned in a reviewed commit after V1's build; C15 to C17 are `error` until it is present and matches (R10).
- **V1.** `make audit-toolchain` succeeds for `leanprover/lean4:v4.33.0`, `leanprover/lean4:v4.34.1` and `leanprover/lean4:v4.36.0` on `claude`, in that order, with `gcc`/`g++` (or, if a tag fails to compile with them, an amendment naming the compiler); the build times, the compiler and each manifest's `root` are recorded in the PR body; and the source-built and release v4.34.1 `lean4export` outputs on the same C3 and C11 inputs are compared with `cmp`, an amendment to C16's rule following if they differ.
- **V2.** A full beal-385 run from master has C15, C16 and C17 `pass`, with C16 reporting every challenge and solution export byte-identical to the release exports, and C17's log showing all five kernels accepting.
- **V3.** With one byte of one file in a source tree changed, a run's C15 to C17 are `error` with the R10 reason; with one bundled library removed, they are `error` with the library reason; restored, they pass.
- **N1.** No change to the behaviour of C9, C11 and C12: `load_tools` accepts the new `source` key and `builder` object, and nothing else those checks read changes.
- **N2.** No host package installation: every build dependency comes from the Docker image.
- **N3.** No source build during `make audit`.
- **N4.** `stage0/` is not rebuilt from an older compiler; it stays trusted.
- **N5.** No `elan` in the build image, no prebuilt binary downloaded by the build, and no network during the build step itself (only during `cargo fetch`).

## Amendments

- R3 -> `make audit-toolchain TOOLCHAIN=<toolchain>` refuses a `TOOLCHAIN` without a `source` pin; before cloning, runs `git ls-remote <url> refs/tags/<tag> refs/tags/<tag>^{}` for each external that names a `tag`, takes the commit of the `^{}` line when there is one and of the `refs/tags/<tag>` line otherwise, stops with `<project>: tag <tag> not found` when neither line is printed, and stops with `<project>: tag <tag> now names <commit>, pinned <commit>: update the reviewed pin` when that commit differs from the pin; checks `audits/toolchain/Dockerfile` against `dockerfile_sha256` before building the image `FROM` the pinned digest; and for v4.36.0 refuses to start unless the v4.33.0 tree is present and matches its manifest, naming `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0`. — `cadical`'s `rel-2.1.2` is a lightweight tag, so `refs/tags/rel-2.1.2^{}` prints nothing and the approved R3 would stop every build; measured 2026-12-18 with `git ls-remote`: `rel-2.1.2` → `3ff42f04…` with no peeled line, while the three `mimalloc` tags are annotated and their `^{}` lines give the pins (plan-time amendment)
- R7 -> After install, every library in a dynamic ELF file's `ldd` closure inside the container that resolves outside the tree root, other than `linux-vdso.so.1`, `libc.so.6`, `libm.so.6`, `libdl.so.2`, `libpthread.so.0`, `librt.so.1` and `ld-linux-x86-64.so.2`, is copied into `<root>/lib/bundled/`, and every dynamic ELF file under the root gets a `DT_RPATH` naming `<root>/lib/bundled` relative to itself (`$ORIGIN`-based) ahead of its existing `RUNPATH` entries, set with `patchelf --force-rpath` from the image; an ELF file that `ldd` reports as not a dynamic executable loads no library and is left unpatched; no step sets `LD_LIBRARY_PATH`. — a static executable has no dynamic section, so `patchelf --set-rpath` cannot give it a `DT_RPATH`, and it loads no library for one to bind (Task 2 spec review, 2026-12-18)
- R8 -> A successful build writes `~/.cache/math-proofs/audit-tools/lean-src/<toolchain>/` by renaming a temporary sibling into place (an existing tree is first renamed aside, then removed once the new one is in place), holding the tree root and `MANIFEST.json` with `root`, every regular file's relative path and SHA-256 (bundled libraries included), every symbolic link's relative path and target (a relative target that resolves inside the tree root; any other link, and any file that is neither a regular file nor such a link, fails the build), the image digest, `dockerfile_sha256`, the SHA-256 of the installed package list, every pinned commit, each `Cargo.lock`'s SHA-256, `lean --githash` and `--version` output, and for v4.36.0 the SHA-256 of the v4.33.0 tree's `MANIFEST.json` as verified at the start of the build; the host working directory under `lean-src/work/` is removed on exit, success or failure, and a failed removal is reported naming the path and fails the build; the build prints the new manifest's SHA-256 so it can be pinned (R16). — a Lean install carries versioned shared-library links (the release v4.36.0 tree holds 13, e.g. `lib/libc++.so.1 -> libc++.so.1.0`), so "every file's SHA-256" would refuse a real tree after hours of building; the v4.33.0 hash taken at the end could name a tree rebuilt meanwhile; a silently failed cleanup is not "removed" (Task 4 reviews, 2026-12-18)
- finding R10 (2026-12-18, reviewer both): NOT-BUILT — Looked in audit_external.py for a pre-C15 re-hash of the v4.34.1/v4.36.0 trees, manifest_sha256 pin check, sandboxed ldd check, the three error reasons and results.json source_toolchains; the diff has none (audit_external.py changes are only shared-helper refactors and the load_tools source key).
- R10 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- finding R11 (2026-12-18, reviewer both): NOT-BUILT — No /src-tc/ bind, no C15-C17 invocation of the source lake env or lake comparator exists anywhere in the diff.
- R11 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- finding R12 (2026-12-18, reviewer both): NOT-BUILT — No C15 check running leanchecker -v --fresh or matching 'replaying <module> with --fresh' exists in the diff.
- R12 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- finding R13 (2026-12-18, reviewer both): NOT-BUILT — No C16 check writing exports/source/ or emitting 'source-built export missing'/'differs from release export' exists in the diff.
- R13 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- finding R14 (2026-12-18, reviewer both): NOT-BUILT — No C17 check running the source lake comparator with bin_dir=/src-tc/<v4.36.0>/bin and prerequisites C3, C11, C16 exists in the diff.
- R14 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- finding R15 (2026-12-18, reviewer both): NOT-BUILT — No C15-C17 placement between C12 and C13, no publishing of their status/log, no MANIFEST.json copy into the record and no family-page kernel/trust text exists in the diff (render_audit_site.py only adds audit_toolchain.py to required inputs).
- R15 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- finding R16 (2026-12-18, reviewer both): NOT-BUILT — load_source_pins accepts an optional manifest_sha256, but audits/tools.json carries no manifest_sha256 for v4.34.1 or v4.36.0 and nothing makes C15-C17 error on its absence or mismatch.
- R16 reviewed: PR 2 of the plan (Task 6) pins `manifest_sha256` from V1's build output and adds the C15 to C17 refusal; R16 itself says the pin lands in a reviewed commit after V1, which follows this PR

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

## Multi-Lens Review, round 2

Reviewed at commit: `597b410`

### Goal-Fit

Finding: on Linux Lean never fetches libuv: it links Ubuntu's libuv, GMP and OpenSSL 3 dynamically (`find_package`), so the libuv pin could never be checked and the image lacked `libuv1-dev`, `libssl-dev` and `pkgconf`; the source kernels' GMP would come from the host's mutable `/usr` while the release kernels link it statically; and nothing showed C15 to C17 ran source binaries, since the whole `~/.elan` is one bind an overlay can be shadowed by. Simpler: bind the source trees at a separate path and call binaries by absolute path.
Assumption: the kernels' shared libraries as resolved in the sandbox equal what the image built against and stay so; settled by design (bundled, R7, R10).
Disposition: Addressed (operator, 2026-12-17: "Yes and A"): libuv pin dropped, packages added; libraries bundled from the image and checked by `ldd` in the sandbox (option A); trees bound at `/src-tc/<toolchain>` with absolute-path invocation and an argv test (R11).

### Ergonomics

Finding: the same libuv and package defect; a moved tag found only after hours, with a remedy (rebuild) that cannot fix it; clones and build directories never removed; `CHECKS=C17` re-running C16 and the exports unstated.
Assumption: the source toolchain runs in the bwrap sandbox despite dynamic linking; settled by bundling and the R10 `ldd` check.
Disposition: Addressed (operator, 2026-12-17: "Yes and A"): `git ls-remote` tag check before cloning with an "update the reviewed pin" message (R3); `work/` removed on exit (R8); the `CHECKS=C17` cost stated.

### Risk

Finding: the same libuv, package and host-library defects; the stage 1 targets exist only under `build/release/stage1`; `cmake --install --prefix` is ignored (stage 1 installs to its configure-time prefix); the commit check ran after fetched code had already run, from a mount that code could rewrite; C9 and C12 stay on release binaries in the same run (confirmed). Process note: the lens ran the release `lean --version` and `--githash` once outside bwrap (read-only), reported to the operator.
Assumption: the source-built v4.34.1 library `.olean` files export as the release ones do, so C16's whole-file rule holds; uncertain.
Disposition: Addressed (operator, 2026-12-17: "Yes and A"): `make -C build/release/stage1 <targets>` and `-DLEAN_INSTALL_PREFIX` (R5); externals pre-cloned on the host and redirected with `insteadOf`, so the commit is fixed before any fetched code runs (R4); V1 compares the library `.olean` hashes and C16's rule is amended before implementation if they differ.

### Adversarial Spec Review (comparison/judge designs only)

N/A — fixed-rule checks and one byte comparison; no judge, no arms.

## Multi-Lens Review, round 3

Reviewed at commit: `57e3ae7`

### Goal-Fit

Finding: worth building; it closes the gap. One latent flaw: the bundle reached comparator's kernels only through `LD_LIBRARY_PATH`, which survives only because C12 runs `--inadvisably-no-sandbox` (`Check.lean:432-437`, 206-212); with comparator's own sandbox (`--clearenv`) the kernels would load the host's GMP while R10's `ldd`, run from another process, still passed. Probed: `insteadOf` redirects CMake's git clone, checkout and submodule steps to a local blobless clone with network blocked (HEAD `3ff42f04…`).
Assumption: Ubuntu 26.04's gcc 15.2 builds all three tags unpatched; settled only by V1.
Disposition: Addressed (operator, 2026-12-17: "Addressed"): `DT_RPATH` set with `patchelf` on every ELF, no `LD_LIBRARY_PATH` (R7, R10, R11); the compiler named, with an amendment path in V1.

### Ergonomics

Finding: `-DLEAN_INSTALL_PREFIX` installs into `<prefix>/lean-<ver>-linux`, so every path was one level off, and a missing `bin/` would send the operator into an hours-long rebuild loop; no build log survived a failure; renaming a new tree over an existing one fails (`[Errno 39] Directory not empty`, probed); the `.olean`-hash proxy in V1 cannot decide C16's rule because each header embeds a githash.
Assumption: the source and release `lean4export` write byte-identical exports; V1 now measures it with `cmp` on real inputs.
Disposition: Addressed (operator, 2026-12-17: "Addressed"): `-DCMAKE_INSTALL_PREFIX` and a recorded `root` (R5, R8); the build log kept outside `work/` (R4); the old tree renamed aside first (R8); V1 compares exports with `cmp`.

### Risk

Finding: no load-bearing flaw; probed clean: `insteadOf` redirection (with `GIT_ALLOW_PROTOCOL=file`), environment inheritance, sysroot resolution (no escape from `/src-tc`), `ldd` as a script in the sandbox, image libstdc++ against host glibc, con-leche's static Lean runtime, release `.olean` headers loading in the source build. Four defects: the v4.33.0 tree was never mounted into the v4.36.0 container; the bundling prose and R7 disagreed on the tree's own `libleanshared*.so`, and `linux-vdso` would trip R10; `load_tools` rejects a new `source` key, contradicting N1; the install path.
Assumption: no uncertain assumption breaks the design; the compiler and C16 byte identity are settled by V1.
Disposition: Addressed (operator, 2026-12-17: "Addressed"): the v4.33.0 tree bound read-only (R4); bundling limited to libraries resolved outside the root, `linux-vdso.so.1` named, R10 accepts anything under the tree (R7, R10); N1 narrowed to behaviour, with `load_tools` accepting the new keys; the install path (R5).

### Adversarial Spec Review (comparison/judge designs only)

N/A — fixed-rule checks and one byte comparison; no judge, no arms.

### Stopping

Round 3's findings sit in the build apparatus (install layout, mounts, log retention, a rename) rather than the design, and the round-3 risk lens found no load-bearing flaw; the remaining open points (the compiler, C16 byte identity) are settled by V1's first build, not by a fourth prose round.


## External Review

### Round 1 (reviewed at `8f00b33e7c2bdb65901ac5c2b214df2f89b5f27d`)

Report: [round1.md](2026-12-17-audit-source-toolchain-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | C15 and C16 run through `/src-tc/<v4.34.1>/bin/lake -f lakefile.toml env <absolute binary>`, so `LEAN_SYSROOT` and `LEAN_PATH` come from the source lake (Design, The checks; R11); R10's `ldd` runs under that environment; Testing adds a fake `lean` on `PATH` that fails if called and a `LEAN_SYSROOT` assertion | unjudged || operator, 2026-12-18: "yes" |
| F1.2 | Fixed | R4: copies keep `.git` with HEAD at the pin; R6: `lean --githash` must equal `source.commit` and `--version` the tag; R8 records both | unjudged || operator, 2026-12-18: "yes" |
| F1.3 | Fixed | Design states an independent, unstamped stage-1 build, not a reproduction of the stage-2 release; R15 puts it on the family page | unjudged || operator, 2026-12-18: "yes" |
| F1.4 | Fixed | R4: a networked `cargo fetch --locked` run, then the build in `docker run --network none` with `CARGO_NET_OFFLINE=true`; N5 forbids network in the build step; Testing asserts `--network none` in the argv | unjudged || operator, 2026-12-18: "yes" |
| F1.5 | Fixed | R4 clones `lean4export` on the host; R6 checks its commit | unjudged || operator, 2026-12-18: "yes" |
| F1.6 | Fixed | R10 lists `lake`, `lean`, `leanchecker`, `lean4export`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche` and `con-ron` | unjudged || operator, 2026-12-18: "yes" |
| F1.7 | Fixed | R16: `source.manifest_sha256` pinned in a reviewed commit after V1's build; R10 requires it, so a rewritten tree and manifest in the cache is refused, not just drift | unjudged || operator, 2026-12-18: "yes" |
| F1.8 | Fixed | R8: the v4.36.0 manifest records the SHA-256 of the v4.33.0 tree's manifest | unjudged || operator, 2026-12-18: "yes" |

Stopped: reviewer recommended stopping in round 1

## Spec alignment (2026-12-18)

- spec: docs/superpowers/specs/2026-12-17-audit-source-toolchain-design.md
- anchor: 593baa7e5a912b44ab723792f6f13d1b2fa172eb
- in scope: R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16
- out of scope: none

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |
| R10 | both | NOT-BUILT | Looked in audit_external.py for a pre-C15 re-hash of the v4.34.1/v4.36.0 trees, manifest_sha256 pin check, sandboxed ldd check, the three error reasons and results.json source_toolchains; the diff has none (audit_external.py changes are only shared-helper refactors and the load_tools source key). | - R10 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1 |
| R11 | both | NOT-BUILT | No /src-tc/ bind, no C15-C17 invocation of the source lake env or lake comparator exists anywhere in the diff. | - R11 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1 |
| R12 | both | NOT-BUILT | No C15 check running leanchecker -v --fresh or matching 'replaying <module> with --fresh' exists in the diff. | - R12 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1 |
| R13 | both | NOT-BUILT | No C16 check writing exports/source/ or emitting 'source-built export missing'/'differs from release export' exists in the diff. | - R13 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1 |
| R14 | both | NOT-BUILT | No C17 check running the source lake comparator with bin_dir=/src-tc/<v4.36.0>/bin and prerequisites C3, C11, C16 exists in the diff. | - R14 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1 |
| R15 | both | NOT-BUILT | No C15-C17 placement between C12 and C13, no publishing of their status/log, no MANIFEST.json copy into the record and no family-page kernel/trust text exists in the diff (render_audit_site.py only adds audit_toolchain.py to required inputs). | - R15 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1 |
| R16 | both | NOT-BUILT | load_source_pins accepts an optional manifest_sha256, but audits/tools.json carries no manifest_sha256 for v4.34.1 or v4.36.0 and nothing makes C15-C17 error on its absence or mismatch. | - R16 reviewed: PR 2 of the plan (Task 6) pins `manifest_sha256` from V1's build output and adds the C15 to C17 refusal; R16 itself says the pin lands in a reviewed commit after V1, which follows this PR |

### Reviewed

- R10 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- R11 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- R12 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- R13 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- R14 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- R15 reviewed: not built in this PR by plan; docs/superpowers/plans/2026-12-18-audit-source-toolchain.md splits the work into PR 1 (Tasks 1 to 5, R1 to R9, the builder) and PR 2 (Tasks 6 to 10, R10 to R16, the audit checks), which follows V1
- R16 reviewed: PR 2 of the plan (Task 6) pins `manifest_sha256` from V1's build output and adds the C15 to C17 refusal; R16 itself says the pin lands in a reviewed commit after V1, which follows this PR

### Verifications

- V1: no evidence recorded
- V2: no evidence recorded
- V3: no evidence recorded
