# Byte-Reproducible Source Toolchains — Design

**Date:** 2026-12-20
**Status:** Approved
- **Approved:** 2026-12-20, operator: "Approved" (spec r5 and the external-review dispositions)
**Decision record:** ADR-0008 (proof claims are measured, not asserted), determinism piece 1
**Builds on:** `docs/superpowers/specs/2026-12-17-audit-source-toolchain-design.md` (R1 to R18)

## Problem

`make audit-toolchain` builds Lean v4.33.0, v4.34.1 and v4.36.0 and the C12 kernels from pinned source, and the v4.34.1 and v4.36.0 trees' `MANIFEST.json` are pinned by hash in `audits/tools.json` (v4.33.0 through `v4330_manifest_sha256` in v4.36.0's manifest). Two builds of the same pins are not byte-identical, so the manifest pin cannot be reproduced by anyone else, and the audit site has to tell a reader to pin their own manifest hashes. ADR-0008 requires the reproducibility claim to rest on a measured equality.

## Measurements (2026-12-19 and 2026-12-20; `claude`, AMD Threadripper 3960X (Zen 2), 48 threads; the 7950X, AMD Ryzen 9 7950X (Zen 4), 32 threads; both ext4, same snapshot image `3c2a8ec6…`)

| What | Result |
|---|---|
| Rebuild on `claude` vs the trees in run 20261219T065753Z | v4.34.1: 17,668 of 17,672 files identical; v4.36.0: 18,168 of 18,174. The rest are compiled binaries. |
| Stamps in the differing binaries | `bin/cadical` holds `Dec 20 2026 00:55:06`; `libleanshared.so` and `libleanrt.a` hold mimalloc's `00:58:20` / `Dec 20 2026`: `__DATE__`/`__TIME__` |
| v4.33.0 built on `claude` vs the 7950X | 17,421 of 17,426 identical; differing: `bin/cadical`, `libleanrt.a`, `libleanshared.so` (stamps) and `libLake.a`, `libLake_shared.so` |
| `libLake.a` member order | same 159 members, different order between machines; identical on `claude` at `-j48` and `-j32`, so the job count is not the cause |
| Raw `readdir` order | the same 128 file names list in different `ls -U` order on the two machines (per-filesystem ext4 hash seed) |
| Cause in source | `Lean.forEachModuleInDir` iterates `readDir` unsorted; upstream fixed it in Lake (`LeanLib.getModuleArray` sorts, leanprover/lean4#17094, merged 2026-12-12, for #17020); none of the three pinned versions contains it; Lean's own `libLake.a` is built in stage 1 by the stage0 Lake, so only a runtime change reaches it |
| Experiment (commit `3688b1d` on `exp/repro`): `SOURCE_DATE_EPOCH` = pinned Lean commit time, `lean_io_read_dir` sorted in `src/runtime/io.cpp` and `stage0/src/runtime/io.cpp` | `MANIFEST.json` equal on both machines: v4.33.0 `c5b5b3b0…`, 17,426/17,426 files; v4.34.1 `f4967bef…`, 17,672/17,672; v4.36.0 `c5df9624…`, 18,174/18,174 |
| Experiment at 2 CPUs (`claude`, `--cpuset-cpus=0-1`, `make -j2` forced in-process; the job count is not printed in that log) | v4.33.0 `MANIFEST.json` `c5b5b3b0…`, equal to both machines' builds; 87 min against 10 min unrestricted |
| Experiment with the work directory on tmpfs (`claude`, `findmnt -no FSTYPE` printed `tmpfs`; the filesystem on which the unpatched Lake archive order differed) | v4.33.0 `MANIFEST.json` `c5b5b3b0…`, 17,426 files, equal to the ext4 builds; 10 min |
| Clone time | cold `git clone` of lean4 from GitHub: about 28 min on the 7950X, 31 min for the mirror on `claude`; the mirror copied to the 7950X over the LAN in 17 s; a build from the mirror took 8 to 13 min in total |

These experiment hashes prove the method, not the pins: the implementation adds fields to the manifest, so its hashes will differ.

## Design

> **Superseded in part by the Amendments below.** Item 2's patch staging into `work/rw` and path-based `git apply`, item 6's trusted list, and the closing paragraph's three mounts describe the r5 design. As built: the patch is host-written to `work/job` and mounted read-only at `/job` (R5), applied from stdin with `--whitespace=nowarn`; the networked fetch run writes only `work/cargo` and the build copies only verified crates (R13); and the patched trust text also names the leantar, con-leche and lean4export sources (R15).

Scope: linux/amd64 hosts only (operator, 2026-12-20). The reproduction promise, the pins and the site's wording cover linux/amd64; other architectures are refused with a remedy, not offered a different hash.

1. **Platform.** The Dockerfile's `FROM` pins the linux/amd64 manifest digest `ubuntu:26.04@sha256:59ece4bf6b7ecc5850550e13c2703fd252715fa4b0108bddb402651f68274c4c`, the amd64 child of the index `a8417def…` (same layers, so `packages_sha256` is unchanged and only `dockerfile_sha256` moves). `make audit-toolchain` refuses before cloning when the Docker daemon cannot be reached or its architecture (`docker info --format '{{.Architecture}}'`) is not `x86_64`; the daemon, not the host Python's `uname -m`, decides, because Rosetta reports `x86_64` on arm64.
2. **Sorted `readDir`, a local patch per toolchain.** `audits/patches/lean4-readdir-sorted.patch` changes `lean_io_read_dir` in `src/runtime/io.cpp` and `stage0/src/runtime/io.cpp` to collect entry names, sort them bytewise with `std::sort`, then build the array. It is a local patch, not a backport: upstream fixed the same symptom in Lake (`LeanLib.getModuleArray`, leanprover/lean4#17094, for #17020), which none of the pinned versions contains, and Lean's own `libLake.a` is built in stage 1 by the stage0 Lake, which a `src/` change does not reach. Each toolchain's `source` carries an optional `lean_patch` (`path`, `sha256`); all three current pins carry it, and a future pin whose Lean and stage0 contain #17094 omits it. The host checks the hash and copies the verified bytes into the build's writable `work/rw`; the container applies that copy with `git apply --check` and `git apply` before CMake. One diff applies to all three pinned versions (`git apply --check`, 9 of 9).
3. **`SOURCE_DATE_EPOCH`.** After the host clone passes its pinned-commit check, the build reads `git log -1 --format=%ct` of the pinned Lean commit, parses it as an integer and passes `-e SOURCE_DATE_EPOCH=<n>` to the build `docker run`.
4. **Manifest provenance.** `MANIFEST.json` gains `lean_patch_sha256` (null when the toolchain carries no patch) and `source_date_epoch`; the tree check compares both, and the pinned manifest hash covers them.
5. **Job count, recorded and overridable.** The default stays `os.cpu_count()`; `make audit-toolchain BUILD_JOBS=<n>` overrides it, and the build log prints the job count used. Output was measured equal at 48 and 32 jobs, and an experiment build at 2 CPUs matched (Measurements); V2 re-measures that with this implementation.
6. **Disclosure on the site.** The source-toolchain text, the pin sentence and the patch list describe the build once: Lean built from the pinned commit plus one named local runtime patch, build stamps fixed to the commit's time, reproducible on linux/amd64 while the pinned snapshot and upstream repositories still serve the pinned inputs. Which text a run page shows depends on that run's own `tools.json` at its recording commit: with `lean_patch`, the new text; without it, today's text, which is true of those builds. The same test decides whether the patch is a required input, so the three recorded runs, which predate it, render byte-identically.

Local git mirrors, which cut a rebuild's clone from about 28 min to seconds, are speed, not proof; they move to their own spec (Backlog), and nothing here depends on them.

An `LD_PRELOAD` shim sorting `readdir` inside the build container would leave Lean's source unpatched, but it trusts extra build-environment code and works only if stage0 Lake lists directories through glibc's `readdir`, which is unmeasured; the runtime patch is 15 lines, applied to pinned source and measured, so it was chosen (external review F1.4).

The build container fixes the environment that could vary: fixed mounts (`/in`, `/work`, `/driver`) and only the variables `_run_argv` sets, so the host's working directory, `TZ` and `LANG` do not reach it. The container hostname is Docker's random id, which differed in every experiment build, all of which matched.

## Requirements

- **R1.** The Dockerfile's `FROM` is `ubuntu:26.04@sha256:59ece4bf6b7ecc5850550e13c2703fd252715fa4b0108bddb402651f68274c4c` and `tools.json` `builder.image` names the same digest.
- **R2.** `make audit-toolchain` stops before any clone when `docker info --format '{{.Architecture}}'` exits non-zero, with `audit-toolchain: cannot reach the Docker daemon (docker info exited <rc>)`, and when it exits 0 but does not print `x86_64`, with `audit-toolchain: linux/amd64 only (the Docker daemon reports <arch>); build on an x86_64 Linux host, not under emulation`.
- **R3.** `audits/patches/lean4-readdir-sorted.patch` changes only `src/runtime/io.cpp` and `stage0/src/runtime/io.cpp`, making `lean_io_read_dir` collect entry names, sort them with `std::sort` and the default `std::string` comparator (bytewise) and then build the result array.
- **R4.** Each of the three toolchains' `source` in `tools.json` carries `lean_patch` with `path` `audits/patches/lean4-readdir-sorted.patch` and `sha256` equal to that file's SHA-256; `lean_patch` is optional in the loader, and one whose `sha256` does not match its file, or whose `path` is not under `audits/patches/`, is refused.
- **R5.** For a toolchain with `lean_patch`, the host copies the hash-verified bytes into `work/rw`, and the container runs `git apply --check` then `git apply` on the Lean clone before CMake, stopping with `lean_patch: does not apply` when the check fails.
- **R6.** After the host clone's pinned-commit check, the build passes `-e SOURCE_DATE_EPOCH=<n>` to the build `docker run`, `<n>` being `git log -1 --format=%ct` of the pinned Lean commit parsed as an integer.
- **R7.** `MANIFEST.json` records `lean_patch_sha256` (the patch's SHA-256, or null for a toolchain without `lean_patch`) and an integer `source_date_epoch`. The tree check refuses a tree whose `lean_patch_sha256` key is missing or differs from its toolchain's `tools.json` value or whose `source_date_epoch` is missing or not an integer, and this includes `_require_v433_tree`, which a v4.36.0 build runs on the v4.33.0 tree; its refusal names the remedy `make audit-toolchain TOOLCHAIN=leanprover/lean4:v4.33.0`.
- **R8.** The `audit-toolchain` Makefile target exports `BUILD_JOBS`, `scripts/audit_toolchain_cli.py build` gains `--jobs <n>` (default `os.cpu_count()`), which `_prepare` passes to `write_job`; a non-positive or non-integer value is refused, and the build log prints `jobs: <n>`. `make audit`'s existing `JOBS` is not read by the toolchain build.
- **R9.** A run's required and recorded inputs include each `lean_patch.path` carried by the source toolchains the run uses (v4.33.0, v4.34.1 and v4.36.0 for C15 to C17, not only `doc.toolchain`), in all three places that list them: `_input_paths` (what a run records), `_tool_patches` (what recording requires) and the renderer's `_patch_inputs`; each reads the run's own `tools.json`, so a run whose `tools.json` carries no `lean_patch` lists none.
- **R10.** For a run any of whose source toolchains carries `lean_patch` in its `tools.json` (the text names the toolchains that carry it when not all do), the site's source-toolchain trust text reads: "C15 to C17 check an independent stage-1 build of the pinned commit plus one local runtime patch, `audits/patches/lean4-readdir-sorted.patch`, which sorts directory listings so Lake's archives do not depend on the filesystem; upstream fixed the same issue in Lake (leanprover/lean4#17094), which the pinned versions predate, and Lean's own `libLake.a` is built by the stage0 Lake, so the sort is applied in the runtime. Build stamps are fixed to the pinned commit's time. This is not a reproduction of the shipped stage-2 binaries. Trusted: Lean's `stage0/`, the base image and Ubuntu packages (including the bundled GMP, libuv and OpenSSL), the crates under each `Cargo.lock`'s checksums, and the host's glibc." A run without `lean_patch` keeps today's `SOURCE_TRUST` text.
- **R11.** For a run any of whose source toolchains carries `lean_patch` in its `tools.json`, the pin sentence reads: "C15 to C17 check {pinned} against the manifest hashes pinned in `audits/tools.json`{unpinned}. A toolchain built from these pins on a linux/amd64 host must reproduce them, while the pinned Ubuntu snapshot and upstream repositories still serve the pinned inputs; a mismatch is a reproducibility failure. What should then match this run is every check's verdict and the export hashes." A run without `lean_patch` keeps today's `PIN_NOTE` text.
- **R12.** `tools.json` pins v4.34.1's and v4.36.0's `manifest_sha256` to the hashes of trees built by this implementation (V1).

- **V1.** Each of v4.33.0, v4.34.1 and v4.36.0, built by this implementation on `claude` and on the 7950X, gives an equal `MANIFEST.json` hash on both, with equal file counts and `bin/lean` present in each tree; only then are R12's pins set, from those builds.
- **V2.** A build of v4.33.0 on `claude` limited to 2 CPUs (`--cpuset-cpus=0-1`, `BUILD_JOBS=2`, the log showing `jobs: 2`) gives V1's `MANIFEST.json` hash and file count.
- **V3.** A build of v4.33.0 whose work directory is on tmpfs (`findmnt -no FSTYPE` of it printing `tmpfs`, recorded) gives V1's `MANIFEST.json` hash and file count.
- **V4.** A build of v4.33.0 by a host account with a different uid (`id -u` recorded) gives V1's `MANIFEST.json` hash and file count.
- **V5.** Each is refused, while V1's builds are accepted: a tree with one byte of one file changed; a `tools.json` whose `lean_patch.sha256` does not match the file; a v4.33.0 tree whose manifest records a different or no `lean_patch_sha256`, refused by `_require_v433_tree` during a v4.36.0 build with R7's remedy text (the pinned toolchains' manifest hash would refuse such a tree before R7's comparison runs); a Docker daemon reporting an architecture other than `x86_64`.
- **V6.** The three recorded beal-385 runs render byte-identically before and after this change, and a fixture run whose `tools.json` carries `lean_patch` renders R10's and R11's text.
- **V7.** Before any pin omits `lean_patch`, that pin built without the patch on `claude` and the 7950X gives equal `MANIFEST.json` hashes; #17094 sorts only `LeanLib.getModuleArray`, so its presence alone is not evidence.
- **V8.** One build of v4.33.0 by this implementation on a non-AMD linux/amd64 host (an Intel machine or a GitHub-hosted `ubuntu-latest` runner, CPU model recorded) gives V1's `MANIFEST.json` hash and file count; until it does, R11's sentence is not published.

- **N1.** No change to what C15 to C17 check or record beyond the input list (R9).
- **N2.** No toolchain version or Mathlib bump.
- **N3.** No network access during the build step and no host package installation (source-toolchain spec N2, N5).
- **N4.** No support for architectures other than linux/amd64.
- **N5.** No local git mirrors (own spec, Backlog).

## Amendments

- R5 -> For a toolchain with `lean_patch`, the host writes the hash-verified bytes to `work/job/lean.patch` beside `job.json` and `gitconfig`, a host-written directory mounted read-only at `/job` in both container runs; the container reads `/job/lean.patch` once, hashes those bytes, and runs `git apply --whitespace=nowarn --check -` then `git apply --whitespace=nowarn -` on the Lean clone with those bytes on stdin before CMake, stopping with `lean_patch: does not apply` when the check fails. — Phase 3 security review F1: the networked fetch run shared the build's writable `/work`, so it could plant source, a `gitconfig` that changes what `git apply` produces, a cargo config or an edited job; operator 2026-12-20: "do both and rerun V1".
- adds R13: The networked fetch run's only writable mount is the host's `work/cargo` (its `CARGO_HOME`); the offline build run gets a fresh writable `/work`, `/job` read-only, and `work/cargo` read-only, from which it copies only the `registry` and `git` subdirectories into its own `CARGO_HOME`, so nothing the fetch run writes reaches the build except crate sources checked against `Cargo.lock`. — Phase 3 security review F1; operator 2026-12-20.
- adds R14: The source-toolchain trust text names the patch path(s) taken from the run's own recorded `tools.json` (escaped), and a run with no recording commit is treated as patched when its `results.json` `inputs` names a `lean_patch` path. — Phase 3 security review F2; operator 2026-12-20.
- R13 -> The networked fetch run's only writable mount is the host's `work/cargo` (its `CARGO_HOME`); the offline build run gets a fresh writable `/work`, `/job` read-only and `work/cargo` read-only, and copies into its own `CARGO_HOME` only `registry/index` and the `.crate` files under `registry/cache`, each a regular file (no symlink) whose sha256 equals the `checksum` of its package in a pinned clone's `Cargo.lock`, refusing with `cargo_cache: <path>: <reason>` any other entry, including `registry/src`, `git/` and a `.crate` with no matching checksum. — Phase 3 security review cycle 2 F1: cargo trusts its cache without re-checking it, measured with a planted `registry/src` tree and a repacked `.crate`; operator 2026-12-20 (rigor over disclosure).
- R4 -> Each of the three toolchains' `source` in `tools.json` carries `lean_patch` with `path` `audits/patches/lean4-readdir-sorted.patch` and `sha256` equal to that file's SHA-256; `lean_patch` is optional in the loader, and one whose `sha256` does not match its file, or whose `path` is not `audits/patches/lean4-<name>.patch` with `<name>` of letters, digits, `.`, `_` or `-`, is refused. — Phase 3 security review cycle 2 F2: the renderer recognises unrecorded patched runs by the `audits/patches/lean4-` prefix, so the loader must accept no other name.
- adds R15: The patched source-trust text's trusted list also names the pinned `leantar` (leangz), `con-leche` and `lean4export` sources, which run with write access to the source tree and the install prefix, and two or more distinct patch paths render as "local runtime patches <A> and <B>". — Phase 3 security review cycle 2 F3 and the branch-review delta; operator 2026-12-20.
- R13 -> The networked fetch run's only writable mount is the host's `work/cargo` (its `CARGO_HOME`); the offline build run gets a fresh writable `/work`, `/job` read-only and `work/cargo` read-only, and copies into its own `CARGO_HOME` only `registry/index` and the `.crate` files under `registry/cache`, each a regular file (no symlink) whose sha256 equals the `checksum` of its package in a pinned clone's `Cargo.lock`; it skips, without copying, cargo's own state (`.global-cache`, `.package-cache`, `.package-cache-mutate`, `registry/CACHEDIR.TAG`) and the extracted `registry/src`, which cargo re-creates from the verified crates; and it refuses with `cargo_cache: <path>: <reason>` any other entry, including `git/` and a `.crate` with no matching checksum. — a real `cargo fetch` writes those five entries (measured, cargo 1.100.1), so refusing them failed every build; an offline build from index plus verified crates alone succeeds (measured); none of the pinned `Cargo.lock` files (leangz, nanoda_lib, con-ron) has a git source.
- R2 -> `make audit-toolchain` stops before any pin is read when `docker info --format '{{.Architecture}}'` exits non-zero or times out, printing `audit_toolchain: cannot reach the Docker daemon (docker info exited <rc>)` (or `... timed out`), and when it exits 0 but does not print `x86_64`, printing `audit_toolchain: linux/amd64 only (the Docker daemon reports <arch>); build on an x86_64 Linux host, not under emulation`. — the CLI prefixes every refusal with `audit_toolchain:`, so the message body carries no prefix of its own; the reviewer measured the printed lines; a hung daemon needs a timeout.
- N1 -> No change to what C15 to C17 check or record beyond the input list (R9) and R7's provenance refusal in the tree check (`_pin_reason`, `_require_v433_tree`). — R7 requires that refusal and `_pin_reason` is the tree check for the pinned toolchains; the plan's non-goal check found N1's wording excluded it.
- N5 -> No local git mirrors in the shipped code (own spec, Backlog); evidence builds may clone from mirrors through a harness outside the repo, since the pinned-commit check is unchanged and no byte comes from the clone source. — the plan's V1 evidence runs use the experiment wrapper; N5's wording left that unclear.
- finding R9 (2026-12-20, reviewer both): DIFFERS — The lean patch paths are appended in audit_external._required_inputs (after _tool_patches) and in the renderer's _required_inputs (after _patch_inputs), not inside _tool_patches or _patch_inputs; they are taken from every leanprover/lean4: entry of tools.json, not only the source toolchains the run uses; and audit_external._required_inputs reads origin master's tools.json (_origin_json), not the run's own, while _input_paths reads the working-tree copy.
- R9 -> A run's recorded and required inputs include the `lean_patch.path` of every `leanprover/lean4:` entry of the `tools.json` they read that carries one (today exactly the three source toolchains a run uses), in all three places that list them: `_input_paths` (what a run records, from the run's own `tools.json`), `audit_external._required_inputs` (what recording requires, from origin master's `tools.json`, as every other required input is) and the renderer's `_required_inputs` (from the run's `tools.json` at its recording commit); a `tools.json` with no `lean_patch` lists none. — the paths are appended beside `_tool_patches` and `_patch_inputs` rather than inside them, and keyed on every source toolchain rather than the run's own, because a run's C15 to C17 use all three trees; the sets are equal for today's data and recording already requires every input to equal origin master's blob.

## Multi-Lens Review

Reviewed at commit: `f5185e7` (round 1)

### Goal-Fit

Finding: Worth building; `_pin_reason` compares the pin exactly, so today a stranger's build fails C15 to C17. The runtime patch was invisible: under `builder`, neither `_tool_patches` (run inputs) nor `_patch_inputs` (site) would name it, so "built from pinned source" stops being literally true. Mirrors are a convenience, not proof. V4 (now V6) passed on a no-op clone.
Assumption: output is independent of job count at small core counts (only 48 and 32 measured); settled by a 2-CPU build.
Disposition: Addressed: R8 discloses the patch exactly as a local patch (operator, 2026-12-20: "A"); V2 measures the 2-CPU build; V6 requires clones at pinned HEADs from the mirror.

### Ergonomics

Finding: The pinned image is a multi-architecture index and nothing checks the host, so an arm64 reader builds a tree that can never match while R8 called that a failure and removed the only remedy. V3 (now V5) and V4 (now V6) could pass vacuously. Verified: one diff applies to all three versions (`git apply --check` 9/9); storage driver and kernel already differed between the hosts.
Assumption: the two AMD hosts with 32 or more threads represent a stranger's host; settled by a low-CPU build.
Disposition: Addressed: linux/amd64 only (operator, 2026-12-20): R1 pins the amd64 digest, R2 refuses other hosts with a remedy, R12 scopes the sentence, N4; V2 low-CPU build.

### Risk

Finding: Patch and SOURCE_DATE_EPOCH change no verdict (every `.olean`, `bin/lean`, `bin/leanchecker` identical to the unpatched trees). Mirrors add the risk: `fetch --prune` with auto-gc can delete a previously pinned commit; untagged pins no longer prove upstream still serves them; mirror paths need plain components. R3 did not say how the patch reaches the container. V3 did not reach R5's tree check.
Assumption: two-host ext4 equality carries to other builders and filesystems; settled by a build on a different filesystem.
Disposition: Addressed: R9 drops `--prune` and sets `gc.auto=0`, plain path components; R10 preflights every pin; R5 copies the verified bytes and re-checks in the container; V5 adds an older-patch tree; V3 measures a tmpfs work directory.

### Round 2 (reviewed at `f943be1`)

Goal-fit: Worth building; the mirror half (R9, R10, V6) serves no part of the stated problem and R10 cannot be built: `git ls-remote` gives tips, not history, and 4 of 7 pins (con-leche, nanoda_lib, con-ron, lean4lean) are not tips. V2 had no job-count mechanism; V3 and V4 did not record their conditions. R2's `uname -m` reports `x86_64` under Rosetta. Assumption: the snapshot's TLS chain reaches ISRG Root X1 only through the Root YR cross-sign; settled by Let's Encrypt's published end date for it.
Ergonomics: Same R10 defect; a builder-wide patch cannot be retired per toolchain; `SOURCE_TRUST` ("unstamped stage-1 build of the pinned commit") contradicts R8; V2's `os.cpu_count()` ignores the cpuset. Assumption: CPU vendor and host filesystem do not change the output; settled by a tmpfs or other-filesystem build and an Intel or CI-runner build.
Risk: Same R10 defect; R10 passes on a `refs/pull/*` ref; no `--prune` does not protect a force-pushed pin; an always-required patch input would stop the three recorded runs rendering; V1 passes on equal empty builds. Assumption: two ext4 hosts span the variance; settled by V3 then V2.
Disposition: Addressed in r3: mirrors removed to their own spec (N5, Backlog); the patch is per toolchain and optional (R4, R7); the patch input is conditional on the run's own `tools.json` (R9) and V6 checks the recorded runs render unchanged; R10 and R11 rewrite `SOURCE_TRUST` and `PIN_NOTE` as one account, with the snapshot time bound; R2 asks the Docker daemon; R8 adds `JOBS` and logs it; V1 to V4 record file counts and conditions. V2 measured early (2 CPUs, equal hash); the TLS cross-sign date is already a Backlog row (P3, Root YR cross-certificate expiring 2032-09-02), and R11's time bound covers it.

### Round 3 (reviewed at `450fc53`, one lens covering all three)

Finding: R10 and R11 changed constants shared by every run page, so the recorded runs would claim a patch and a "must reproduce" their unpatched builds never had, and V6 failed by construction; v4.33.0's tree check (`_require_v433_tree`) never compares with `tools.json`, so R7 skipped it; R9 omitted `_input_paths` (recording would refuse every new run) and keyed on `doc.toolchain` only; the 2-CPU experiment was claimed as V2; `JOBS` already means check parallelism for `make audit`; R3 omitted the comparator; the plan index row still named mirrors.
Assumption: a pin containing #17094 is reproducible without the patch; #17094 sorts one call site only.
Disposition: Addressed in r4: R10/R11 apply only to runs whose `tools.json` carries `lean_patch`, others keep today's text, and V6 adds the positive case; R7 names `_require_v433_tree` and its remedy; R9 names all three listing sites and the union of source toolchains; Design item 5 no longer claims V2; R8 uses `BUILD_JOBS` and `--jobs`; R3 names the comparator; V7 requires a two-host check before any pin drops the patch; index row fixed.

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.

## External Review

### Round 1 (reviewed at `2ae0252`)

Report: [round1.md](2026-12-20-reproducible-source-toolchains-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | V8 added: a build on a non-AMD amd64 host (Intel or GitHub `ubuntu-latest`, CPU model recorded) must match before R11's sentence is published. Measured on `claude`: `grep -cE 'march=native|mtune=native|target-cpu=native'` over the three build logs and the three experiment trees gives 0, but CMake does not echo compiler flags by default, so that zero is weak and V8 is the real check | unjudged | |
| F1.2 | Fixed | Design item 5 and V2 say `BUILD_JOBS` | unjudged | |
| F1.3 | Fixed | V5's third case targets `_require_v433_tree` with R7's remedy; R7 refuses a missing or differing `lean_patch_sha256` key | unjudged | |
| F1.4 | Fixed | Design records the `LD_PRELOAD` alternative and why the runtime patch was chosen | unjudged | |
| F1.5 | Fixed | R2 gives a separate message when `docker info` exits non-zero | unjudged | |
| F1.6 | Fixed | Problem section says v4.33.0 is pinned through `v4330_manifest_sha256` | unjudged | |
| F1.7 | Rebutted | The job count does not change the output (measured at 48, 32 and 2 jobs); a CPU-limited reader sets `BUILD_JOBS` (R8). Changing the default to `sched_getaffinity` is a memory nicety outside this spec's goal | unjudged | |
| F1.8 | Fixed | R10 and R11 apply when any source toolchain carries `lean_patch`, and R10's text names the toolchains that carry it when not all do | unjudged | |

Stopped: reviewer recommended stopping in round 1

## Spec alignment (2026-12-20)

- spec: docs/superpowers/specs/2026-12-20-reproducible-source-toolchains-design.md
- anchor: d28ba433ddf132dd105daf8ed82535c4ddf5dd0a
- in scope: R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15
- out of scope: none

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |
| R9 | both | DIFFERS | The lean patch paths are appended in audit_external._required_inputs (after _tool_patches) and in the renderer's _required_inputs (after _patch_inputs), not inside _tool_patches or _patch_inputs; they are taken from every leanprover/lean4: entry of tools.json, not only the source toolchains the run uses; and audit_external._required_inputs reads origin master's tools.json (_origin_json), not the run's own, while _input_paths reads the working-tree copy. | - R9 -> A run's recorded and required inputs include the `lean_patch.path` of every `leanprover/lean4:` entry of the `tools.json` they read that carries one (today exactly the three source toolchains a run uses), in all three places that list them: `_input_paths` (what a run records, from the run's own `tools.json`), `audit_external._required_inputs` (what recording requires, from origin master's `tools.json`, as every other required input is) and the renderer's `_required_inputs` (from the run's `tools.json` at its recording commit); a `tools.json` with no `lean_patch` lists none. — the paths are appended beside `_tool_patches` and `_patch_inputs` rather than inside them, and keyed on every source toolchain rather than the run's own, because a run's C15 to C17 use all three trees; the sets are equal for today's data and recording already requires every input to equal origin master's blob. |

### Reviewed

- none

### Verifications

- V1: Built from the shipped code (6fea878) on claude (Threadripper 3960X, 48 jobs) and the 7950X (Ryzen 9 7950X, 32 jobs): v4.33.0 e32429d57d8552a2 17,426 files, v4.34.1 31e0ef22c703024e 17,672, v4.36.0 7342e29ad5c58556 18,174, equal on both, bin/lean present; the same hashes at f6c4136, 15343cd and 499f435; R12's pins equal the installed manifests.
- V2: v4.33.0 on claude with --cpuset-cpus=0-1 and --jobs 2 (log: jobs: 2) at 223f41f: e32429d57d8552a2, 17,426 files, 88 min.
- V3: v4.33.0 with the work directory on tmpfs (findmnt: tmpfs) at ca36c18: e32429d57d8552a2, 17,426 files.
- V4: v4.33.0 by a temporary account, uid 1001, plain make audit-toolchain with a cold GitHub clone at 223f41f: e32429d57d8552a2, 17,426 files; account removed afterwards.
- V5: Refusals by unit tests (one-byte tree change, mismatched lean_patch hash, v4.33.0 tree with other or no lean_patch_sha256 via _require_v433_tree, non-x86_64 or unreachable daemon); acceptance: _pin_reason accepts the V1 trees (v4.34.1 31e0ef22, v4.36.0 7342e29a).
- V6: render --no-fetch of the real site at 0e6540e and at each later fix: diff -r empty (15 files); fixture tests render R10, R11, R14 and R15 text.
- V7: No pin drops lean_patch; nothing to run.
- V8: Open: no non-AMD build yet; Backlog row 'V8 gates the reproduction promise by hand'; no patched run is published before it.

## V8 result (2026-12-21)

V8 passed. v4.33.0 built from `6fea878` (the build code #33 shipped) on a GitHub-hosted `ubuntu-latest` runner, `INTEL(R) XEON(R) PLATINUM 8573C`, 2 vCPUs, Docker 29.4.2 (`x86_64`), log `jobs: 2`, build step 22:03:08Z to 00:13:21Z: MANIFEST.json sha256 `e32429d57d8552a29139419f5bf37c2dad15a318b2b623e1faec3b405d997abf`, 17,426 files, `bin/lean` present, `lean_patch_sha256` `6f0e225d…`, `source_date_epoch` 1785748881. That equals the V1 result on the Threadripper 3960X and the Ryzen 9 7950X, so the v4.33.0 tree is byte-identical across AMD and Intel hosts and R11's sentence may be published. Runner availability: of 10 runners drawn that day, 9 were AMD EPYC (7763, 9V74) and 1 Intel; the run used an 8-way matrix that stops each non-Intel job at its CPU check.
