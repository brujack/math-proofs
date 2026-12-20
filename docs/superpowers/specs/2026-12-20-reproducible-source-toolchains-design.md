# Byte-Reproducible Source Toolchains — Design

**Date:** 2026-12-20
**Status:** Draft r2 (Step 8 round 1 revisions), for operator review
**Decision record:** ADR-0008 (proof claims are measured, not asserted), determinism piece 1
**Builds on:** `docs/superpowers/specs/2026-12-17-audit-source-toolchain-design.md` (R1 to R18)

## Problem

`make audit-toolchain` builds Lean v4.33.0, v4.34.1 and v4.36.0 and the C12 kernels from pinned source, and each tree's `MANIFEST.json` is pinned by hash in `audits/tools.json`. Two builds of the same pins are not byte-identical, so the manifest pin cannot be reproduced by anyone else, and the audit site has to tell a reader to pin their own manifest hashes. ADR-0008 requires the reproducibility claim to rest on a measured equality.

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
| Clone time | cold `git clone` of lean4 from GitHub: about 28 min on the 7950X, 31 min for the mirror on `claude`; the mirror copied to the 7950X over the LAN in 17 s; a build from the mirror took 8 to 13 min in total |

These experiment hashes prove the method, not the pins: the implementation adds fields to the manifest, so its hashes will differ.

## Design

Scope: linux/amd64 hosts only (operator, 2026-12-20). The reproduction promise, the pins and the site's wording cover linux/amd64; other architectures are refused with a remedy, not offered a different hash.

1. **Platform.** The Dockerfile's `FROM` pins the linux/amd64 manifest digest `ubuntu:26.04@sha256:59ece4bf6b7ecc5850550e13c2703fd252715fa4b0108bddb402651f68274c4c` instead of the multi-architecture index `a8417def…`, and `make audit-toolchain` refuses a host whose `uname -m` is not `x86_64` before cloning, naming the remedy.
2. **Sorted `readDir`, a local patch.** `audits/patches/lean4-readdir-sorted.patch` changes `lean_io_read_dir` in `src/runtime/io.cpp` and `stage0/src/runtime/io.cpp` to collect entry names, sort them bytewise with `std::sort`, then build the array. It is a local patch, not a backport: upstream fixed the same symptom in Lake (`LeanLib.getModuleArray`, leanprover/lean4#17094, for #17020), which none of the pinned versions contains, and Lean's own `libLake.a` is built in stage 1 by the stage0 Lake, which a `src/` change does not reach. `tools.json`'s `builder` gains `lean_patch` (`path`, `sha256`). The host checks the hash, copies the verified bytes into the build's writable `work/rw`, and the container re-checks the hash of that copy, then applies it with `git apply --check` and `git apply` before CMake. The patch is retired once the pinned Lean and its stage0 both contain #17094.
3. **`SOURCE_DATE_EPOCH`.** After the host clone passes its pinned-commit check, the build reads `git log -1 --format=%ct` of the pinned Lean commit, parses it as an integer and passes `-e SOURCE_DATE_EPOCH=<n>` to the build `docker run`.
4. **Manifest provenance.** `MANIFEST.json` gains `lean_patch_sha256` and `source_date_epoch`; the tree check refuses a tree whose patch hash differs from `tools.json`, and the pinned manifest hash covers both values.
5. **Disclosure.** A run's required inputs include the patch file, and the audit site's source-toolchain text names it: the toolchains are "Lean vX built from pinned source plus one local runtime patch", with a link to the patch at the recording commit, its SHA-256, and the sentence on why it is local rather than #17094.
6. **Local mirrors (speed, not proof).** `~/.cache/math-proofs/audit-tools/mirrors/<host>/<path>.git` holds a bare mirror of each pinned URL, every path component a plain name. The build runs `git -C <mirror> cat-file -e <commit>^{commit}` and only if that fails `git -c gc.auto=0 -C <mirror> fetch origin` (no `--prune`, so a pinned commit is never collected); it clones from the mirror, sets `origin` to the pinned URL, and the existing pinned-commit checks run unchanged. Preflight runs `git ls-remote <url>` for every pin, tagged or not, and stops if upstream no longer advertises a ref containing the pinned commit.
7. **Job count.** Unchanged (`make -j<os.cpu_count()>`): measured not to affect output at 48 and 32 jobs; the 2-job case is V2.

The build container fixes the environment that could vary: fixed mounts (`/in`, `/work`, `/driver`) and only the variables `_run_argv` sets, so the host's working directory, `TZ` and `LANG` do not reach it. The container hostname is Docker's random id, which differed in every experiment build, all of which matched.

## Requirements

- **R1.** The Dockerfile's `FROM` is `ubuntu:26.04@sha256:59ece4bf6b7ecc5850550e13c2703fd252715fa4b0108bddb402651f68274c4c` and `tools.json` `builder.image` names the same digest.
- **R2.** `make audit-toolchain` stops before any clone when `uname -m` is not `x86_64`, with `audit-toolchain: linux/amd64 only (this host is <arch>); build on an x86_64 Linux host, not under emulation`.
- **R3.** `audits/patches/lean4-readdir-sorted.patch` changes only `src/runtime/io.cpp` and `stage0/src/runtime/io.cpp`, making `lean_io_read_dir` collect entry names, sort them with `std::sort` and then build the result array.
- **R4.** `tools.json` `builder` carries `lean_patch` with `path` `audits/patches/lean4-readdir-sorted.patch` and `sha256` equal to that file's SHA-256; loading a `tools.json` without it, or whose hash does not match the file, is refused.
- **R5.** The host copies the hash-verified patch bytes into `work/rw`; inside the container the build re-checks that copy's SHA-256 against the pinned value, then runs `git apply --check` and `git apply` on the Lean clone before CMake, and stops with `lean_patch: hash mismatch` or `lean_patch: does not apply` when a step fails.
- **R6.** After the host clone's pinned-commit check, the build passes `-e SOURCE_DATE_EPOCH=<n>` to the build `docker run`, `<n>` being `git log -1 --format=%ct` of the pinned Lean commit parsed as an integer.
- **R7.** `MANIFEST.json` records `lean_patch_sha256` and an integer `source_date_epoch`; the tree check refuses a tree whose `lean_patch_sha256` differs from `tools.json`'s or whose `source_date_epoch` is missing or not an integer.
- **R8.** A run's required inputs include `audits/patches/lean4-readdir-sorted.patch`, and the audit site's source-toolchain text says each tree is Lean built from pinned source plus one local runtime patch, links the patch at the recording commit with its SHA-256, and says: "Upstream fixed the same issue in Lake (leanprover/lean4#17094), which the pinned versions predate; Lean's own `libLake.a` is built by the stage0 Lake, so the sort is applied in the runtime instead."
- **R9.** Every input is cloned from a bare mirror at `~/.cache/math-proofs/audit-tools/mirrors/<host>/<path>.git` (each component a plain name, else refused), created with `git clone --mirror <url>` when absent and fetched with `git -c gc.auto=0 fetch origin`, without `--prune`, only when `git cat-file -e <commit>^{commit}` fails; the clone's `origin` is set to the pinned URL before the existing pinned-commit checks.
- **R10.** Preflight runs `git ls-remote <url>` for every pin and stops with `<name>: upstream no longer advertises <commit>` when no advertised ref's history contains the pinned commit.
- **R11.** `tools.json` pins v4.34.1's and v4.36.0's `manifest_sha256` to the hashes of trees built by this implementation (V1).
- **R12.** The audit site's pin sentence says a toolchain built from these pins on a linux/amd64 host must reproduce them and that a mismatch is a reproducibility failure; it no longer tells the reader to pin their own manifest hashes.

- **V1.** Each of v4.33.0, v4.34.1 and v4.36.0, built by this implementation on `claude` and on the 7950X, gives an equal `MANIFEST.json` hash on both; only then are R11's pins set, from those builds.
- **V2.** A build of v4.33.0 limited to 2 CPUs (`--cpuset-cpus=0-1`, `make -j2`) gives the same `MANIFEST.json` hash as V1.
- **V3.** A build of v4.33.0 with the work directory on tmpfs gives the same `MANIFEST.json` hash as V1 (a filesystem whose directory order follows creation order).
- **V4.** A build run with a different `--user` uid gives the same `MANIFEST.json` hash as V1.
- **V5.** Each is refused, while V1's builds are accepted: a tree with one byte of one file changed; a `tools.json` whose patch hash does not match the file; a correct `tools.json` with a tree whose manifest records a different `lean_patch_sha256`; a host with `uname -m` other than `x86_64` (the gate can reject).
- **V6.** A rebuild with the mirrors present spends under 60 s cloning, and every clone is at its pinned HEAD with the mirror as its source, with the clone phase's start and end times recorded.

- **N1.** No change to what C15 to C17 check or record beyond the input list (R8).
- **N2.** No toolchain version or Mathlib bump.
- **N3.** No network access during the build step and no host package installation (source-toolchain spec N2, N5).
- **N4.** No support for architectures other than linux/amd64.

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

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.
