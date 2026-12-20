# Byte-Reproducible Source Toolchains — Design

**Date:** 2026-12-20
**Status:** Draft, for operator review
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

1. **Sorted `readDir`.** A patch `audits/patches/lean4-readdir-sorted.patch` changes `lean_io_read_dir` in `src/runtime/io.cpp` and `stage0/src/runtime/io.cpp` to collect the directory's names, sort them bytewise, then build the array. `audits/tools.json`'s `builder` gains `lean_patch` with `path` and `sha256`; the build checks the hash, applies the patch with `git apply --check` then `git apply` inside the container before CMake, and stops if either fails. It is removed when a pinned Lean contains #17094 and a sorted stage0.
2. **`SOURCE_DATE_EPOCH`.** The build `docker run` passes `-e SOURCE_DATE_EPOCH=<n>`, where `<n>` is `git log -1 --format=%ct <pinned Lean commit>` read from the host clone.
3. **Manifest provenance.** `MANIFEST.json` gains `lean_patch_sha256` and `source_date_epoch`; the tree check refuses a tree whose patch hash differs from `tools.json`, and the pinned manifest hash covers both values.
4. **Local mirrors.** `~/.cache/math-proofs/audit-tools/mirrors/<host>/<path>.git` holds a bare mirror of each pinned URL. Before a clone the build runs `git -C <mirror> cat-file -e <commit>^{commit}` and, only if that fails, `git -C <mirror> fetch --prune origin`; it clones from the mirror, sets `origin` to the pinned URL, and the existing pinned-commit checks run unchanged. A missing mirror is created with `git clone --mirror`.
5. **Job count.** Unchanged (`make -j<os.cpu_count()>`): measured not to affect the output.

The build container already fixes the environment that could vary: its mounts are fixed paths (`/in`, `/work`, `/driver`), and it receives only the variables `_run_argv` sets, so the host's working directory, `TZ` and `LANG` do not reach it. The container hostname is Docker's random container id, which differed in every experiment build, all of which matched.

## Requirements

- **R1.** `audits/patches/lean4-readdir-sorted.patch` exists and changes only `src/runtime/io.cpp` and `stage0/src/runtime/io.cpp`, making `lean_io_read_dir` collect entry names, sort them with `std::sort` and then build the result array.
- **R2.** `audits/tools.json` `builder` carries `lean_patch` with `path` `audits/patches/lean4-readdir-sorted.patch` and `sha256` equal to that file's SHA-256; loading a `tools.json` without it, or with a hash that does not match the file, is refused.
- **R3.** The build applies the patch inside the container to the Lean clone before CMake with `git apply --check` then `git apply`, and stops with `lean_patch: does not apply` when either fails.
- **R4.** The build `docker run` passes `-e SOURCE_DATE_EPOCH=<n>`, `<n>` being `git log -1 --format=%ct` of the toolchain's pinned Lean commit in the host clone.
- **R5.** `MANIFEST.json` records `lean_patch_sha256` and `source_date_epoch` (an integer), and the tree check refuses a tree whose `lean_patch_sha256` differs from the current `tools.json` patch hash or whose `source_date_epoch` is missing or not an integer; the pinned `manifest_sha256` covers the recorded values.
- **R6.** Every input is cloned from a bare mirror at `~/.cache/math-proofs/audit-tools/mirrors/<host>/<path>.git`, created with `git clone --mirror <url>` when absent and fetched only when `git cat-file -e <commit>^{commit}` fails; the clone's `origin` is set to the pinned URL before the existing pinned-commit checks.
- **R7.** `audits/tools.json` pins v4.34.1's and v4.36.0's `manifest_sha256` to the hashes of trees built by this implementation (V1).
- **R8.** The audit site's pin sentence no longer tells the reader to pin their own manifest hashes: it says a toolchain built from these pins must reproduce them and that a mismatch is a reproducibility failure.

- **V1.** Each of v4.33.0, v4.34.1 and v4.36.0, built by this implementation on `claude` and on the 7950X, gives an equal `MANIFEST.json` hash on both; only then are R7's pins set, from those builds.
- **V2.** A build run with a different `--user` uid gives the same `MANIFEST.json` hash as V1 (the one environment input the container takes from the host).
- **V3.** A tree with one byte of one file changed, and a `tools.json` whose patch hash is altered, are each refused by the tree check or the loader (the gate can reject).
- **V4.** A rebuild with the mirrors present spends under 60 s cloning, with the clone phase's start and end times recorded.

- **N1.** No change to what C15 to C17 check or record.
- **N2.** No toolchain version or Mathlib bump.
- **N3.** No network access during the build step, and no host package installation (source-toolchain spec N2, N5).
