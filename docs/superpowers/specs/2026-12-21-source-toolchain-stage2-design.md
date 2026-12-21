# v4.36.0 Source Toolchain Builds Stage2, Checked Against the Release — Design

**Date:** 2026-12-21
**Status:** Draft
**Decision record:** ADR-0008 (proof claims are measured, not asserted)
**Builds on:** `docs/superpowers/specs/2026-12-20-reproducible-source-toolchains-design.md` (R1 to R20) and `docs/superpowers/specs/2026-12-17-audit-source-toolchain-design.md`

## Problem

The Euclid audit (V3 of spec 2026-12-20-euclid-audit-and-project-site) failed C16 on workstation at math-proofs `be84c1f`, run `20261221T203641Z`:

```
audit: euclid: C16: exports/solution/Euclid.ndjson: source-built export differs from release export (82da923c… vs e299a25f…)
```

The source-built v4.36.0 tree is not the artifact Lean released. `make audit-toolchain` installs Lean's stage1, whose `Init` library is compiled by the stage0 bootstrap compiler. Lean's v4.36.0 release is stage2: upstream's `build-template.yml` at `611c117` packs `build/$TARGET_STAGE`, and `ci.yml` sets `target-stage` to 2 for stamped release builds ("Shipped (stamped) release builds use stage2."). C16 caught the difference, as designed.

This spec fixes v4.36.0 only (operator, 2026-12-21). v4.34.1 and v4.33.0 need different fixes, which are two follow-ups (Measurements; Backlog).

## Measurements (2026-12-21 UTC, workstation, Ryzen 9 7950X)

The fresh builds below are throwaway: lean4 at the pinned commit from the builder's mirror, `audits/patches/lean4-readdir-sorted.patch` applied, `cmake --preset release -B build/release -DCMAKE_C_COMPILER=gcc -DCMAKE_CXX_COMPILER=g++`, `make -C build/release -j32` then `make -C build/release -j32 stage2`. Each ran in the pinned builder image `math-proofs-audit-toolchain:31e995edb5b9` with network (the real builder runs offline). None is in the audit-tools cache. Release toolchains are elan's `~/.elan/toolchains/leanprover--lean4---<v>`; v4.33.0's was installed for this measurement.

| What                                                         | Population measured                                                                                          | Result                                                                                                                                                                                                                                                                                                                                                                    |
| ------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Export difference                                            | Euclid solution export, release against source tree, run `20261221T203641Z`                                  | Only `Init` declarations differ, all private match splitters and their equations: `_private.Init.Data.List.Basic.0.List.zipWith.match_1.splitter` in the release against `_private.Init.Data.List.Zip.0.…` in the source export, and five `Lean.Grind.CommRing` splitters in `Init.Grind.Ring.CommSolver` against `CommSemiringAdapter`; 3,728 against 3,732 declarations |
| Plain recompile of `Init/Data/List/Basic.lean`               | the v4.36.0 release's `src/lean`, compiled with the release `bin/lean` and with the pinned tree's `bin/lean` | both outputs byte-identical to the shipped release olean (1,662,808 bytes, one `splitter` string); the pinned tree ships 1,460,032 bytes and none                                                                                                                                                                                                                         |
| Olean parity, all `lib/lean/**/*.olean`, against the release | pinned tree (stage1), a fresh stage1 and a fresh stage2, per toolchain                                       | v4.36.0: 0, 0 and 2,590 of 2,591 identical (`Init` 0, 0 and 667 of 667). v4.34.1: 0, 0 and 2,498 of 2,520 (`Init` 632 of 648 for stage2). v4.33.0: 0, 0 and 2,206 of 2,485 (`Init` 578 of 630 for stage2). No toolchain had a file on one side only                                                                                                                       |
| v4.36.0 stage2 differences                                   | the one differing olean                                                                                      | `Leanc.olean`, 250,592 bytes in the release against 250,624: the C compiler driver, which embeds the build's compiler configuration (gcc here, clang upstream)                                                                                                                                                                                                            |
| v4.34.1 stage2 differences                                   | the 22 differing oleans                                                                                      | `Leanc.olean`, and 21 files where the release contains the string `parseQuotWithCurrentStage` and stage2 does not                                                                                                                                                                                                                                                         |
| v4.33.0 stage2 differences                                   | the 279 differing oleans                                                                                     | 21 files differ in `parseQuotWithCurrentStage` as in v4.34.1; 258 differ for reasons not yet characterised                                                                                                                                                                                                                                                                |
| Stage choice in upstream CI                                  | `build-template.yml` at each pinned commit                                                                   | v4.36.0 packs stage2 for stamped releases; v4.34.1 packs stage2 only when `src/stdlib_flags.h` differs from `stage0/src/stdlib_flags.h`, and at v4.33.0, v4.34.1 and v4.36.0 the two files are equal                                                                                                                                                                      |
| Stage2 build time                                            | v4.36.0, 32 jobs                                                                                             | about 14 minutes for stage0 through stage2                                                                                                                                                                                                                                                                                                                                |

What these show for this spec: v4.36.0 stage2 reproduces the release except for `Leanc.olean`, which no proof imports. What they leave open: v4.34.1 and v4.33.0 match neither stage. By their own CI rule they shipped stage1, yet a fresh stage1 matches 0 oleans and stage2 comes closest. One unmeasured hypothesis: upstream's stage0 at release time was effectively that commit's compiler, so the release's stage1 equals our stage2 apart from the `parseQuotWithCurrentStage` marker. Those are the follow-ups.

Not measured: an export from the v4.36.0 stage2 tree. Rebuilding `leanexport`'s environment outside the audit sandbox failed three ways (no Mathlib on the path, no `lean` on `PATH`, a `decodeNameLit` panic even for `leanexport Init -- Quot` with the release binary), so the evidence that stage2 fixes C16 is olean identity at the pinned commit, not an export hash. C16 on the rebuilt tree is that measurement (V2).

## Design

### 1. A per-toolchain build stage

Each source entry in `audits/tools.json` gets a `stage` key, `1` or `2`. v4.36.0 is `2`; v4.34.1 and v4.33.0 stay `1`, so their trees and pins do not change. `audit_toolchain_inner.build_lean` builds `make -C build/release -jN stage<stage>`, then the job's `targets` with `make -C build/release/stage<stage> -jN <targets>`, then `make -C build/release/stage<stage> install`. For stage 2 this is upstream's release recipe with `TARGET_STAGE=stage2`. For stage 1 the commands differ from today's: today's top-level `make -C build/release -jN` builds stage1 by default, and today's top-level `install` runs `make -C stage1 install`. The stage1 tree is therefore expected to be byte-identical to today's tree, and V3 checks that rather than assuming it. Everything else is unchanged: `cmake --preset release`, gcc and g++, `-DCMAKE_INSTALL_PREFIX`, the `readDir` patch, `SOURCE_DATE_EPOCH`, no network, and the pinned image. The top-level `CMakeLists.txt` passes the same command-line cache arguments (`${CL_ARGS}`) to stage1 and stage2, so `CMAKE_INSTALL_PREFIX` reaches stage2; `find_root`'s existing check that the prefix holds `bin/lean` refuses a tree where it did not.

### 2. Release parity, checked on the host after a stage-2 build

After the container build of a toolchain whose source entry has `parity_allow`, and before the tree is published to the cache, `audit_toolchain_cli` compares every `lib/lean/**/*.olean` under the built tree's root with the same relative path under the host's release toolchain, `~/.elan/toolchains/<elan_name(toolchain)>/lib/lean`, byte for byte. It runs on the host because the build container has no release toolchain and no network.

The tree is refused, with nothing published, when:

- a path differs and is not on the allow-list;
- an olean exists on one side only;
- a path on the allow-list is identical, or absent from either side;
- the release `lib/lean` directory is missing.

`parity_allow` is a list of exact relative paths under `lib/lean`, with no globs, on v4.36.0's source entry only: `["Leanc.olean"]`. A source entry with `stage` 2 must carry it, and an entry with `stage` 1 must not. A stage-1 tree is not compared, and its `MANIFEST.json` is unchanged: the absence of `release_parity` means not compared, and the stage-1 pins stay valid. Only `.olean` files are compared: they are what the exporter, `leanchecker` and the kernels read, while binaries legitimately differ by compiler.

A refusal names the first differing path, its two sizes and its two SHA-256 prefixes, and the remedy. If the difference is expected, add the path to `parity_allow` by PR; otherwise the build does not reproduce the release.

### 3. Pins, the second machine and existing records

Only the v4.36.0 tree is rebuilt. Its `manifest_sha256` in `audits/tools.json` changes; v4.33.0's and v4.34.1's trees and pins do not, so v4.36.0's `v4330_manifest_sha256` is unchanged. V8 of spec 2026-12-20 is repeated for v4.36.0: the same pins built on `claude` and workstation must give byte-identical trees. Recorded Beal runs are unchanged, since each describes the trees it ran on. Beal's C17 re-checks with the v4.36.0 comparator tree, so Beal gets one fresh, unrecorded run on the new tree. Euclid's V3 then runs on both machines.

## Rejected

- **Normalise C16's comparison to ignore realized `_private` constants.** It weakens a check that found a real difference, and it would hide the next one.
- **Stage2 for all three toolchains.** The operator's first choice, narrowed once measured: v4.34.1 and v4.33.0 do not match their releases at stage2 (22 and 279 differing oleans), so stage2 there would ship trees the parity check must refuse or wave through.
- **No parity check; rely on C16.** C16 runs only at v4.35.0 and later, and only after an audit has begun. This defect would have been refused at build time.

## Requirements

- **R1.** Every source entry in `audits/tools.json` carries `stage`: `2` for `leanprover/lean4:v4.36.0`, `1` for `leanprover/lean4:v4.34.1` and `leanprover/lean4:v4.33.0`; `audit_toolchain.py` refuses a source entry whose `stage` is missing or is not the integer `1` or `2`.
- **R2.** `scripts/audit_toolchain_inner.py`'s `build_lean` runs, in order, `cmake --preset release -B build/release -DCMAKE_INSTALL_PREFIX=<prefix> -DCMAKE_C_COMPILER=gcc -DCMAKE_CXX_COMPILER=g++`, `make -C build/release -j<jobs> stage<stage>`, then `make -C build/release/stage<stage> -j<jobs> <targets>` when the job has targets, then `make -C build/release/stage<stage> install`, with `<stage>` the job's `stage`.
- **R3.** `leanprover/lean4:v4.36.0`'s source entry carries `parity_allow: ["Leanc.olean"]`; `audit_toolchain.py` refuses a stage-2 entry without `parity_allow`, a stage-1 entry with it, and a `parity_allow` that is not a list or holds a path that is absolute, contains `..`, contains `*`, `?` or `[`, or does not end in `.olean`.
- **R4.** After the container build of a stage-2 toolchain and before publishing to the cache, `audit_toolchain_cli` compares every `.olean` under `<tree root>/lib/lean` with the same relative path under `~/.elan/toolchains/<elan_name(toolchain)>/lib/lean` by bytes, and refuses the tree when a path differs and is not in `parity_allow`, when an `.olean` exists on one side only, when a `parity_allow` path is identical or absent from either side, or when the release `lib/lean` directory does not exist.
- **R5.** A parity refusal prints `audit-toolchain: <toolchain>: release parity: <path> differs (<size> bytes <sha256 first 12> vs release <size> bytes <sha256 first 12>); if expected, add it to parity_allow in audits/tools.json by PR`, or for a one-sided file `audit-toolchain: <toolchain>: release parity: <path> only in <tree|release>`, or `audit-toolchain: <toolchain>: release parity: no release toolchain at <path>; install it with elan`, and exits non-zero with nothing published under the cache root.
- **R6.** A stage-2 tree's `MANIFEST.json` carries `release_parity`, an object with `compared` (count of `.olean` paths), `identical` (count) and `allowed` (sorted list of allowed paths that differed); a stage-1 tree's `MANIFEST.json` has no `release_parity` key; the tree check refuses a stage-2 manifest without the key and a stage-1 manifest with it.
- **R7.** `audits/tools.json`'s `leanprover/lean4:v4.36.0` `manifest_sha256` is the SHA-256 of the stage-2 tree's `MANIFEST.json`, and the v4.33.0 and v4.34.1 pins are unchanged.
- **V1.** V8 of spec 2026-12-20 repeated for v4.36.0: the stage-2 tree built from the same pins on `claude` (Threadripper 3960X) and on workstation (Ryzen 9 7950X) has equal `MANIFEST.json` SHA-256, and both builds pass R4.
- **V2.** Euclid audit on the rebuilt tree, on `claude` and on workstation at one tool commit: C16 passes with the source and release solution exports byte-identical, and all 17 checks pass.
- **V3.** v4.33.0 and v4.34.1 rebuilt with the stage-1 commands of R2 give `MANIFEST.json` files byte-identical to today's pinned trees', so their `manifest_sha256` and v4.36.0's `v4330_manifest_sha256` hold.
- **V4.** One unrecorded Beal run on the rebuilt v4.36.0 tree passes all 17 checks with the four reference export hashes `069d854b…`, `b9e4094e…`, `cc06f4cb…` and `5f1e6f05…`.
- **V5.** A positive control for R4: a v4.36.0 build at `stage` 1 with `parity_allow` set, in a throwaway checkout, is refused by the parity check naming an `Init` olean.
- **N1.** No change to C16's comparison or to any audit check's pass condition.
- **N2.** Recorded audit runs under `docs/audits/` are not edited or re-recorded by this change.
- **N3.** No network access during the container build and no new host package installation.
- **N4.** No glob or pattern matching in `parity_allow`; every allowed path is listed exactly.
- **N5.** v4.33.0's and v4.34.1's trees, manifests and pins do not change; their `audits/tools.json` entries change only by the added `stage: 1` key.
