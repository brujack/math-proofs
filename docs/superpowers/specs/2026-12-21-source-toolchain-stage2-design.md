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
| v4.36.0 stage2, every Lean artifact type | `lib/lean/**/*.{olean,olean.private,olean.server,ilean,ir,sig}` against the release | `.olean` 2,590 of 2,591, `.olean.private` 2,588 of 2,588, `.olean.server` 2,588 of 2,588, `.ilean` 2,590 of 2,591, `.ir` 2,588 of 2,588, `.sig` 2,588 of 2,588; the two differences are `Leanc.olean` and `Leanc.ilean` (4,662 bytes each side); no file on one side only. v4.36.0 Init modules are split (`module`), so private declarations live in `.olean.private`: the pinned stage1 tree keeps its one `splitter` in `Init/Data/List/Basic.olean.private` (898,728 bytes), the release in `.olean` |
| v4.34.1 and v4.33.0 stage2, the same types | as above | v4.34.1: `.olean.private` 2,496 of 2,518, `.olean.server` 2,497 of 2,518, `.ir` 2,517 of 2,518, `.ilean` 2,518 of 2,520; v4.33.0: `.olean.private` 2,460 of 2,483, `.olean.server` 2,462 of 2,483, `.ir` 2,482 of 2,483, `.ilean` 2,483 of 2,485 |
| Release `lib/lean` digest | SHA-256 of the sorted `"<sha256>  <relative path>\n"` lines over the six artifact types in elan's v4.36.0 `lib/lean`, on `claude` and on workstation | 15,534 files and `dd99754c56e33dc1502ab428ac06ccd7e2e9b4e29b4a8ff1cd769b4d8eee5562` on both machines |
| Other files in `lib/lean` | file extensions in elan's v4.36.0 `lib/lean` | the six artifact types plus 15 `.a` and 5 `.so` native libraries |
| Stage choice in upstream CI                                  | `build-template.yml` at each pinned commit                                                                   | v4.36.0 packs stage2 for stamped releases; v4.34.1 packs stage2 only when `src/stdlib_flags.h` differs from `stage0/src/stdlib_flags.h`, and at v4.33.0, v4.34.1 and v4.36.0 the two files are equal                                                                                                                                                                      |
| Stage2 build time                                            | v4.36.0, 32 jobs                                                                                             | about 14 minutes for stage0 through stage2                                                                                                                                                                                                                                                                                                                                |

What these show for this spec: v4.36.0 stage2 reproduces the release in every Lean artifact file except `Leanc.olean` and `Leanc.ilean`, the C compiler driver's, which no proof imports. What they leave open: v4.34.1 and v4.33.0 match neither stage. By their own CI rule they shipped stage1, yet a fresh stage1 matches 0 oleans and stage2 comes closest. One unmeasured hypothesis: upstream's stage0 at release time was effectively that commit's compiler, so the release's stage1 equals our stage2 apart from the `parseQuotWithCurrentStage` marker. Those are the follow-ups.

Not measured: an export from the v4.36.0 stage2 tree. Rebuilding `leanexport`'s environment outside the audit sandbox failed three ways (no Mathlib on the path, no `lean` on `PATH`, a `decodeNameLit` panic even for `leanexport Init -- Quot` with the release binary), so the evidence that stage2 fixes C16 is olean identity at the pinned commit, not an export hash. C16 on the rebuilt tree is that measurement (V2).

## Design

### 1. A per-toolchain build stage

Each source entry in `audits/tools.json` gets a `stage` key, `1` or `2`. v4.36.0 is `2`; v4.34.1 and v4.33.0 stay `1`. For stage 1, `audit_toolchain_inner.build_lean` runs exactly today's commands, unchanged: `make -C build/release -jN`, then `make -C build/release/stage1 -jN <targets>`, then `make -C build/release install`. So the stage-1 trees and their pins do not change. For stage 2 it runs upstream's release recipe with `TARGET_STAGE=stage2`: `make -C build/release -jN stage2`, then `make -C build/release/stage2 -jN <targets>`, then `make -C build/release/stage2 install`. Everything else is unchanged: `cmake --preset release`, gcc and g++, `-DCMAKE_INSTALL_PREFIX`, the `readDir` patch, `SOURCE_DATE_EPOCH`, no network, and the pinned image. The top-level `CMakeLists.txt` passes the same command-line cache arguments (`${CL_ARGS}`) to stage1 and stage2, so `CMAKE_INSTALL_PREFIX` reaches stage2; `find_root`'s existing check that the prefix holds `bin/lean` refuses a tree where it did not.

### 2. Release parity, for stage-2 toolchains

A stage-2 source entry carries two more keys:

- `release_lib_sha256`: the SHA-256 of the release toolchain's `lib/lean` artifact listing. The listing is the sorted lines `"<file sha256>  <path relative to lib/lean>\n"` over every file ending in `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir` or `.sig`. For v4.36.0 the value is `dd99754c56e33dc1502ab428ac06ccd7e2e9b4e29b4a8ff1cd769b4d8eee5562`, measured equal on `claude` and workstation.
- `parity_allow`: exact relative paths under `lib/lean` that may differ, with no globs. For v4.36.0 the value is `["Leanc.ilean", "Leanc.olean"]`.

The release toolchain is `<elan dir>/toolchains/<elan_name(toolchain)>`, where the elan directory is `--elan-dir` (default `~/.elan`), as in `audit_external`.

**Preflight, before any clone or build.** `audit_toolchain.preflight` refuses a stage-2 toolchain in three cases:
- the release `lib/lean` is missing, with the refusal naming `elan toolchain install <toolchain>`;
- its listing's SHA-256 differs from `release_lib_sha256`;
- a `parity_allow` path is absent from it.

A missing or unverifiable trust root therefore costs seconds, not a 14-minute build, and the release copy the comparison trusts is the pinned one.

**Comparison, after the container build and before the tree is published.** `audit_toolchain_cli` compares every file under the built tree's `lib/lean` with the same relative path under the release `lib/lean`. It refuses the tree, with nothing published, in these cases:
- a file with one of the six artifact extensions differs and is not in `parity_allow`;
- an artifact file exists on one side only;
- a `parity_allow` path is identical;
- the built `lib/lean` holds a file that is neither an artifact type nor `.a` or `.so`.

Native `.a` and `.so` libraries are excluded by name: they are compiled code, and they differ by C compiler. The stage-2 tree's `MANIFEST.json` records the result under `release_parity`: files compared, identical, and the allowed paths that differed. A stage-1 tree is not compared, and its `MANIFEST.json` is unchanged.

A refusal names the first offending path, its two sizes and SHA-256 prefixes, and the remedy. If the difference is expected, add the path to `parity_allow` by PR; otherwise the build does not reproduce the release.

### 3. Rollout without touching the live trees first

The stage-2 v4.36.0 tree is first built with the real, offline builder into a scratch cache root (`audit_toolchain_cli.py build --cache-root <scratch>`), on workstation and on `claude`. The two manifests must be byte-identical, which is V8 of spec 2026-12-20 for v4.36.0. Only then is it built into the default cache root, and `audits/tools.json`'s v4.36.0 `manifest_sha256` changes. v4.36.0's `v4330_manifest_sha256` is unchanged, because the v4.33.0 tree is unchanged. Recorded Beal runs are unchanged, since each describes the trees it ran on. Beal's C17 re-checks with the v4.36.0 comparator tree, so Beal gets one fresh, unrecorded run on the new tree, and Euclid's V3 then runs on both machines.

## Rejected

- **Normalise C16's comparison to ignore realized `_private` constants.** It weakens a check that found a real difference, and it would hide the next one.
- **Stage2 for all three toolchains.** The operator's first choice, narrowed once measured: v4.34.1 and v4.33.0 do not match their releases at stage2 (22 and 279 differing `.olean` files, and differences in every other artifact type), so stage2 there would ship trees the parity check must refuse or wave through.
- **No parity check; rely on C16 and the manifest pin.** For v4.36.0, C16 compares only the exports an audit touches, and the pin freezes whatever was built; neither says the tree is the release. Parity compares the whole library against the pinned release at the one moment a pin is made (operator, 2026-12-21: the release is the gold standard).
- **Compare `.olean` only.** v4.36.0 splits modules, and the C16 difference sat in `.olean.private`; an `.olean`-only check would pass a difference confined to the private or server parts.

## Requirements

- **R1.** Every source entry in `audits/tools.json` carries `stage`: `2` for `leanprover/lean4:v4.36.0`, `1` for `leanprover/lean4:v4.34.1` and `leanprover/lean4:v4.33.0`; `audit_toolchain.py` refuses a source entry whose `stage` is missing or is not the integer `1` or `2`.
- **R2.** For a stage-2 job, `scripts/audit_toolchain_inner.py`'s `build_lean` runs `cmake --preset release -B build/release -DCMAKE_INSTALL_PREFIX=<prefix> -DCMAKE_C_COMPILER=gcc -DCMAKE_CXX_COMPILER=g++`, `make -C build/release -j<jobs> stage2`, then `make -C build/release/stage2 -j<jobs> <targets>` when the job has targets, then `make -C build/release/stage2 install`; for a stage-1 job it runs today's commands unchanged (`make -C build/release -j<jobs>`, `make -C build/release/stage1 -j<jobs> <targets>`, `make -C build/release install`).
- **R3.** `leanprover/lean4:v4.36.0`'s source entry carries `release_lib_sha256: "dd99754c56e33dc1502ab428ac06ccd7e2e9b4e29b4a8ff1cd769b4d8eee5562"` and `parity_allow: ["Leanc.ilean", "Leanc.olean"]`; `audit_toolchain.py` refuses a stage-2 entry missing either key, a stage-1 entry carrying either, a `release_lib_sha256` that is not 64 lowercase hex, and a `parity_allow` that is not a list or holds a path that is absolute, contains `..`, contains `*`, `?` or `[`, or does not end in `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir` or `.sig`.
- **R4.** `audit_toolchain.preflight`, before any clone or build of a stage-2 toolchain, refuses when `<elan dir>/toolchains/<elan_name(toolchain)>/lib/lean` does not exist, printing `audit-toolchain: <toolchain>: release parity: no release toolchain at <path>; install it with: elan toolchain install <toolchain>`; when the SHA-256 of its listing (sorted `"<sha256>  <relative path>\n"` lines over files ending in `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, `.sig`) differs from `release_lib_sha256`, printing `audit-toolchain: <toolchain>: release parity: release lib/lean digest <got> does not match the pinned <want>`; or when a `parity_allow` path is absent from it; the elan directory is `--elan-dir`, default `~/.elan`.
- **R5.** After the container build of a stage-2 toolchain and before publishing to the cache, `audit_toolchain_cli` compares every file under `<tree root>/lib/lean` with the same relative path under the release `lib/lean`, and refuses the tree when an artifact file (the six extensions of R4) differs and is not in `parity_allow`, exists on one side only, or is in `parity_allow` and identical, or when the built `lib/lean` holds a file whose name ends in none of the six extensions nor `.a` nor `.so`; the refusal prints `audit-toolchain: <toolchain>: release parity: <path> differs (<size> bytes <sha256 first 12> vs release <size> bytes <sha256 first 12>); if expected, add it to parity_allow in audits/tools.json by PR`, `audit-toolchain: <toolchain>: release parity: <path> only in <tree|release>` or `audit-toolchain: <toolchain>: release parity: <path>: unexpected file type`, and exits non-zero with nothing published under the cache root.
- **R6.** A stage-2 tree's `MANIFEST.json` carries `release_parity`, an object with `compared` (count of artifact files), `identical` (count) and `allowed` (sorted list of allowed paths that differed); a stage-1 tree's `MANIFEST.json` has no `release_parity` key; the tree check refuses a stage-2 manifest without the key and a stage-1 manifest with it.
- **R7.** `audits/tools.json`'s `leanprover/lean4:v4.36.0` `manifest_sha256` is the SHA-256 of the stage-2 tree's `MANIFEST.json`; v4.34.1's `manifest_sha256` and v4.36.0's `v4330_manifest_sha256` are unchanged.
- **V1.** The real offline builder builds the v4.36.0 stage-2 tree into a scratch cache root (`audit_toolchain_cli.py build --cache-root <scratch>`) on workstation (Ryzen 9 7950X) and on `claude` (Threadripper 3960X): both pass R5 with `compared` 15,534, `identical` 15,532 and `allowed` `["Leanc.ilean", "Leanc.olean"]`, both trees hold `bin/leanchecker-paranoid`, `bin/nanoda` and `bin/con-ron`, and the two `MANIFEST.json` files are byte-identical.
- **V2.** Euclid audit on the rebuilt tree, on `claude` and on workstation at one tool commit: C16 passes with the source and release solution exports byte-identical, and all 17 checks pass.
- **V3.** One unrecorded Beal run on the rebuilt v4.36.0 tree passes all 17 checks with the four reference export hashes `069d854b…`, `b9e4094e…`, `cc06f4cb…` and `5f1e6f05…`.
- **V4.** Positive control for R5: the comparison applied to today's pinned stage-1 v4.36.0 tree (no rebuild) refuses it, naming a path under `Init/`.
- **N1.** No change to C16's comparison or to any audit check's pass condition.
- **N2.** Recorded audit runs under `docs/audits/` are not edited or re-recorded by this change.
- **N3.** No network access during the container build and no new host package installation.
- **N4.** No glob or pattern matching in `parity_allow`; every allowed path is listed exactly.
- **N5.** v4.33.0's and v4.34.1's build commands, trees, manifests and pins do not change; their `audits/tools.json` entries change only by the added `stage: 1` key.

## Multi-Lens Review

Reviewed at commit: `ad6098c` (round 1)

### Goal-Fit

Finding: The stage-2 fix (R1, R2) is right-sized and aimed at the real cause; premise verified (builder installs stage1 via the top-level install, `make -C stage1 install`; cached tree 0 of 2,591 `.olean` identical to the release). For v4.36.0 alone the parity gate overlaps C16 and the manifest pin, and changes a decision only at the build that makes a new pin; `release_parity`'s counts are recorded but not read. V5 contradicted R3 and R4. Suggested report-only parity on stage-1 entries, where it would inform the follow-ups.
Assumption: the real offline builder builds stage2 and its targets (`leanchecker-paranoid`, `nanoda`, `con-ron`); the measurement used `make stage2` with network and no targets. Settled by a throwaway offline build with v4.36.0 at `stage: 2`.
Disposition: Addressed in round 2: V1 is now the real offline builder into a scratch cache root, checking the three kernel binaries; V5 replaced by V4 (no rebuild); the gate's case rewritten under Rejected (C16 compares only touched exports; the pin freezes whatever was built). Report-only parity on stage-1 not adopted: it would change the stage-1 manifests and pins (N5), and the follow-ups measure it themselves. Operator disposition: 

### Ergonomics

Finding: A missing release toolchain was only refused after the 14-minute build; `~/.elan` was hardcoded where `audit_external` uses an `--elan-dir`; V5 could not run; V3 rebuilt the live stage-1 trees in place, so a failed V3 would break every audit on that machine.
Assumption: byte-identical `Init` oleans suffice for C16's source export to equal the release export; settled only by V2.
Disposition: Addressed in round 2: release presence, digest and allow-list paths checked in preflight before any clone or build, with the `elan toolchain install` command in the refusal; `--elan-dir` with default `~/.elan`; stage-1 commands kept verbatim, so V3 (stage-1 rebuild) is removed; rollout builds into a scratch cache root first. Operator disposition: 

### Risk

Finding: Load-bearing: R4 compared only `*.olean`, but v4.36.0 modules are split and the C16 difference sat in `.olean.private`; the check would pass a difference confined to `.olean.private` or `.olean.server`. V5 unreachable. R2 against N5: new stage-1 commands could change trees N5 forbids changing. The trust root (`~/.elan`) was unpinned. v4.33.0 has no `manifest_sha256`.
Assumption: a v4.36.0 stage2 build matches the release in `.olean.private` and `.olean.server`, not only `.olean`. Measured after the review (Measurements): `.olean.private` 2,588 of 2,588, `.olean.server` 2,588 of 2,588, `.ir` 2,588 of 2,588, `.sig` 2,588 of 2,588, `.ilean` 2,590 of 2,591 (`Leanc.ilean`).
Disposition: Addressed in round 2: parity covers six artifact types, refuses unknown file types and excludes only `.a`/`.so`; allow-list `["Leanc.ilean", "Leanc.olean"]`; `release_lib_sha256` pins the release listing (equal on both machines); stage-1 commands verbatim; v4.33.0 pin wording fixed (R7, N5). Operator disposition: 

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.
