# v4.36.0 Source Toolchain Builds Stage2, Checked Against the Release — Design

**Date:** 2026-12-21
**Status:** Approved
- **Approved:** 2026-12-21, operator: "spec approved"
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

- `release_lib_sha256`: the SHA-256 of the release toolchain's `lib/lean` artifact listing. The listing has one line `"<file sha256 lowercase hex>  <path>\n"` per file whose name ends in `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir` or `.sig`. `<path>` is relative to `lib/lean`, uses `/` separators and has no `./` prefix. The lines are ordered by `<path>` compared as UTF-8 bytes, which is not the order of the whole lines and not a locale's. Every line, the last included, ends in `\n`. This is `find <lib/lean> -type f \( -name '*.olean' -o -name '*.olean.private' -o -name '*.olean.server' -o -name '*.ilean' -o -name '*.ir' -o -name '*.sig' \) -printf '%P\n' | (cd <lib/lean> && xargs -d '\n' sha256sum) | LC_ALL=C sort -k2 | sha256sum`. For v4.36.0 the value is `dd99754c56e33dc1502ab428ac06ccd7e2e9b4e29b4a8ff1cd769b4d8eee5562` over 15,534 files, measured equal on `claude` and workstation. Sorting whole lines instead gives `3b8640340d00…`, and sorting paths in the `en_US` locale gives `223da7232960…`. One function computes the listing, and the operator reaches it through `audit_toolchain_cli.py release-digest --toolchain <toolchain> [--elan-dir <dir>]` (Make target `audit-release-digest TOOLCHAIN=<toolchain>`), which prints the file count and the digest. A new toolchain's pin comes from that command.
- `parity_allow`: exact relative paths under `lib/lean` that may differ, with no globs. For v4.36.0 the value is `["Leanc.ilean", "Leanc.olean"]`.

The release toolchain is `<elan dir>/toolchains/<elan_name(toolchain)>`, where the elan directory is `--elan-dir` (default `~/.elan`), as in `audit_external`.

**Preflight, before any clone or build.** `audit_toolchain.preflight` refuses a stage-2 toolchain in three cases:
- the release `lib/lean` is missing, with the refusal naming `elan toolchain install <toolchain>`;
- its listing's SHA-256 differs from `release_lib_sha256`;
- a `parity_allow` path is absent from it.

A missing or unverifiable trust root therefore costs seconds, not a 14-minute build, and the release copy the comparison trusts is the pinned one.

**Comparison, after the container build and before the tree is published.** `audit_toolchain_cli` first recomputes the release listing and refuses if its digest no longer equals `release_lib_sha256`. It then compares every file under the built tree's `lib/lean` with the same relative path under the release `lib/lean`, in path order compared as bytes. It refuses the tree, with nothing published, in these cases:
- a file with one of the six artifact extensions differs and is not in `parity_allow`;
- an artifact file exists on one side only;
- a `parity_allow` path is identical;
- the built `lib/lean` holds a file that is neither an artifact type nor `.a` or `.so`.

Only regular files are compared, read without following symlinks; any other entry in the built `lib/lean` (a symlink, a device, a socket) is refused. Native `.a` and `.so` libraries are excluded by name: they are compiled code, and they differ by C compiler. The stage-2 tree's `MANIFEST.json` records the result under `release_parity`: files compared, identical, and the allowed paths that differed. A stage-1 tree is not compared, and its `MANIFEST.json` is unchanged.

The same comparison function also runs on an existing tree through `audit_toolchain_cli.py parity --toolchain <toolchain> --tree <tree dir> [--elan-dir <dir>]`, which builds nothing and publishes nothing. Preflight refusals exit 3 (a setup problem, as the CLI's other refusals); a comparison refusal exits 1 (the build does not reproduce the release). A refusal lists every offending path, one line each in path order with its two sizes and SHA-256 prefixes, then the count and the remedy, so one build yields the whole allow-list candidate set. If the difference is expected, add the path to `parity_allow` by PR; otherwise the build does not reproduce the release.

### 3. Rollout: prove everything in a scratch cache root, replace the live trees last

The live trees under the default cache root are replaced only after every verification has passed, because `tree_dir(cache_root, toolchain)` holds one tree per toolchain. `audit_external`'s pin check also refuses a tree whose manifest differs from the pin. So replacing a tree early breaks every audit run from master on that machine, Beal's C17 included, and leaves nothing to fall back to if C16 still fails.

1. Before any rebuild, run the parity subcommand on today's stage-1 v4.36.0 tree as the positive control (V4).
2. On workstation and on `claude`, build v4.33.0, then v4.36.0 at stage 2, into a scratch cache root, with `audit_toolchain_cli.py build --cache-root <scratch>` and the `GIT_*` variables stripped as the Makefile's `NOGIT` does (V1). The v4.36.0 build needs the v4.33.0 tree in its cache root. Building v4.33.0 there also re-checks its pin, `v4330_manifest_sha256` `e32429d57d8552a29139419f5bf37c2dad15a318b2b623e1faec3b405d997abf`.
3. On the branch, set `audits/tools.json`'s v4.36.0 `manifest_sha256` to the scratch tree's manifest hash. Run Euclid and Beal with `audit_external.py --cache-root <scratch>` on both machines for Euclid and on one for Beal (V2, V3). The scratch root's other `audit-tools` caches are rebuilt there, which costs time once.
4. Render the Euclid page from the V2 run and check its trust paragraph (V2).
5. Only after the PR merges, build v4.36.0 into the default cache root on each machine. The manifest must equal the scratch one, which V1 already showed is machine-independent.

v4.36.0's `v4330_manifest_sha256` is unchanged. Recorded Beal runs are unchanged, since each describes the trees it ran on.

### 4. The audit site says which stage each source tree is

The site's source-trust paragraph (`render_audit_site.py`'s `SOURCE_TRUST`, `_PATCHED_HEAD` and `_PATCHED_TAIL`) and ADR-0007 now say "an independent, unstamped stage-1 build of the pinned commit, not a reproduction of the shipped stage-2 binaries" for every run. That becomes false for v4.36.0, the audited toolchain of Euclid and the comparator tree of every run's C17. The renderer reads each source toolchain's `stage` from the run's recorded `tools.json`, as it already reads the patch paths. A missing `stage` means stage 1, so every recorded run renders as today. A run whose source trees are all stage 1 keeps today's sentence. A run with a stage-2 tree states, per tree:
- for stage 1: `<toolchain>: an independent, unstamped stage-1 build of the pinned commit, not a reproduction of the shipped binaries`;
- for stage 2: `<toolchain>: a stage-2 build of the pinned commit whose Lean library matches the shipped release in every artifact file except <allowed paths>`, the allowed paths read from the recorded `parity_allow`.

ADR-0007 gets an amendment line saying the same. The manifest's `release_parity` counts appear in the PR body, not on the site.

## Rejected

- **Normalise C16's comparison to ignore realized `_private` constants.** It weakens a check that found a real difference, and it would hide the next one.
- **Stage2 for all three toolchains.** The operator's first choice, narrowed once measured: v4.34.1 and v4.33.0 do not match their releases at stage2 (22 and 279 differing `.olean` files, and differences in every other artifact type), so stage2 there would ship trees the parity check must refuse or wave through.
- **No parity check; rely on C16 and the manifest pin.** For v4.36.0, C16 compares only the exports an audit touches, and the pin freezes whatever was built; neither says the tree is the release. Parity compares the whole library against the pinned release at the one moment a pin is made (operator, 2026-12-21: the release is the gold standard).
- **Compare `.olean` only.** v4.36.0 splits modules, and the C16 difference sat in `.olean.private`; an `.olean`-only check would pass a difference confined to the private or server parts.

## Requirements

- **R1.** Every source entry in `audits/tools.json` carries `stage`: `2` for `leanprover/lean4:v4.36.0`, `1` for `leanprover/lean4:v4.34.1` and `leanprover/lean4:v4.33.0`; `audit_toolchain.py` refuses a source entry whose `stage` is missing or is not the integer `1` or `2`.
- **R2.** For a stage-2 job, `scripts/audit_toolchain_inner.py`'s `build_lean` runs `cmake --preset release -B build/release -DCMAKE_INSTALL_PREFIX=<prefix> -DCMAKE_C_COMPILER=gcc -DCMAKE_CXX_COMPILER=g++`, `make -C build/release -j<jobs> stage2`, then `make -C build/release/stage2 -j<jobs> <targets>` when the job has targets, then `make -C build/release/stage2 install`; for a stage-1 job it runs today's commands unchanged (`make -C build/release -j<jobs>`, `make -C build/release/stage1 -j<jobs> <targets>`, `make -C build/release install`).
- **R3.** `leanprover/lean4:v4.36.0`'s source entry carries `release_lib_sha256: "dd99754c56e33dc1502ab428ac06ccd7e2e9b4e29b4a8ff1cd769b4d8eee5562"` and `parity_allow: ["Leanc.ilean", "Leanc.olean"]`; `audit_toolchain.py` refuses a stage-2 entry missing either key, a stage-1 entry carrying either, a `release_lib_sha256` that is not 64 lowercase hex, and a `parity_allow` that is not a list or holds a path that is absolute, contains `..`, contains `*`, `?` or `[`, or does not end in `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir` or `.sig`.
- **R4.** One function computes the release listing digest defined in Design 2 (lines `"<sha256>  <path>\n"` ordered by path as UTF-8 bytes); `audit_toolchain_cli.py release-digest --toolchain <toolchain> [--elan-dir <dir>]` and the Make target `audit-release-digest TOOLCHAIN=<toolchain>` print `<count> <digest>` from it; a unit test fixes the ordering on two paths whose hash order and path order disagree, and on the pair `Init.ir` and `Init/X.olean` (byte order puts `Init.ir` first; a walk that sorts each directory's entries does not). `audit_toolchain.preflight`, before any clone or build of a stage-2 toolchain, refuses when `<elan dir>/toolchains/<elan_name(toolchain)>/lib/lean` does not exist, printing `audit-toolchain: <toolchain>: release parity: no release toolchain at <path>; install it with: elan toolchain install <toolchain>`; when that function's digest of it differs from `release_lib_sha256`, printing `audit-toolchain: <toolchain>: release parity: release lib/lean digest <got> does not match the pinned <want>`; or when a `parity_allow` path is absent from it; each preflight refusal exits 3; the elan directory is `--elan-dir`, default `~/.elan`.
- **R5.** After the container build of a stage-2 toolchain and before publishing to the cache, `audit_toolchain_cli` recomputes the release digest and refuses if it differs from `release_lib_sha256`, then compares every file under `<tree root>/lib/lean` with the same relative path under the release `lib/lean` in path order compared as UTF-8 bytes, and refuses the tree when an artifact file (the six extensions of R4) differs and is not in `parity_allow`, exists on one side only, or is in `parity_allow` and identical, or when the built `lib/lean` holds a file whose name ends in none of the six extensions nor `.a` nor `.so`; the refusal prints one line per offending path, in that order, each `audit-toolchain: <toolchain>: release parity: <path> differs (<size> bytes <sha256 first 12> vs release <size> bytes <sha256 first 12>); if expected, add it to parity_allow in audits/tools.json by PR`, `audit-toolchain: <toolchain>: release parity: <path> only in <tree|release>` or `audit-toolchain: <toolchain>: release parity: <path>: unexpected file type`, then `audit-toolchain: <toolchain>: release parity: <n> paths refused`, and exits 1 with nothing published under the cache root; it compares regular files only, opened without following symlinks, and refuses any other entry type in the built `lib/lean` with `audit-toolchain: <toolchain>: release parity: <path>: not a regular file`. The same function runs on an existing tree, with no build and no publish, through `audit_toolchain_cli.py parity --toolchain <toolchain> --tree <tree dir> [--elan-dir <dir>]`.
- **R6.** A stage-2 tree's `MANIFEST.json` carries `release_parity`, an object with `compared` (count of artifact files), `identical` (count) and `allowed` (sorted list of allowed paths that differed); a stage-1 tree's `MANIFEST.json` has no `release_parity` key; the tree check refuses a stage-2 manifest without the key and a stage-1 manifest with it.
- **R7.** `audits/tools.json`'s `leanprover/lean4:v4.36.0` `manifest_sha256` is the SHA-256 of the stage-2 tree's `MANIFEST.json`; v4.34.1's `manifest_sha256` and v4.36.0's `v4330_manifest_sha256` are unchanged.
- **R8.** `scripts/render_audit_site.py` reads each source toolchain's `stage` from the run's recorded `tools.json` (a missing key is stage 1); a run whose source toolchains are all stage 1 renders today's source-trust text unchanged; a run with a stage-2 toolchain states per source tree either `<toolchain>: an independent, unstamped stage-1 build of the pinned commit, not a reproduction of the shipped binaries` or `<toolchain>: a stage-2 build of the pinned commit whose Lean library matches the shipped release in every artifact file except <allowed paths>`, with the allowed paths from the recorded `parity_allow`; `docs/adr/0007-external-proof-audit.md` gains an amendment line saying the v4.36.0 source tree is a stage-2 build checked against the release.
- **V1.** On workstation (Ryzen 9 7950X) and on `claude` (Threadripper 3960X), the real offline builder builds v4.33.0 and then the v4.36.0 stage-2 tree into a scratch cache root (`audit_toolchain_cli.py build --cache-root <scratch>`, `GIT_*` stripped): the v4.33.0 `MANIFEST.json` SHA-256 equals v4.36.0's `v4330_manifest_sha256` `e32429d57d8552a29139419f5bf37c2dad15a318b2b623e1faec3b405d997abf`, both v4.36.0 builds pass R5 with `compared` 15,534, `identical` 15,532 and `allowed` `["Leanc.ilean", "Leanc.olean"]`, both trees hold `bin/leanchecker-paranoid`, `bin/nanoda_bin` and `bin/con-ron`, and the two v4.36.0 `MANIFEST.json` files are byte-identical; the commands and results go in the PR body.
- **V2.** Euclid audit with `audit_external.py --cache-root <scratch>` on the scratch stage-2 tree, on `claude` and on workstation at one tool commit, before any default-root tree is replaced: C16 passes with the source and release solution exports byte-identical, all 17 checks pass, and the Euclid page rendered from the run states `leanprover/lean4:v4.36.0: a stage-2 build of the pinned commit whose Lean library matches the shipped release in every artifact file except Leanc.ilean, Leanc.olean`.
- **V3.** One unrecorded Beal run with `audit_external.py --cache-root <scratch>` on the scratch trees (v4.34.1 at stage 1, v4.36.0 at stage 2) passes all 17 checks with the four reference export hashes `069d854b…`, `b9e4094e…`, `cc06f4cb…` and `5f1e6f05…`; its run id, verdicts and hashes go in the PR body.
- **V4.** Positive control for R5, run before any rebuild: `audit_toolchain_cli.py parity --toolchain leanprover/lean4:v4.36.0 --tree <default cache root's v4.36.0 tree>` on today's pinned stage-1 tree exits 1 with `Init.ir` on its first line and `12948 paths refused` on its last (12,950 artifact files differ; `Leanc.ilean` and `Leanc.olean` are allowed).
- **V5.** `make audit-release-digest TOOLCHAIN=leanprover/lean4:v4.36.0` prints `15534 dd99754c56e33dc1502ab428ac06ccd7e2e9b4e29b4a8ff1cd769b4d8eee5562` on `claude` and on workstation.
- **N1.** No change to C16's comparison or to any audit check's pass condition.
- **N2.** Recorded audit runs under `docs/audits/` are not edited or re-recorded by this change.
- **N3.** No network access during the container build and no new host package installation.
- **N4.** No glob or pattern matching in `parity_allow`; every allowed path is listed exactly.
- **N5.** v4.33.0's and v4.34.1's build commands, trees, manifests and pins do not change; their `audits/tools.json` entries change only by the added `stage: 1` key.
- **N6.** No default-cache-root tree is replaced before V1 to V4 have passed.

## Amendments

- R8 -> `scripts/render_audit_site.py` reads each source toolchain's `stage` from the run's recorded `tools.json` (a missing key is stage 1), for the source toolchains the run itself recorded (its `source_toolchains`), never for other pinned toolchains; a run whose source toolchains are all stage 1 renders today's source-trust text unchanged; a run with a stage-2 toolchain states per source tree either `<toolchain>: an independent stage-1 build of the pinned commit, not a reproduction of the shipped binaries` or `<toolchain>: a stage-2 build of the pinned commit whose Lean library matches the shipped release in every artifact file except <allowed paths>`, with the allowed paths from the recorded `parity_allow` (the sentence ends after `every artifact file` when `parity_allow` is empty); `docs/adr/0007-external-proof-audit.md` gains an amendment line saying the v4.36.0 source tree is a stage-2 build checked against the release. — every pinned toolchain carries `lean_patch`, and ADR-0007's 2026-12-20 amendment says patched trees are no longer unstamped, so `unstamped` was false for every real tree; listing every pin described trees a run never checked (a Euclid run checks v4.36.0 only); an empty allow list left a dangling `except` (branch code review and Task 5 review, 2026-12-21).
- finding R5 (2026-12-22, reviewer both): DIFFERS — An allowed path that is identical to the release is refused with `<path> is in parity_allow but identical to the release`, a fourth line format not among the three the requirement says each refusal line takes (differs / only in / unexpected file type); everything else (digest recheck, byte-ordered lines, not-a-regular-file, `<n> paths refused`, exit 1, nothing published, `parity` subcommand) matches.
- R5 -> After the container build of a stage-2 toolchain and before publishing to the cache, `audit_toolchain_cli` recomputes the release digest and refuses if it differs from `release_lib_sha256`, then compares every file under `<tree root>/lib/lean` with the same relative path under the release `lib/lean` in path order compared as UTF-8 bytes, and refuses the tree when an artifact file (the six extensions of R4) differs and is not in `parity_allow`, exists on one side only, or is in `parity_allow` and identical, or when the built `lib/lean` holds a file whose name ends in none of the six extensions nor `.a` nor `.so`; the refusal prints one line per refusal, in path order, each `audit-toolchain: <toolchain>: release parity: <path> differs (<size> bytes <sha256 first 12> vs release <size> bytes <sha256 first 12>); if expected, add it to parity_allow in audits/tools.json by PR`, `audit-toolchain: <toolchain>: release parity: <path> only in <tree|release>`, `audit-toolchain: <toolchain>: release parity: <path> is in parity_allow but identical to the release` or `audit-toolchain: <toolchain>: release parity: <path>: unexpected file type`, then `audit-toolchain: <toolchain>: release parity: <n> paths refused`, where `<n>` counts distinct paths (a path can carry two lines, such as a non-regular built entry the release also holds), and exits 1 with nothing published under the cache root; it compares regular files only, opened without following symlinks, and refuses any other entry type in the built `lib/lean` with `audit-toolchain: <toolchain>: release parity: <path>: not a regular file`. The same function runs on an existing tree, with no build and no publish, through `audit_toolchain_cli.py parity --toolchain <toolchain> --tree <tree dir> [--elan-dir <dir>]`. — the allowed-and-identical case needs its own line, which R5 named as a refusal condition but gave no text for, and a non-regular built entry that the release also holds is refused twice, so the count is of paths, not lines (Phase 2 Task 3 review).
- finding R7 (2026-12-22, reviewer both): NOT-BUILT — The audits/tools.json hunk for v4.36.0 adds only stage, release_lib_sha256 and parity_allow; its manifest_sha256 is not changed to the stage-2 tree's MANIFEST.json digest anywhere in the diff.
- R7 reviewed: not built yet by design — the plan's Task 6 pins v4.36.0's `manifest_sha256` to the stage-2 tree's MANIFEST.json digest measured in V1 on both machines, and V1's builds are running; this gate re-runs after that commit.

## Multi-Lens Review

Reviewed at commit: `ad6098c` (round 1)

### Goal-Fit

Finding: The stage-2 fix (R1, R2) is right-sized and aimed at the real cause; premise verified (builder installs stage1 via the top-level install, `make -C stage1 install`; cached tree 0 of 2,591 `.olean` identical to the release). For v4.36.0 alone the parity gate overlaps C16 and the manifest pin, and changes a decision only at the build that makes a new pin; `release_parity`'s counts are recorded but not read. V5 contradicted R3 and R4. Suggested report-only parity on stage-1 entries, where it would inform the follow-ups.
Assumption: the real offline builder builds stage2 and its targets (`leanchecker-paranoid`, `nanoda`, `con-ron`); the measurement used `make stage2` with network and no targets. Settled by a throwaway offline build with v4.36.0 at `stage: 2`.
Disposition: Addressed in round 2: V1 is now the real offline builder into a scratch cache root, checking the three kernel binaries; V5 replaced by V4 (no rebuild); the gate's case rewritten under Rejected (C16 compares only touched exports; the pin freezes whatever was built). Report-only parity on stage-1 not adopted: it would change the stage-1 manifests and pins (N5), and the follow-ups measure it themselves. Operator disposition: operator approved the spec as written, "spec approved" (2026-12-21).

### Ergonomics

Finding: A missing release toolchain was only refused after the 14-minute build; `~/.elan` was hardcoded where `audit_external` uses an `--elan-dir`; V5 could not run; V3 rebuilt the live stage-1 trees in place, so a failed V3 would break every audit on that machine.
Assumption: byte-identical `Init` oleans suffice for C16's source export to equal the release export; settled only by V2.
Disposition: Addressed in round 2: release presence, digest and allow-list paths checked in preflight before any clone or build, with the `elan toolchain install` command in the refusal; `--elan-dir` with default `~/.elan`; stage-1 commands kept verbatim, so V3 (stage-1 rebuild) is removed; rollout builds into a scratch cache root first. Operator disposition: operator approved the spec as written, "spec approved" (2026-12-21).

### Risk

Finding: Load-bearing: R4 compared only `*.olean`, but v4.36.0 modules are split and the C16 difference sat in `.olean.private`; the check would pass a difference confined to `.olean.private` or `.olean.server`. V5 unreachable. R2 against N5: new stage-1 commands could change trees N5 forbids changing. The trust root (`~/.elan`) was unpinned. v4.33.0 has no `manifest_sha256`.
Assumption: a v4.36.0 stage2 build matches the release in `.olean.private` and `.olean.server`, not only `.olean`. Measured after the review (Measurements): `.olean.private` 2,588 of 2,588, `.olean.server` 2,588 of 2,588, `.ir` 2,588 of 2,588, `.sig` 2,588 of 2,588, `.ilean` 2,590 of 2,591 (`Leanc.ilean`).
Disposition: Addressed in round 2: parity covers six artifact types, refuses unknown file types and excludes only `.a`/`.so`; allow-list `["Leanc.ilean", "Leanc.olean"]`; `release_lib_sha256` pins the release listing (equal on both machines); stage-1 commands verbatim; v4.33.0 pin wording fixed (R7, N5). Operator disposition: operator approved the spec as written, "spec approved" (2026-12-21).

### Round 2 (reviewed at `3c32fe8`)

Goal-Fit — Finding: design fits; premise re-measured on workstation (stage2 differs from the release in exactly `Leanc.ilean` and `Leanc.olean`; release digest `dd99754c…` on both machines). V1 named `bin/nanoda` (the binary is `bin/nanoda_bin`); V4 expected a path under `Init/` but the first difference in byte order is `Init.ir`, and R5 left "first" undefined, so the message could differ by filesystem. V3's run would leave no durable record. Assumption: none genuinely uncertain; nearest is the offline builder reaching nanoda and con-ron externals inside stage2, settled by V1. Disposition: Addressed: `bin/nanoda_bin`; byte-ordered walk; V4 expects `Init.ir` and `12950 paths refused`; V1 to V3 results go in the PR body. Operator disposition: operator approved the spec as written, "spec approved" (2026-12-21).

Ergonomics — Finding: load-bearing: R4 defined the digest over sorted whole lines (`3b864034…`), but the pin was computed ordering by path (`dd99754c…`), so a literal implementation refuses every build; no command existed to obtain the digest at the next bump. V1's scratch build would refuse at preflight without a v4.33.0 tree in the scratch root. A refusal naming only the first path costs one 14-minute build per allow-list entry. Assumption: offline stage2 with targets leaves `lib/lean` identical to the measured network build (15,532 of 15,534), settled by V1. Disposition: Addressed: exact definition (path order as UTF-8 bytes, serialization, the reproducing `find … | LC_ALL=C sort -k2 | sha256sum` command, re-measured `dd99754c…`); one function behind `release-digest` and `make audit-release-digest`, with V5 pinning it; v4.33.0 built into the scratch root first; refusal lists every path. Operator disposition: operator approved the spec as written, "spec approved" (2026-12-21).

Risk — Finding: the same digest-ordering contradiction (also measured: `en_US` path order gives `223da723…`). Install rules exclude build leftovers, so an installed tree holds only the six types plus `.a`/`.so`; no R contradicts an N. Minor: the comparison re-read the release without re-checking the digest. Assumption: none genuinely uncertain; nearest is that byte-identical artifacts make C16's export equal, settled by V2. Disposition: Addressed: the comparison recomputes the release digest before comparing. Operator disposition: operator approved the spec as written, "spec approved" (2026-12-21).

### Round 3, scoped Risk (reviewed at `0f5f096`, changed sections only)

Finding: V4's count was 12,950 but R5 refuses 12,948 (the two `Leanc` files differ in the stage-1 tree too and are allowed); first line `Init.ir` confirmed. The cited digest command reproduces `dd99754c…`; `LC_ALL=C sort -k2` equals path byte order for every path present; V1's scratch-root flow works with the current CLI (`_require_v433_tree(cache_root, …)`). Minor: a per-directory sorted walk gives `87d6b0ca…`, which R4's unit test would not catch. Assumption: none genuinely uncertain; nearest is V1's offline stage2 with targets, settled by V1. Disposition: Addressed: V4 expects `12948 paths refused`; R4's unit test adds the pair `Init.ir`, `Init/X.olean`. Findings are now in the verification apparatus, not the design, so Step 8 stops here. Operator disposition: operator approved the spec as written, "spec approved" (2026-12-21).

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.

## External Review

### Round 1 (reviewed at `92ad602b61b287a29de01849d725b0c66a03a83e`)

Report: [round1.md](2026-12-21-source-toolchain-stage2-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | Verified: `render_audit_site.py` lines 105-118 and ADR-0007 line 45 say "unstamped stage-1 build … not a reproduction of the shipped stage-2 binaries". Added Design 4 and R8 (per-tree stage from the recorded `tools.json`, missing key is stage 1 so recorded runs render unchanged, ADR-0007 amendment) and the rendered-page check in V2 | unjudged || "spec approved" (2026-12-21) |
| F1.2 | Fixed | Design 3 rewritten: V2 and V3 run with `audit_external.py --cache-root <scratch>` against the scratch tree with the branch pin; default-root trees are rebuilt only after merge; N6 forbids replacing a default-root tree before V1 to V4 pass | unjudged || "spec approved" (2026-12-21) |
| F1.3 | Fixed | V1 and Design 3 name `v4330_manifest_sha256` `e32429d57d8552a29139419f5bf37c2dad15a318b2b623e1faec3b405d997abf`, measured equal to `sha256sum` of the cached v4.33.0 `MANIFEST.json` | unjudged || "spec approved" (2026-12-21) |
| F1.4 | Fixed | R5 adds `audit_toolchain_cli.py parity --toolchain <t> --tree <dir>` (no build, no publish); V4 uses it and runs before any rebuild (Design 3 step 1) | unjudged || "spec approved" (2026-12-21) |
| F1.5 | Fixed | R5 compares regular files only, opened without following symlinks, and refuses any other entry type with `<path>: not a regular file` | unjudged || "spec approved" (2026-12-21) |
| F1.6 | Fixed | R4 preflight refusals exit 3, R5 comparison refusals exit 1, matching the CLI's existing 3 (setup) and 1 (build/check) | unjudged || "spec approved" (2026-12-21) |
| F1.7 | Fixed | Design 4: `release_parity` counts go in the PR body; the site shows the stage and the allowed paths, not the counts | unjudged || "spec approved" (2026-12-21) |

Stopped: reviewer recommended stopping in round 1

## Spec alignment (2026-12-22)

- spec: docs/superpowers/specs/2026-12-21-source-toolchain-stage2-design.md
- anchor: 466f3af68e87c7fe1e60725d647e89a961226cce
- in scope: R1, R2, R3, R4, R5, R6, R7, R8
- out of scope: none

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |

### Reviewed

- R7 reviewed: not built yet by design — the plan's Task 6 pins v4.36.0's `manifest_sha256` to the stage-2 tree's MANIFEST.json digest measured in V1 on both machines, and V1's builds are running; this gate re-runs after that commit.

### Verifications

- V1: claude (3960X) and workstation (7950X), scratch /var/tmp/stage2-v1: v4.33.0 MANIFEST.json e32429d57d8552a29139419f5bf37c2dad15a318b2b623e1faec3b405d997abf on both; v4.36.0 stage 2 ecec6cbc274ac6bcfcef8f537cccfc6135c65905a157e3c92877dad9a2f8c339 on both (byte-identical), release_parity compared 15534, identical 15532, allowed [Leanc.ilean, Leanc.olean]; prefix/bin holds leanchecker-paranoid, nanoda_bin, con-ron on both; v4.34.1 31e0ef22c703024e101247a1d4a2d7a533c246eb29bf34a84ed558a6e0baac62 on both.
- V2: no evidence recorded
- V3: no evidence recorded
- V4: parity on the default-root stage-1 v4.36.0 tree exits 1; first line names Init.ir; last line 12948 paths refused.
- V5: make audit-release-digest TOOLCHAIN=leanprover/lean4:v4.36.0 prints 15534 dd99754c56e33dc1502ab428ac06ccd7e2e9b4e29b4a8ff1cd769b4d8eee5562 on claude and workstation.
