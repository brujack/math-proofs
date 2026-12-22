# Mathlib Built From Source, Checked Against the Downloaded Cache — Design

**Date:** 2026-12-22
**Status:** Draft (round 3, after Step 8 round 2)
**Decision record:** ADR-0008 (proof claims are measured, not asserted)
**Builds on:** `docs/superpowers/specs/2026-12-21-source-toolchain-stage2-design.md` (release parity for the Lean library) and ADR-0007 (external proof audit)

## Problem

Every audit fetches Mathlib's build artifacts with `lake exe cache get` (`scripts/audit_external.py` `update_pristine`, line 1667). No check compares them with a build from source: C2 checks the package count, that each package is a clean checkout at its pinned commit, and that the build listing (path, size, mtime) is non-empty. The kernels re-check every proof in the exports, so a corrupted proof in the cache would be caught. A changed **definition**, or changed compiled tactic code, would not: the challenge (C3) and the solution (C5 onward) both build on the same downloaded Mathlib, so a changed definition of `Nat.Prime`, or of the `FermatLastTheorem` the Beal audit's second challenge states, changes what both sides mean. C4's sanity theorems would catch a crude change, such as a definition made trivially true; a subtle one passes every check.

This is the first of three sub-projects that raise the audit to an independence bar: no single wrong component in the chain can produce a false pass (operator, 2026-12-22). The other two are the exporter and statement fidelity.

## Measurements

On workstation (Ryzen 9 7950X, 32 threads, Ubuntu 26.04), 2026-12-22, from the pristine trees of real audit runs (the audit's layout: a root project with Mathlib and its dependencies under `.lake/packages/`), the cache's build directories moved aside, offline under `bwrap --bind / / --dev /dev --proc /proc --unshare-net`, with the release toolchain from `~/.elan`. Population: one machine, two Mathlib revs, every module of the `Mathlib` target; the `cache` target at `fc4f59e` only. Recorded in `ai-config/docs/knowledge/math-proofs-mathlib-reproducibility.md`.

| Build                                                                                   | Result                                                                                                                                                                                                                       |
| --------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `fc4f59e` (Euclid's pin), v4.36.0, `lake build Mathlib`, `CI` unset, 1,063 s            | 9,117 modules; of the files with suffix `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`: 45,566 of 45,585 identical, 19 differ (10 `.ilean`, 9 `.olean.private`) in 10 modules; every public `.olean` identical |
| the same with `CI=true`, 1,102 s                                                        | 45,585 of 45,585 identical; also `.c` 0 of 9,135 and `.ir.sig` 0 of 9,135 differ                                                                                                                                             |
| that `CI=true` tree after a second invocation, `lake build cache`, compared by §2's set | 63,946 files compared, 0 differ, 0 on one side only, `bin/cache` included; the `Cli` package has no `.lake/build` on either side                                                                                             |
| `d13f23b` (Beal's pin), v4.34.1, `CI=true`, 1,221 s                                     | 8,908 modules; 44,537 identical, 3 differ, all from `Mathlib/Combinatorics/SimpleGraph/Walk/Operations`; `.c` 0 of 8,926 and `.ir.sig` 0 of 8,908 differ                                                                     |
| that module rebuilt alone with Lake's `lean` argv, v4.34.1, `CI=true`, 7 runs           | runs 1 to 4 identical to the cache; run 5 and `-j 2` another variant; `-j 1` a third                                                                                                                                         |
| that module under v4.36.0 / `fc4f59e`, 12 runs (10 default, `-j 1`, `-j 2`)             | 12 of 12 identical to the cache                                                                                                                                                                                              |
| `.trace` and `*.hash` files, both revs                                                  | every `.trace` differs (9,117 and 8,908); `*.hash` 3 and 8 differ, some describing an identical file                                                                                                                         |

The full-set row was built by two invocations (`Mathlib`, then `cache`); the builder uses one (`lake build Mathlib cache`), and V1 measures that form. The `cache` target was not built at `d13f23b`; V2 measures it.

Causes, each established by a differential:

- **`CI`.** Mathlib's `says` tactic (`Mathlib/Tactic/Says.lean:91`) runs its verification step when `CI` is set. The extra elaboration consumes hygiene names and creates tactic auxiliary lemmas, so later proof terms carry different binder names and auxiliary-lemma numbers. Ruled out: run-to-run noise (3 runs, 1 hash each), thread count (`-j` 1 to 64, identical), `GITHUB_ACTIONS` (still differs alone). `CI=true` alone reproduces the cache.
- **v4.34.1 equation lemmas.** In `Walk/Operations` only the auto-generated equation lemmas `SimpleGraph.Walk.take.eq_2` and `drop.eq_2` differ between variants: the specialised case lemma against the unfolded fallback. The definition and every theorem the source states are identical in all three. The variant depends on thread scheduling.
- **The `cache` target.** `lake exe cache get` builds the `cache` executable and the 18 modules of its `Cache` library locally; the `Mathlib` target does not build them. Building `cache` from source as well makes the two sides hold the same files.

**What Lean and Lake read.** `strace -f -e trace=openat,…` over `lake build Euclid` (the Euclid solution, workstation, against package builds identical to the `fc4f59e` cache): under `packages/*/.lake/build`, `lean` opened `.olean` (1,605), `.ir` (924) and `.ir.sig` (924) for reading; Lake opened `.trace` (848) and every `*.hash` (848 each); `.olean.private`, `.olean.server`, `.ilean` and `.c` were only `stat`ed. `.ir` is the compiled tactic and metaprogram code that runs during elaboration. Population: one solution build; the challenge build (C3) and the exporter (C11) were not traced, which V6 covers.

## Design

### 1. Inputs

`make audit-mathlib FAMILY=<family>` runs `scripts/audit_mathlib.py` (standard library only, no first-party import, like `scripts/audit_toolchain.py`). It reads `mathlib_rev` and `toolchain` from `audits/<family>/audit.json`. The packages come from Mathlib's own `lake-manifest.json` at that rev: measured at `fc4f59e`, it pins the same 8 packages at the same commits as an audit's `pristine/lake-manifest.json`. The builder refuses, before any build, a manifest package whose `rev` is not a 40-hex commit.

### 2. The compared set

Every regular file under each package's `.lake/build`, keyed by `<package>/<path below .lake/build>`, except files with five name endings, each of which Lake reads only to decide whether to rebuild and none of which supplies content Lean loads:

| Excluded                | Why it is inert                                                                                           |
| ----------------------- | --------------------------------------------------------------------------------------------------------- |
| `*.trace`               | Lake's build trace: a wrong one makes Lake rebuild from pinned source or treat a compared file as current |
| `*.hash`                | Lake's cached hash of the sibling file: the same                                                          |
| `*.setup.json`          | Lake's per-module `lean` invocation setup, rewritten by every build                                       |
| `*.c.o.export`, `*.rsp` | native-link intermediates built locally, never downloaded                                                 |

Every other kind is compared, including `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, `.ir.sig`, `.c` and the `cache` executable. A new kind that appears in a later Mathlib is compared by default. The inertness of the excluded kinds is argued from the strace above and measured by V6.

A package with no `.lake/build` on either side contributes nothing and is not an error (at both pinned revs that is `Cli`, which ships no compiled files). A package with a `.lake/build` on either side must contribute at least one compared file.

### 3. The builder

The builder works in the audit's own layout: a generated root project whose `lake-manifest.json` lists Mathlib at the rev and Mathlib's packages at their manifest commits, with every package cloned under `.lake/packages/<name>/`. Both arms run under `bwrap --clearenv` with only `PATH`, `LANG=C.UTF-8`, `CI=true` and `HOME` set, `HOME` a fresh directory inside the scratch area, so no host `~/.cache/mathlib`, `~/.cache/lake` or Lake configuration can serve either arm.

0. **Lock and sweep.** Take an exclusive lock on `~/.cache/math-proofs/audit-tools/mathlib-src/.lock`; under it, delete every `.scratch-*` and `.tmp-*` entry a killed earlier run left behind.
1. **Fetch sources** (network): clone Mathlib at the rev and each package at its manifest commit into `.scratch-<pid>/src/`.
2. **Build** (no network): `lake build Mathlib cache` at the root under `bwrap --clearenv --unshare-net`, with the toolchain binary from the release under `~/.elan/toolchains/` and `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` absent. Record the sha256 of every compared file: the first-build set.
3. **Fetch the cache** (network, otherwise the same sandbox; the exposure `update_pristine` already accepts): into a second copy of the source tree, `.scratch-<pid>/cache/`, whose package `.lake/build` directories are absent before the fetch, with `lake exe cache get`.
4. **Compare, with retry.** Compare the compared sets of both trees. A file on one side only, zero compared files in total, or a package with a build directory but no compared file fails. For each module whose compared files differ, in dependency order, rebuild it alone with Lake's `lean` argv, the same `--setup` file, `LEAN_PATH` pointing into the source tree, in the step-2 sandbox, the same argv every attempt, up to 5 attempts, keeping an attempt only when all of its compared files equal the cache's.
5. **Publish.** Write `MANIFEST.json` and `BUILD.json` to `.tmp-<pid>/`, then make it `<rev>/`: when `<rev>/` exists, rename it to `.tmp-<pid>-old`, rename the new directory in, then delete the old one. Print the `audits/tools.json` entry for the rev (§5). Delete `.scratch-<pid>/` after success and after failure, except that on a step-4 failure the failing module's compared files from every attempt and from the cache are first copied to `failed-<rev>-<UTC timestamp>/`.

**What a pass establishes.** Every compared file in the cache equals, byte for byte, a file a from-source build of the pinned commit produced: the first build, or for a retried module an attempt made after every retried module it imports already matched. A module that imports a retried module is not rebuilt; its first-build output already equalled the cache's. The published directory holds only the two records; the trees are not kept.

**Assumption: the cache is immutable per rev.** Mathlib's cache is addressed by content hashes of the source; the design assumes a rev's files never change after upload. If they do, C18 fails naming the changed file, and recovery is a rebuild and a pin PR.

### 4. What is recorded

- `MANIFEST.json`, pinned: rev, toolchain, `"CI": "true"`, each package's name and commit, and the sorted list of each compared file's key and sha256. It holds nothing that varies between runs or machines.
- `BUILD.json`, not pinned: the machine, the first-build set's sha256 (over the sorted key and sha256 list), the retried modules with attempt counts, and timings.

### 5. The pin

`audits/tools.json` gains a `mathlib` object mapping each rev to `{"toolchain": "<toolchain>", "manifest_sha256": "<64 hex>"}`, reviewed like the toolchain pins. The builder prints that entry on success, so the pin PR copies it.

### 6. The audit check: C18

`C18 Mathlib from source` runs after C2 and before C3; its non-pass stops the run like S0, C1 and C2. It reads only `<rev>/MANIFEST.json`, `<rev>/BUILD.json` and `pristine/`.

| Case                                                                                                                                                                 | Result  | Reason ends                                                                                                        |
| -------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------- | ------------------------------------------------------------------------------------------------------------------ |
| `audits/tools.json` has no `mathlib` entry for the rev                                                                                                               | `error` | `add audits/tools.json mathlib["<rev>"] by PR from the output of: make audit-mathlib FAMILY=<family>`              |
| `<rev>/MANIFEST.json` is missing                                                                                                                                     | `error` | `run: make audit-mathlib FAMILY=<family>`                                                                          |
| `MANIFEST.json` does not hash to the pin                                                                                                                             | `error` | `rebuild with: make audit-mathlib FAMILY=<family>; if the new manifest still differs, the pin needs a reviewed PR` |
| a manifest package commit differs from `pristine/lake-manifest.json`                                                                                                 | `error` | `family <family> pins packages that differ from Mathlib <rev>'s manifest; it is not auditable under C18`           |
| a compared file in `pristine/` differs from the manifest, or is on one side only                                                                                     | `fail`  | names the package and file, and both sha256 values when both exist                                                 |
| an entry is a symlink or other non-regular file; the set is empty; a package with a build directory contributes no file; `pristine/.lake/build` holds a regular file | `fail`  | names the package and path                                                                                         |
| otherwise                                                                                                                                                            | `pass`  | details: the file count and, when `BUILD.json` is present, the retried-module count                                |

### 7. The site

A run whose results record C18 renders: `Mathlib <rev>: every Mathlib build file fetched into pristine/ before C3, other than Lake's own bookkeeping, matches a from-source build of the pinned commit with the release <toolchain> (<n> files; <k> modules needed a rebuild to match)`, without the clause after `files` when `<k>` is 0. Runs without C18 render byte-identical to today.

### 8. Builder failure handling

| Case                                                                                       | Result                                                                               |
| ------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------ |
| no family, or no `mathlib_rev`/`toolchain` in its `audit.json`                             | exit 2                                                                               |
| a package not pinned to a commit                                                           | exit 2 before any build                                                              |
| another builder holds the lock                                                             | exit 2, naming the lock file                                                         |
| a source or cache fetch fails                                                              | exit 3, nothing published                                                            |
| build fails                                                                                | exit 1, nothing published                                                            |
| zero compared files, a package with a build directory and no file, a file on one side only | exit 1, naming it                                                                    |
| a module still differs after 5 attempts                                                    | exit 1, naming the module, the file and both sha256 values; outputs kept (§3 step 5) |

### 9. Rejected alternatives and a known limitation

- **Use the from-source tree as `pristine/` and skip the cache.** Rejected: at v4.34.1 two builds of the same source can differ, so two machines would audit different bytes; the cache is the shared reference.
- **Compare declarations instead of bytes for v4.34.1.** Rejected (operator, 2026-12-22): it needs a second rule and an exception class; a bounded retry keeps one rule.
- **Rebuild every dependent of a retried module.** Rejected (round 2): the dependents had already matched the cache, so the rebuild proves nothing more, and it needed its own retry rule.
- **Keep the built trees.** Rejected (round 2): C18 compares `pristine/` with the manifest, so the trees are never read again.
- **Limitation:** S0, C3, C4, C5, C9, C10, C11, C15 and C16 run with the pristine packages as a `--tmp-overlay` (`_tree_sandbox`, and `source_sandbox` with a tree), so Lake can rebuild a Mathlib module there, from the C2-verified pinned source, with bytes C18 never compared; the overlay is discarded afterwards. Checking each overlay's upper layer would change those checks' pass conditions (N1); it is a Backlog row.

## Testing

Unit tests with fixture trees and a fake runner, written red first:

- the compared set includes `.ir.sig`, `.c`, `bin/cache` and an unknown new suffix, and excludes exactly the five name endings;
- the comparison passes on identical non-empty trees, passes with a package that has no build directory on either side, and fails, naming the file, on a changed byte, a file on one side only, a symlink, a non-UTF-8 name, an empty set, and a package with a build directory and no compared file;
- the build argv is `lake build Mathlib cache`, and the fake runner sees exactly `PATH`, `LANG`, `CI=true` and a `HOME` inside the scratch area in both arms, with `--unshare-net` on the build and every retry;
- the retry passes when the fake runner reproduces the cache on attempt 2 (recording 2 attempts in `BUILD.json`, not in `MANIFEST.json`), fails after exactly 5 non-matching attempts keeping that module's outputs, retries in dependency order, and rebuilds no dependent;
- the cache copy's package build directories are absent before the fetch;
- the lock refuses a second builder; a start sweeps stale `.scratch-*` and `.tmp-*` entries; a re-run replaces `<rev>/` and leaves only `MANIFEST.json` and `BUILD.json` in it; the success output contains the `audits/tools.json` entry;
- `MANIFEST.json` is byte-identical for two builds that differ only in retries and machine;
- C18 reaches every row of the §6 table with its reason ending, and a test pins C18 after C2, before C3, and in `STOP_ON_NOT_PASS`;
- the site sentence renders from recorded fields only, with and without the retry clause, and a run without C18 renders byte-identical to today.

## Requirements

- **R1.** `make audit-mathlib FAMILY=<family>` runs `scripts/audit_mathlib.py`, which imports only the Python standard library and no first-party module, and reads `mathlib_rev` and `toolchain` from `audits/<family>/audit.json`.
- **R2.** The builder takes the packages from Mathlib's own `lake-manifest.json` at `mathlib_rev`, and exits 2 before any build when a package's `rev` is not a 40-character lowercase hex commit.
- **R3.** The builder lays out a generated root project whose `lake-manifest.json` lists Mathlib at `mathlib_rev` and each Mathlib manifest package at its commit, with every package under `.lake/packages/<name>/`, and runs `lake build Mathlib cache` at its root.
- **R4.** The build, every retry and the cache fetch run under `bwrap --clearenv` with only `PATH`, `LANG=C.UTF-8`, `CI=true` and `HOME` set, `HOME` a directory inside the builder's scratch area; the build and every retry also pass `--unshare-net`; all use the toolchain binary from the release under `~/.elan/toolchains/`.
- **R5.** The compared set is every regular file under each package's `.lake/build`, keyed by `<package>/<path below .lake/build>`, except files whose name ends in `.trace`, `.hash`, `.setup.json`, `.c.o.export` or `.rsp`.
- **R6.** The builder fetches the cache with `lake exe cache get` into a second copy of the source tree whose package `.lake/build` directories do not exist before the fetch, compares the compared sets of both trees by sha256, and exits 1 naming the file when a file is on one side only, when the compared set is empty, or when a package that has a `.lake/build` on either side contributes no compared file; a package with no `.lake/build` on either side is not an error.
- **R7.** For each module whose compared files differ, in dependency order, the builder rebuilds that module alone with Lake's `lean` argv and `--setup` file, with `LEAN_PATH` into the source tree and the same argv on every attempt, up to 5 attempts, keeping an attempt only when all of that module's compared files equal the cache's; it rebuilds no other module; when a module still differs after 5 attempts it exits 1 naming the module, the file and both sha256 values, and copies that module's compared files from every attempt and from the cache to `~/.cache/math-proofs/audit-tools/mathlib-src/failed-<rev>-<UTC timestamp>/`.
- **R8.** The builder holds an exclusive lock on `~/.cache/math-proofs/audit-tools/mathlib-src/.lock` for its whole run, exiting 2 naming the lock file when another holds it, and under the lock first deletes every `.scratch-*` and `.tmp-*` entry in that directory.
- **R9.** The builder publishes only after R6 and R7 pass, by renaming a temporary directory holding exactly `MANIFEST.json` and `BUILD.json` to `~/.cache/math-proofs/audit-tools/mathlib-src/<rev>/`, first renaming any existing `<rev>/` aside and deleting it after the new one is in place; it publishes nothing under `<rev>/` on any failure, deletes its scratch trees after success and after failure, and on success prints the `audits/tools.json` `mathlib` entry for the rev.
- **R10.** `MANIFEST.json` records the rev, the toolchain, `"CI": "true"`, each package's name and commit, and the sorted list of each compared file's key and sha256, and nothing else; `BUILD.json` records the machine, the sha256 of the first-build set before any retry, the retried modules with attempt counts, and timings.
- **R11.** `audits/tools.json` has a `mathlib` object mapping each pinned rev to `{"toolchain": <toolchain>, "manifest_sha256": <64 hex>}`, with entries for `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover/lean4:v4.36.0`) and `d13f23b723b8a846827a245b89c10fc7d3f11612` (`leanprover/lean4:v4.34.1`).
- **R12.** `audit_external.py` runs check `C18` (`Mathlib from source`) after C2 and before C3; `C18` is in `ALWAYS_FIRST` and in `STOP_ON_NOT_PASS`.
- **R13.** C18 reports `error` with the reason ending `add audits/tools.json mathlib["<rev>"] by PR from the output of: make audit-mathlib FAMILY=<family>` when the pin is missing; ending `run: make audit-mathlib FAMILY=<family>` when `<rev>/MANIFEST.json` is missing; ending `rebuild with: make audit-mathlib FAMILY=<family>; if the new manifest still differs, the pin needs a reviewed PR` when `MANIFEST.json` does not hash to the pinned `manifest_sha256`; and ending `family <family> pins packages that differ from Mathlib <rev>'s manifest; it is not auditable under C18` when a manifest package commit differs from `pristine/lake-manifest.json`.
- **R14.** C18 hashes the compared set (R5) under each package's `.lake/build` in `pristine/` and reports `fail`, naming the package and the path, when a hash differs from the manifest, a file is in only one of the two sets, an entry is a symlink or other non-regular file, the set is empty, a package with a build directory contributes no file, or `pristine/.lake/build` holds a regular file; otherwise `pass`, with the file count and, when `BUILD.json` is present, the retried-module count in its details.
- **R15.** A run whose results record C18 renders on the audit site `Mathlib <rev>: every Mathlib build file fetched into pristine/ before C3, other than Lake's own bookkeeping, matches a from-source build of the pinned commit with the release <toolchain> (<n> files; <k> modules needed a rebuild to match)`, without `; <k> modules needed a rebuild to match` when `<k>` is 0; a run without C18 renders byte-identical to the renderer on master.
- **V1.** `make audit-mathlib FAMILY=euclid` on `claude` and on workstation: both `BUILD.json` files carry the same first-build sha256, there is no retried module, and both `MANIFEST.json` files are byte-identical; commands, timings and hashes go in the PR body.
- **V2.** `make audit-mathlib FAMILY=beal-385` on both machines publishes a tree on each, with byte-identical `MANIFEST.json` files; each machine's first-build sha256, retried modules and attempt counts go in the PR body.
- **V3.** The Euclid and Beal audits pass with C18 on both machines.
- **V4.** Positive control: with one byte of one downloaded `.olean` and, separately, of one `.ir.sig` in a run's `pristine/` changed, C18 reports `fail` naming that file.
- **V5.** On `claude`, the single-module rebuild of `Mathlib/Combinatorics/SimpleGraph/Walk/Operations` at `d13f23b` with v4.34.1, using R7's argv and R4's sandbox, run 20 times, matches the cache in at least 10. A match rate of at least 0.5 bounds the chance that 5 attempts all miss at 0.5^5 = 3.1% per run; the count goes in the PR body.
- **V6.** On a copy of a passing Euclid run's `pristine/`: `strace -f -e trace=openat` of C3 and of C11 lists every file kind read under `packages/*/.lake/build`, and each kind read for content is in the compared set; then with one `.trace`, one `.hash` and one `.setup.json` of a Mathlib module corrupted, each separately, C3 and C11 either error or produce export files byte-identical to the uncorrupted run. Results go in the PR body.
- **N1.** No change to the pass condition of S0 or of C1 to C17.
- **N2.** The only excluded files are R5's five name endings, and the only package allowed to contribute no file is one with no `.lake/build` on either side (`Cli` at both pinned revs); no path, module or other file kind is excluded or allowed to differ.
- **N3.** `make build` and the repository's own use of `lake exe cache get` are unchanged.
- **N4.** The builder uses no Docker and builds no toolchain; it uses the installed release.
- **N5.** Recorded audit runs under `docs/audits/` are not edited or re-recorded.
- **N6.** The builder does not read or write the host's `~/.cache/mathlib`, `~/.cache/lake` or `~/.elan` other than reading the release toolchain.
