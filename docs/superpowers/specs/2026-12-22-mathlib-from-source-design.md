# Mathlib Built From Source, Checked Against the Downloaded Cache — Design

**Date:** 2026-12-22
**Status:** Draft (round 2, after Step 8 round 1)
**Decision record:** ADR-0008 (proof claims are measured, not asserted)
**Builds on:** `docs/superpowers/specs/2026-12-21-source-toolchain-stage2-design.md` (release parity for the Lean library) and ADR-0007 (external proof audit)

## Problem

Every audit fetches Mathlib's build artifacts with `lake exe cache get` (`scripts/audit_external.py` `update_pristine`, line 1667). No check compares them with a build from source: C2 checks the package count, that each package is a clean checkout at its pinned commit, and that the build listing (path, size, mtime) is non-empty. The kernels re-check every proof in the exports, so a corrupted proof in the cache would be caught. A changed **definition**, or changed compiled tactic code, would not: the challenge (C3) and the solution (C5 onward) both build on the same downloaded Mathlib, so a changed definition of `Nat.Prime`, or of the `FermatLastTheorem` the Beal audit's second challenge states, changes what both sides mean. C4's sanity theorems would catch a crude change, such as a definition made trivially true; a subtle one passes every check.

This is the first of three sub-projects that raise the audit to an independence bar: no single wrong component in the chain can produce a false pass (operator, 2026-12-22). The other two are the exporter and statement fidelity.

## Measurements

On workstation (Ryzen 9 7950X, 32 threads, Ubuntu 26.04), 2026-12-22, from the pristine trees of real audit runs, the cache's build directories moved aside, offline under `bwrap --bind / / --dev /dev --proc /proc --unshare-net`, with the release toolchain from `~/.elan`. Population: one machine, two Mathlib revs, every module of the `Mathlib` target. Recorded in `ai-config/docs/knowledge/math-proofs-mathlib-reproducibility.md`.

| Build                                                                         | Result                                                                                                                                                                                                                       |
| ----------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `fc4f59e` (Euclid's pin), v4.36.0, `lake build Mathlib`, `CI` unset, 1,063 s  | 9,117 modules; of the files with suffix `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`: 45,566 of 45,585 identical, 19 differ (10 `.ilean`, 9 `.olean.private`) in 10 modules; every public `.olean` identical |
| the same with `CI=true`, 1,102 s                                              | 45,585 of 45,585 identical; also `.c` 0 of 9,135 and `.ir.sig` 0 of 9,135 differ                                                                                                                                             |
| `d13f23b` (Beal's pin), v4.34.1, `CI=true`, 1,221 s                           | 8,908 modules; 44,537 identical, 3 differ, all from `Mathlib/Combinatorics/SimpleGraph/Walk/Operations`; `.c` 0 of 8,926 and `.ir.sig` 0 of 8,908 differ                                                                     |
| that module rebuilt alone with Lake's `lean` argv, v4.34.1, `CI=true`, 7 runs | runs 1 to 4 identical to the cache; run 5 and `-j 2` another variant; `-j 1` a third                                                                                                                                         |
| that module under v4.36.0 / `fc4f59e`, 12 runs (10 default, `-j 1`, `-j 2`)   | 12 of 12 identical to the cache                                                                                                                                                                                              |
| `.trace` and `*.hash` files, both revs                                        | every `.trace` differs (9,117 and 8,908); `*.hash` 3 and 8 differ, some describing an identical file                                                                                                                         |

Causes, each established by a differential:

- **`CI`.** Mathlib's `says` tactic (`Mathlib/Tactic/Says.lean:91`) runs its verification step when `CI` is set. The extra elaboration consumes hygiene names and creates tactic auxiliary lemmas, so later proof terms carry different binder names and auxiliary-lemma numbers. Ruled out: run-to-run noise (3 runs, 1 hash each), thread count (`-j` 1 to 64, identical), `GITHUB_ACTIONS` (still differs alone). `CI=true` alone reproduces the cache.
- **v4.34.1 equation lemmas.** In `Walk/Operations` only the auto-generated equation lemmas `SimpleGraph.Walk.take.eq_2` and `drop.eq_2` differ between variants: the specialised case lemma against the unfolded fallback. The definition and every theorem the source states are identical in all three. The variant depends on thread scheduling.
- **Files only in the cache.** The 18 modules of the `Cache` library, which the `Mathlib` target does not build; `lake exe cache get` builds that library and its imports locally rather than downloading them.

**What Lean and Lake read.** `strace -f -e trace=openat,…` over `lake build Euclid` (the Euclid solution, workstation, against package builds identical to the `fc4f59e` cache): under `packages/*/.lake/build`, `lean` opened `.olean` (1,605), `.ir` (924) and `.ir.sig` (924) for reading; Lake opened `.trace` (848) and every `*.hash` (848 each); `.olean.private`, `.olean.server`, `.ilean` and `.c` were only `stat`ed. `.ir` is the compiled tactic and metaprogram code that runs during elaboration. Population: one solution build; the challenge build (C3) and the exporter (C11) were not traced.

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

Every other kind is compared, including `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, `.ir.sig` and `.c`. A new kind that appears in a later Mathlib is compared by default.

### 3. The builder

1. **Fetch sources** (network): clone Mathlib at the rev and each package at its manifest commit into a scratch directory under the cache root.
2. **Build** (no network): `lake build Mathlib` under `bwrap --unshare-net`, with `CI=true`, the toolchain binary from the release under `~/.elan/toolchains/`, and `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` removed. It records the sha256 of every compared file now, before any retry: the first-build set.
3. **Fetch the cache** (network, unsandboxed, the same exposure `update_pristine` already accepts): into a second copy of the source tree whose package `.lake/build` directories are absent before the fetch, with `lake exe cache get`. Files `cache get` builds locally rather than downloads (the `Cache` library and its imports) are recorded as such and compared like the rest.
4. **Compare, with retry.** Compare the compared set of both trees. Files on one side only, or zero compared files in total or in any package, fail. For each module whose compared files differ, in dependency order, rebuild it alone with Lake's `lean` argv, the same `--setup` file, `LEAN_PATH` pointing into the source tree, `CI=true`, under `bwrap --unshare-net`, the same argv every attempt, up to 5 attempts, keeping an attempt only when all of its compared files equal the cache's. After the retries, rebuild every module that imports a retried module, in dependency order, and require each to equal the cache: the result is then one consistent build of the pinned source.
5. **Publish.** Write to a temporary directory under the cache root and rename it to `~/.cache/math-proofs/audit-tools/mathlib-src/<rev>/` only after step 4 passes. Delete both scratch trees after publishing and after any failure.

### 4. What is recorded

- `MANIFEST.json`, pinned: rev, toolchain, `"CI": "true"`, each package's name and commit, and the sorted list of each compared file's key and sha256. It holds nothing that varies between runs or machines.
- `BUILD.json`, not pinned: the machine, the first-build set's sha256 (over the sorted key and sha256 list), the retried modules with attempt counts, the dependents rebuilt, the locally built files, and timings.

### 5. The pin

`audits/tools.json` gains a `mathlib` object mapping each rev to `{"toolchain": "<toolchain>", "manifest_sha256": "<64 hex>"}`, reviewed like the toolchain pins.

### 6. The audit check: C18

`C18 Mathlib from source` runs after C2 and before C3; its non-pass stops the run like S0, C1 and C2.

- `error` when the audit's `mathlib_rev` has no pin, the tree is missing, its `MANIFEST.json` does not hash to the pin, the manifest's package commits differ from `pristine/lake-manifest.json`, or a tree file does not match the manifest. The reason names the remedy: `run: make audit-mathlib FAMILY=<family>` and, for a missing pin, the `audits/tools.json` key to add.
- `fail`, naming the package and the file, when a compared file in `pristine/` differs from the manifest, is on one side only, or is a symlink or other non-regular entry, and when the compared set is empty or any package contributes no file.
- `pass` otherwise, with the file count and, from `BUILD.json` when present, the retried-module count in its details.

### 7. The site

A run whose results record C18 renders: `Mathlib <rev>: every Mathlib build file in this run, other than Lake's own bookkeeping, matches a from-source build of the pinned commit with the release <toolchain> (<n> files; <k> modules needed a rebuild to match)`, without the clause after `files` when `<k>` is 0. Runs without C18 render byte-identical to today.

### 8. Failure handling

| Case                                                                             | Result                                                     |
| -------------------------------------------------------------------------------- | ---------------------------------------------------------- |
| Builder: no family, or no `mathlib_rev`/`toolchain` in its `audit.json`          | exit 2                                                     |
| Builder: a package not pinned to a commit                                        | exit 2 before any build                                    |
| Builder: a source or cache fetch fails                                           | exit 3, nothing published                                  |
| Builder: build fails                                                             | exit 1, nothing published                                  |
| Builder: zero compared files, a package with none, or a file on one side only    | exit 1, naming it                                          |
| Builder: a module still differs after 5 attempts, or a rebuilt dependent differs | exit 1, naming the module, the file and both sha256 values |
| C18: no pin, no tree, tree or packages not matching                              | `error`, with the remedy                                   |
| C18: any difference, or an empty set                                             | `fail`, naming the package and file                        |

### 9. Rejected alternatives and a known limitation

- **Use the from-source tree as `pristine/` and skip the cache.** Rejected: at v4.34.1 two builds of the same source can differ, so two machines would audit different bytes; the cache is the shared reference.
- **Compare declarations instead of bytes for v4.34.1.** Rejected (operator, 2026-12-22): it needs a second rule and an exception class; a bounded retry keeps one rule.
- **Limitation:** C5 builds the solution on a `--tmp-overlay` over the pristine packages, so Lake can rebuild a Mathlib module there with bytes C18 never compared (from the C2-verified pinned source). Checking the overlay's upper layer would change C5's pass condition (N1); it is a Backlog row.

## Testing

Unit tests with fixture trees and a fake runner, written red first:

- the compared set includes `.ir.sig`, `.c` and an unknown new suffix, and excludes exactly the five name endings;
- the comparison passes on identical non-empty trees and fails, naming the file, on a changed byte, a file on one side only, a symlink, a non-UTF-8 name, an empty set, and a package with no files;
- the retry passes when the fake runner reproduces the cache on attempt 2 (recording 2 attempts in `BUILD.json`, not in `MANIFEST.json`), fails after exactly 5 non-matching attempts, retries in dependency order, rebuilds every dependent of a retried module, and fails when a rebuilt dependent differs;
- the cache copy's package build directories are absent before the fetch;
- `MANIFEST.json` is byte-identical for two builds that differ only in retries and machine;
- the pins and C18 reach every row of the failure table, and a test pins C18 after C2, before C3, and in `STOP_ON_NOT_PASS`;
- the site sentence renders from recorded fields only, with and without the retry clause, and a run without C18 renders byte-identical to today.

## Requirements

- **R1.** `make audit-mathlib FAMILY=<family>` runs `scripts/audit_mathlib.py`, which imports only the Python standard library and no first-party module, and reads `mathlib_rev` and `toolchain` from `audits/<family>/audit.json`.
- **R2.** The builder takes the packages from Mathlib's own `lake-manifest.json` at `mathlib_rev`, and exits 2 before any build when a package's `rev` is not a 40-character lowercase hex commit.
- **R3.** The builder runs `lake build Mathlib` and every retry under `bwrap` with `--unshare-net`, with `CI=true` in the environment, with the toolchain binary from the release under `~/.elan/toolchains/`, and with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` removed from the environment.
- **R4.** The compared set is every regular file under each package's `.lake/build`, keyed by `<package>/<path below .lake/build>`, except files whose name ends in `.trace`, `.hash`, `.setup.json`, `.c.o.export` or `.rsp`.
- **R5.** The builder fetches the cache with `lake exe cache get` into a second copy of the source tree whose package `.lake/build` directories do not exist before the fetch, compares the compared sets of both trees by sha256, and exits 1 naming the file when a file is on one side only, when the compared set is empty, or when a package contributes no compared file.
- **R6.** For each module whose compared files differ, in dependency order, the builder rebuilds that module alone with Lake's `lean` argv and `--setup` file, with `LEAN_PATH` into the source tree and the same argv on every attempt, up to 5 attempts, keeping an attempt only when all of that module's compared files equal the cache's; it then rebuilds every module that imports a retried module, in dependency order; it exits 1 naming the module, the file and both sha256 values when a module still differs after 5 attempts or a rebuilt dependent differs from the cache.
- **R7.** The builder publishes by renaming a temporary directory under the cache root to `~/.cache/math-proofs/audit-tools/mathlib-src/<rev>/` only after R5 and R6 pass, publishes nothing under that path on any failure, and deletes its scratch trees after success and after failure.
- **R8.** The published `MANIFEST.json` records the rev, the toolchain, `"CI": "true"`, each package's name and commit, and the sorted list of each compared file's key and sha256, and nothing else; `BUILD.json` beside it records the machine, the sha256 of the first-build set before any retry, the retried modules with attempt counts, the rebuilt dependents, the files `cache get` built locally, and timings.
- **R9.** `audits/tools.json` has a `mathlib` object mapping each pinned rev to `{"toolchain": <toolchain>, "manifest_sha256": <64 hex>}`, with entries for `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover/lean4:v4.36.0`) and `d13f23b723b8a846827a245b89c10fc7d3f11612` (`leanprover/lean4:v4.34.1`).
- **R10.** `audit_external.py` runs check `C18` (`Mathlib from source`) after C2 and before C3; `C18` is in `ALWAYS_FIRST` and in `STOP_ON_NOT_PASS`.
- **R11.** C18 reports `error` when `audits/tools.json` has no pin for the audit's `mathlib_rev`, the tree is missing, its `MANIFEST.json` does not hash to the pinned `manifest_sha256`, a manifest package commit differs from `pristine/lake-manifest.json`, or a tree file does not match its manifest hash; the reason ends `run: make audit-mathlib FAMILY=<family>`, and for a missing pin names the `audits/tools.json` key to add.
- **R12.** C18 hashes the compared set (R4) under each package's `.lake/build` in `pristine/` and reports `fail`, naming the package and the file, when a hash differs from the manifest, a file is in only one of the two sets, an entry is a symlink or other non-regular file, the set is empty, or a package contributes no file; otherwise `pass`, with the file count and, when `BUILD.json` is present, the retried-module count in its details.
- **R13.** A run whose results record C18 renders on the audit site `Mathlib <rev>: every Mathlib build file in this run, other than Lake's own bookkeeping, matches a from-source build of the pinned commit with the release <toolchain> (<n> files; <k> modules needed a rebuild to match)`, without `; <k> modules needed a rebuild to match` when `<k>` is 0; a run without C18 renders byte-identical to the renderer on master.
- **V1.** `make audit-mathlib FAMILY=euclid` on `claude` and on workstation: both `BUILD.json` files carry the same first-build sha256, there is no retried module, and both `MANIFEST.json` files are byte-identical; commands, timings and hashes go in the PR body.
- **V2.** `make audit-mathlib FAMILY=beal-385` on both machines publishes a tree on each, with byte-identical `MANIFEST.json` files; each machine's first-build sha256, retried modules and attempt counts go in the PR body.
- **V3.** The Euclid and Beal audits pass with C18 on both machines.
- **V4.** Positive control: with one byte of one downloaded `.olean` and, separately, of one `.ir.sig` in a run's `pristine/` changed, C18 reports `fail` naming that file.
- **V5.** On `claude`, the single-module rebuild of `Mathlib/Combinatorics/SimpleGraph/Walk/Operations` at `d13f23b` with v4.34.1 and `CI=true`, run 20 times with Lake's default argv, matches the cache in at least 10; the count goes in the PR body.
- **N1.** No change to the pass condition of S0 or of C1 to C17.
- **N2.** The only excluded files are R4's five name endings; no path, module or other file kind is excluded or allowed to differ.
- **N3.** `make build` and the repository's own use of `lake exe cache get` are unchanged.
- **N4.** The builder uses no Docker and builds no toolchain; it uses the installed release.
- **N5.** Recorded audit runs under `docs/audits/` are not edited or re-recorded.
