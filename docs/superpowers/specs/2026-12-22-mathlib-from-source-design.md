# Mathlib Built From Source, Checked Against the Downloaded Cache — Design

**Date:** 2026-12-22
**Status:** Draft
**Decision record:** ADR-0008 (proof claims are measured, not asserted)
**Builds on:** `docs/superpowers/specs/2026-12-21-source-toolchain-stage2-design.md` (release parity for the Lean library) and ADR-0007 (external proof audit)

## Problem

Every audit fetches Mathlib's build artifacts with `lake exe cache get` (`scripts/audit_external.py` `update_pristine`, line 1667). No check compares them with a build from source. The kernels re-check every proof in the exports, so a corrupted proof in the cache would be caught. A changed **definition** would not: the challenge (C3) and the solution (C5 onward) both build on the same downloaded Mathlib, so a changed definition of `Nat.Prime`, or of the `FermatLastTheorem` the Beal audit's second challenge states, changes what both sides mean, and every check still passes.

This is the first of three sub-projects that raise the audit to an independence bar: no single wrong component in the chain can produce a false pass (operator, 2026-12-22). The other two are the exporter and statement fidelity.

## Measurements

All on workstation (Ryzen 9 7950X, 32 threads, Ubuntu 26.04), 2026-12-22, from the pristine trees of real audit runs, the cache's build directories moved aside, offline under `bwrap --bind / / --dev /dev --proc /proc --unshare-net`, with the release toolchain from `~/.elan`. Population: one machine, two Mathlib revs, every module of the `Mathlib` target. Recorded in `ai-config/docs/knowledge/math-proofs-mathlib-reproducibility.md`.

| Build                                                                         | Result                                                                                                                                              |
| ----------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------- |
| `fc4f59e` (Euclid's pin), v4.36.0, `lake build Mathlib`, `CI` unset, 1,063 s  | 9,117 modules; 45,566 of 45,585 library files identical; 19 differ (10 `.ilean`, 9 `.olean.private`) in 10 modules; every public `.olean` identical |
| the same with `CI=true`, 1,102 s                                              | 45,585 of 45,585 identical                                                                                                                          |
| `d13f23b` (Beal's pin), v4.34.1, `CI=true`, 1,221 s                           | 8,908 modules; 44,537 identical, 3 differ, all from `Mathlib/Combinatorics/SimpleGraph/Walk/Operations`                                             |
| that module rebuilt alone with Lake's `lean` argv, v4.34.1, `CI=true`, 7 runs | runs 1 to 4 identical to the cache; run 5 and `-j 2` another variant; `-j 1` a third                                                                |
| that module under v4.36.0 / `fc4f59e`, 12 runs (10 default, `-j 1`, `-j 2`)   | 12 of 12 identical to the cache                                                                                                                     |

Causes, each established by a differential:

- **`CI`.** Mathlib's `says` tactic (`Mathlib/Tactic/Says.lean:91`) runs its verification step when `CI` is set. The extra elaboration consumes hygiene names and creates tactic auxiliary lemmas, so later proof terms carry different binder names and auxiliary-lemma numbers. Ruled out: run-to-run noise (3 runs, 1 hash each), thread count (`-j` 1 to 64, identical), `GITHUB_ACTIONS` (still differs alone). `CI=true` alone reproduces the cache.
- **v4.34.1 equation lemmas.** In `Walk/Operations` only the auto-generated equation lemmas `SimpleGraph.Walk.take.eq_2` and `drop.eq_2` differ between variants: the specialised case lemma against the unfolded fallback. The definition and every theorem the source states are identical in all three. The variant depends on thread scheduling.
- **Files only in the cache.** 90 files: the 18 modules of the `Cache` library, which the `Mathlib` target does not build.

## Design

### 1. The builder

`make audit-mathlib MATHLIB=<rev> TOOLCHAIN=<toolchain>` runs `scripts/audit_mathlib.py` (standard library only, no first-party import, like `scripts/audit_toolchain.py`).

1. **Inputs.** A Mathlib rev, a toolchain, and a Lake manifest (`lake-manifest.json` from an audit run's `pristine/`). Every package in the manifest must be pinned to a 40-hex commit; otherwise it refuses before any network access.
2. **Fetch.** Clones each package at its pinned commit into a scratch tree. This is the only step with network access.
3. **Build.** `lake build Mathlib Cache` under `bwrap --unshare-net`, with `CI=true`, the release toolchain from `~/.elan`, and `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` stripped. `Cache` is built so that every file `lake exe cache get` downloads has a counterpart.
4. **Compare, with retry.** Fetches the cache into a separate copy of the tree and compares every library file (suffixes `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`) of every package by sha256. For each module whose files differ, it rebuilds that module alone with Lake's `lean` argv, up to 5 attempts, keeping an attempt only when all of the module's library files equal the cache's. After any retry it re-hashes every module that imports a retried module and refuses if one changed. It refuses when any module still differs after 5 attempts, or when any library file exists on one side only.
5. **Publish.** Writes to a temporary directory under the cache root and renames it to `~/.cache/math-proofs/audit-tools/mathlib-src/<rev>/` only after every check passes. `MANIFEST.json` records the rev, the toolchain, `CI=true`, each package's name and commit, each library file's relative path and sha256, and each retried module with its attempt count.

### 2. The pin

`audits/tools.json` gains a `mathlib` object keyed by rev: `{"<rev>": {"toolchain": "<toolchain>", "manifest_sha256": "<64 hex>"}}`. A change to it is reviewed like the toolchain pins.

### 3. The audit check: C18

`C18 Mathlib from source` runs after C2 and before C3, and its non-pass stops the run like S0, C1 and C2.

- It requires the tree for the audit's `mathlib_rev`, verifies that its `MANIFEST.json` hashes to the pinned `manifest_sha256`, and re-hashes the tree against the manifest.
- It hashes every library file under each package's `.lake/build` in `pristine/` and compares the set and every hash with the manifest.
- **`fail`:** a hash differs, a file is on one side only, or an entry is a symlink or other non-regular file.
- **`error`:** no tree, no pin, or a tree that does not match its manifest or pin.
- Its details record the file count and the retried modules from the manifest; never file contents.

### 4. The site

A run whose results record C18 renders one sentence: `Mathlib <rev>: every library file downloaded from the Mathlib cache matches a from-source build (<n> files; <k> modules needed a rebuild to match)`, with the clause after `files` omitted when `<k>` is 0. Runs without C18 render as today.

### 5. Failure handling

| Case                                                             | Result                                              |
| ---------------------------------------------------------------- | --------------------------------------------------- |
| Builder: a package not pinned to a commit                        | exit 2 before any network access                    |
| Builder: build fails                                             | exit 1, nothing published                           |
| Builder: a module differs after 5 attempts                       | exit 1, naming the module, the file and both hashes |
| Builder: a file on one side only                                 | exit 1, naming the file and the side                |
| Builder: cache fetch fails                                       | exit 3, nothing published                           |
| C18: tree missing, unpinned, or not matching its pin or manifest | `error`                                             |
| C18: any difference                                              | `fail`, naming the module and the file              |

## Testing

Unit tests with fixture trees and a fake runner, written red first:

- the comparison passes on identical trees and fails, naming the file, on a changed byte, on a file in the cache only, on a file in the tree only, on a symlink, and on a non-UTF-8 name;
- the retry passes when the fake runner reproduces the cache on attempt 2 and records 2 attempts, fails after exactly 5 non-matching attempts, and refuses when a dependent module changes;
- the pins refuse a mismatched `manifest_sha256`, a missing pin, and a package not pinned to a commit;
- C18 reaches `pass`, `fail` and `error`, and a test pins its place after C2 and before C3 and its stop-on-non-pass;
- the site sentence renders from recorded fields only, with and without the retry clause, and a run without C18 renders byte-identical to today.

## Requirements

- **R1.** `make audit-mathlib MATHLIB=<rev> TOOLCHAIN=<toolchain>` runs `scripts/audit_mathlib.py`, which imports only the Python standard library and no first-party module.
- **R2.** The builder refuses, with exit 2 and before any network access, a Lake manifest in which any package's `rev` is not a 40-character lowercase hex commit.
- **R3.** The builder runs `lake build Mathlib Cache` under `bwrap` with `--unshare-net`, with `CI=true` in the environment, with the toolchain binary taken from the release under `~/.elan/toolchains/`, and with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` removed from the environment.
- **R4.** The builder compares, by sha256, every file ending in `.olean`, `.olean.private`, `.olean.server`, `.ilean` or `.ir` under every package's `.lake/build` with the file at the same relative path in a separate copy fetched by `lake exe cache get`, and exits 1 naming the file and the side when a file exists on one side only.
- **R5.** For each module whose library files differ, the builder rebuilds that module alone with Lake's `lean` argv up to 5 attempts, keeps an attempt only when all of that module's library files equal the cache's, exits 1 naming the module, the file and both sha256 values when a module still differs after 5 attempts, and after any retry exits 1 when the library files of any module that imports a retried module changed.
- **R6.** The builder publishes by renaming a temporary directory under the cache root to `~/.cache/math-proofs/audit-tools/mathlib-src/<rev>/` only after R4 and R5 pass; on any failure nothing is published under that path.
- **R7.** The published `MANIFEST.json` records the Mathlib rev, the toolchain, `"CI": "true"`, each package's name and commit, each library file's relative path and sha256, and each retried module with its attempt count.
- **R8.** `audits/tools.json` has a `mathlib` object mapping each pinned rev to `{"toolchain": <toolchain>, "manifest_sha256": <64 hex>}`, with entries for `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover/lean4:v4.36.0`) and `d13f23b723b8a846827a245b89c10fc7d3f11612` (`leanprover/lean4:v4.34.1`).
- **R9.** `audit_external.py` runs check `C18` (`Mathlib from source`) after C2 and before C3; `C18` is in `ALWAYS_FIRST` and in `STOP_ON_NOT_PASS`.
- **R10.** C18 reports `error` when the tree for the audit's `mathlib_rev` is missing, when `audits/tools.json` has no pin for that rev, when the tree's `MANIFEST.json` does not hash to the pinned `manifest_sha256`, or when a tree file does not match its manifest hash.
- **R11.** C18 hashes every library file (R4's five suffixes) under each package's `.lake/build` in `pristine/` and reports `fail`, naming the module and the file, when any hash differs from the manifest, when a file is in only one of the two sets, or when an entry is a symlink or other non-regular file; otherwise it reports `pass` with the file count and the manifest's retried modules in its details.
- **R12.** A run whose results record C18 renders on the audit site the sentence `Mathlib <rev>: every library file downloaded from the Mathlib cache matches a from-source build (<n> files; <k> modules needed a rebuild to match)`, without `; <k> modules needed a rebuild to match` when `<k>` is 0; a run without C18 renders byte-identical to the renderer on master.
- **V1.** `make audit-mathlib` for `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with `leanprover/lean4:v4.36.0` on `claude` and on workstation gives byte-identical `MANIFEST.json` files with no retried module; the commands, timings and hashes go in the PR body.
- **V2.** `make audit-mathlib` for `d13f23b723b8a846827a245b89c10fc7d3f11612` with `leanprover/lean4:v4.34.1` on both machines gives the same file hashes in both `MANIFEST.json` files; the retried modules and attempt counts of each go in the PR body.
- **V3.** The Euclid and Beal audits pass with C18 on both machines.
- **V4.** Positive control: with one byte of one downloaded `.olean` in a run's `pristine/` changed, C18 reports `fail` naming that file.
- **N1.** No change to the pass condition of S0 or of C1 to C17.
- **N2.** No exception list: no allowed path, module or file kind may differ between the cache and the tree.
- **N3.** `make build` and the repository's own use of `lake exe cache get` are unchanged.
- **N4.** The builder uses no Docker and builds no toolchain; it uses the installed release.
- **N5.** Recorded audit runs under `docs/audits/` are not edited or re-recorded.
