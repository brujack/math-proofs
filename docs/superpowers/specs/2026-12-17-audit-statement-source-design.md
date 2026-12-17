# External proof audit: checking a statement against an independent source

- **Date:** 2026-12-17
- **Status:** Draft
- **Related:** `docs/superpowers/specs/2026-12-16-external-proof-audit-design.md` (the audit tool, its checks S0 and C1 to C13), ADR-0007 (the audit sandbox and publication policy)

## Problem

The Beal audit checks that OpenAI's proof proves OpenAI's statement. It does not check that OpenAI's statement is the Beal conjecture someone else wrote down first. Andrew Sutherland reported that the statement is the same text as Google DeepMind's Formal Conjectures version, but our audit only cites that.

Our `audits/beal-385/Sanity.lean` proves, in C4, that OpenAI's `BealConjecture.bealConjecture` is definitionally equal to a hand-written right-hand side (`beal_unfold`, by `Iff.rfl`), and that right-hand side matches DeepMind's body up to whitespace. But nothing ties it to DeepMind's file: an edit to `Sanity.lean` keeping the right-hand side definitionally equal would still pass C4, and the site says nothing about where the statement came from.

The source must also predate the audited commit, or the comparison cannot show which text came first.

## Measurements (2026-12-17, on `claude`)

| What                                           | Command                                                                                                                                                                                                                                  | Result                                                                                                                                                                                                                                                                                                                                                                              |
| ---------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| The audited commit's date                      | `gh api repos/openai/math/commits/d8a83e95f2784780115951f4e26343f0de305676 --jq .commit.committer.date`                                                                                                                                  | `2026-12-15T07:46:08Z`                                                                                                                                                                                                                                                                                                                                                              |
| DeepMind's file and its history                | `gh api 'repos/google-deepmind/formal-conjectures/commits?path=FormalConjectures/Wikipedia/BealConjecture.lean'`, then each version's `def bealConjecture : Prop :=` block hashed                                                        | 13 commits from 2025-04-26 to 2026-12-17; the `def bealConjecture : Prop :=` form first appears at `a14440d1b227bf4c40b680d025d8e95d33b1cedb` (2025-08-29T08:45:32Z), and its three-line block is byte-identical in all 7 commits from then to `b820680592` (2026-12-17)                                                                                                            |
| The file at `a14440d1`                         | `gh api .../contents/FormalConjectures/Wikipedia/BealConjecture.lean?ref=a14440d1… --jq .content \| base64 -d \| sha256sum`                                                                                                              | `fb88787e7c0c08b4455473f2b9922989a1d583f7113039b6586ad7c8f9cba043`, 68 lines; `import FormalConjectures.Util.ProblemImports` (line 17), `namespace BealConjecture` (line 25), the definition at line 27: `def bealConjecture : Prop := ∀ {A B C x y z : ℕ},` and two lines indented four spaces ending `A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id`, then a blank line and `/--` |
| DeepMind's toolchain and Mathlib at `a14440d1` | `lean-toolchain` and `lake-manifest.json` at that commit                                                                                                                                                                                 | `leanprover/lean4:v4.17.0`, Mathlib `5269898d6a51d047931107c8d72d934d8d5d3753`, not the audited v4.34.1 and `d13f23b`                                                                                                                                                                                                                                                               |
| DeepMind's helper layer                        | the 19 `FormalConjecturesUtil` files and 278 `FormalConjecturesForMathlib` files at `03130077`, grepped for `notation`, `infix`, `macro_rules`, `default_instance` and `instance` touching `^`, `<`, `Insert`, `Singleton`, `gcd` or `ℕ` | none: the hits are attribute syntax, linters, `answer(`, topology, asymptotics and decidability instances                                                                                                                                                                                                                                                                           |
| OpenAI's name                                  | `audits/beal-385/Sanity.lean`, `beal_unfold`                                                                                                                                                                                             | `BealConjecture.bealConjecture`, the same fully qualified name as DeepMind's                                                                                                                                                                                                                                                                                                        |
| Committers and ancestry | `gh api repos/google-deepmind/formal-conjectures/commits/a14440d1… --jq .commit.committer`, the same for `openai/math@d8a83e95`, and `gh api .../compare/a14440d1…...main` | `a14440d1`: committer `GitHub`, `2025-08-29T08:45:32Z`, signature verified; `d8a83e95`: committer `GitHub`, `2026-12-15T07:46:08Z` (`git log --format=%cI` in the clone prints `2026-12-14T23:46:08-08:00`, and for `a14440d1` `2025-08-29T09:45:32+01:00`: offsets differ per commit); `a14440d1` is `behind_by 0` of `main`, the default branch |
| OpenAI's challenge file | the run's `pristine/ComparatorChallenges/Beal.lean`, header and definition block | header `Copyright 2025 The Formal Conjectures Authors.` … `This file was modified.`; its `def bealConjecture : Prop :=` block is byte-identical to DeepMind's at `a14440d1` (cut by the R7 rule, both blocks hash to `95e8d3df8d6e7990a9e446af1c54f3bb07ce05b2f6f0787340910d4bfbfbbdbd`) |

Populations: one DeepMind file over its 13-commit history, against the one Beal comparator; the helper-layer grep covers DeepMind's `03130077` (297 files) and, repeated on the pinned `a14440d1`, its 49 `FormalConjectures/Util` and `FormalConjectures/ForMathlib` files (one hit, `Answer.lean:42`, an elaborator for `answer(`, which the body does not use). The FLT comparator's statement is Mathlib's own `FermatLastTheorem` on both sides and is out of scope (N2).

## Design

### What C14 proves, and what it does not

C14 proves three facts about a source pinned in `audit.json`: its commit is in the source repository's default-branch history, that commit was committed before the audited commit, and the source's definition block is byte-identical to the definition block in the audited comparator's pinned challenge file. The page then says "the audited statement is the source's text, verbatim, committed earlier". C14 runs no Lean. It does not prove the text means today what it meant under the source's own 2025 toolchain and Mathlib, and commit dates are set by whoever commits; the record names the committer, so a `GitHub` committer (a web merge, where GitHub set the date) reads differently from a self-set one.

### Reviewed input

`audit.json` gains an optional `statement_sources` list. Each entry has six fields, all required:

- `repo`: validated exactly as the audited `repo` field is;
- `commit`: 40 lowercase hex;
- `path`: a relative path of plain components, validated like the targets paths;
- `sha256`: 64 lowercase hex, the file's SHA-256 at `commit`;
- `definition`: the exact header text that starts the definition, here `def bealConjecture : Prop :=`;
- `comparator`: the `name` of the comparator whose pinned challenge holds the audited definition, here `Beal`.

A change to `statement_sources` is a reviewed change like the rest of `audit.json`.

### Fetch

The fetch step fetches each source as it fetches the audited repo: a fresh blobless clone at `commit` into `<run>/sources/<index>/` (`<index>` counts entries from 0), with the existing clone helper, then `git cat-file blob <commit>:<path>` copied to `<run>/sources/<index>.lean`. No cache is added. Fetch failure is a setup error (exit 3), as for the audited repo.

### C14: statement source

C14 is in `ALWAYS_FIRST`, right after C1, and is gated on C1 passing; `make audit-pins` runs it too, after C1, so checking a bumped pin costs seconds, not a C2-to-C4 build. It reads only the source clone, the copied source file, the audited repo's clone and one file under `pristine/`: the named comparator's challenge, which it re-hashes against that comparator's `challenge_sha256` itself rather than trusting C1's earlier read. It runs on the host, like C1, since it executes no code from either repository (only `git` and file reads). For each entry, in order, the first failure being the entry's reason:

1. `sources/<index>.lean` hashes to `sha256`, else `fail` with reason `<path>: sha256 mismatch: expected <sha256>, got <actual>`.
2. `git -C sources/<index> merge-base --is-ancestor <commit> refs/remotes/origin/HEAD` exits 0, else `fail` with reason `<path>: <commit[:8]> is not on the default branch of <repo>`. A commit GitHub serves only as a pull-request head fails here.
3. The source commit's committer time (`git log -1 --format=%ct`, seconds since the epoch) is earlier than the audited commit's in the audited clone, else `fail` with reason `<path>: committed <source date> is not before the audited commit <audited date>`. Every date C14 prints is that instant in UTC, as `YYYY-MM-DD`; `%cI` is not used, since it carries the committer's own offset (`2025-08-29T09:45:32+01:00` for the pin).
4. The challenge, `pristine/<challenge>`, hashes to the comparator's `challenge_sha256`, else `fail` with reason `<challenge path>: sha256 mismatch: expected <challenge_sha256>, got <actual>`. The definition block is cut from each file by the same rule: from the start of the line containing `definition`, through each following line while it is non-empty and begins with a space. Exactly one occurrence in each file and a non-empty block, else `fail` with reason `<file>: definition not found` or `<file>: definition not unique`, where `<file>` is the source `path` or the challenge path.
5. The two blocks are equal as bytes, else `fail` with reason `<path>: definition differs from <challenge path> at line <n>` (the first differing line of the block, counted from 1).

A passing entry's detail is `statement text identical to <owner>/<name> @ <commit[:8]>, committed <YYYY-MM-DD> by <committer name>, before the audited commit (<YYYY-MM-DD>)`. C14 with no `statement_sources` passes with detail `no independent statement source`.

### Publication

C14 reads no solution file and only public, pinned text, so its `detail` and `reason` publish like those of S0 and C1 to C4: `make audit-record` adds C14 to the checks whose detail is kept, and copies each `sources/<index>.lean` into the record as `sources/<index>.lean.txt` (the `.txt` suffix keeps stage 1's no-stray-`.lean` rule intact; the source is a third party's public text, Apache-2.0, its licence header kept). ADR-0007 decision 7 is amended to name C14 beside S0 to C4. The family page shows each entry's detail linked to `<repo without .git>/blob/<commit>/<path>`, or its failure reason, or `no independent statement source`.

### Limits

The block rule cuts at line boundaries and compares bytes, so a source that states the same definition with different whitespace, a different `open`, or under a different header fails C14 rather than passing on meaning; such a source is out of scope (N3). C14 says nothing about the FLT comparator (N2).

## Testing

Unit tests with the existing fake tools and fixture git repositories: a matching source passes with the full detail line; a hash mismatch (both digests in the reason), a commit only reachable from a non-default ref, a source committed after the audited commit, a missing and a duplicate definition in either file, and a one-byte difference (reason names the line) each fail with their reason; no sources passes with `no independent statement source`; the block rule stops at a blank line and at an unindented line; the date gate compares instants across commits with different UTC offsets (a source at `T05:00Z` against an audited commit at `T07:46Z` that `%cI` would write as the previous day at `-08:00`) and prints UTC dates; and one test reads the real `audits/beal-385/audit.json` and asserts the R11 entry, so dropping it cannot pass unnoticed. A real run is V1; V2 runs C14's own code on edited copies.

## Requirements

- **R1.** `audit.json` accepts an optional `statement_sources` list whose entries each have exactly the fields `repo`, `commit`, `path`, `sha256`, `definition` and `comparator`; any other field, a missing field, a `repo` the audited `repo` field's validation refuses, a `commit` that is not 40 lowercase hex, a `sha256` that is not 64 lowercase hex, a `path` with an empty, `.` or `..` component, an empty `definition`, or a `comparator` that names no comparator in the file is a setup error (exit 3).
- **R2.** The fetch step makes a blobless clone of each source's `repo` at `commit` into `<run>/sources/<index>/` (`<index>` counting entries from 0) with the same clone helper as the audited repo, and copies `git cat-file blob <commit>:<path>` to `<run>/sources/<index>.lean`; a failed clone or a missing blob is a setup error (exit 3); nothing is written outside the run directory.
- **R3.** C14 is in `ALWAYS_FIRST` immediately after C1, gated on C1 passing, and `make audit-pins` runs C1 and then C14; C14 runs no Lean and no code from either repository, reads no file under `sol/`, and reads exactly one file under `pristine/`, the named comparator's challenge, failing with reason `<challenge path>: sha256 mismatch: expected <challenge_sha256>, got <actual>` when it does not hash to that comparator's `challenge_sha256`.
- **R4.** C14 fails an entry with reason `<path>: sha256 mismatch: expected <sha256>, got <actual>` when `sources/<index>.lean` does not hash to its `sha256`.
- **R5.** C14 fails an entry with reason `<path>: <first 8 hex of commit> is not on the default branch of <repo>` when `git merge-base --is-ancestor <commit> refs/remotes/origin/HEAD` in the source clone exits non-zero.
- **R6.** C14 fails an entry with reason `<path>: committed <source date> is not before the audited commit <audited date>` unless the source commit's committer time (`git log -1 --format=%ct`) is strictly less than the audited commit's; every date C14 prints is that instant in UTC as `YYYY-MM-DD`.
- **R7.** C14 cuts a definition block from the source file and from the named comparator's challenge file by one rule (from the start of the line containing `definition`, through each following line while it is non-empty and begins with a space) and fails with reason `<file>: definition not found` when `definition` does not occur or the block is empty and `<file>: definition not unique` when it occurs more than once, `<file>` being the source `path` or the challenge path.
- **R8.** C14 fails an entry with reason `<path>: definition differs from <challenge path> at line <n>` when the two blocks differ as bytes, `<n>` being the first differing line counted from 1.
- **R9.** A passing entry's detail is `statement text identical to <owner>/<name> @ <first 8 hex of commit>, committed <YYYY-MM-DD> by <committer name>, before the audited commit (<YYYY-MM-DD>)`; C14 with no entries passes with detail `no independent statement source`.
- **R10.** `make audit-record` keeps C14's `detail` and `reason` unredacted, as it does for S0 and C1 to C4, and copies each `sources/<index>.lean` into the recorded run as `sources/<index>.lean.txt`; the family page shows each entry's detail linked to `<repo without .git>/blob/<commit>/<path>`, or its failure reason, or `no independent statement source`.
- **R11.** `audits/beal-385/audit.json` carries one source: `repo` `https://github.com/google-deepmind/formal-conjectures`, `commit` `a14440d1b227bf4c40b680d025d8e95d33b1cedb`, `path` `FormalConjectures/Wikipedia/BealConjecture.lean`, `sha256` `fb88787e7c0c08b4455473f2b9922989a1d583f7113039b6586ad7c8f9cba043`, `definition` `def bealConjecture : Prop :=`, `comparator` `Beal`; a unit test reads the committed file and asserts this entry.
- **R12.** ADR-0007 decision 7 names C14 beside S0 to C4 as a check whose details are published.
- **V1.** A full beal-385 run from master has C14 `pass`, and the published page shows `statement text identical to google-deepmind/formal-conjectures @ a14440d1, committed 2025-08-29 by GitHub, before the audited commit (2026-12-15)`.
- **V2.** On a copy of the V1 run directory, C14's own code (called from Python with a scratch config, never through `make audit`, which would re-fetch) fails with the R8 reason when the copied source's block has `2 < z` changed to `3 < z`, fails with the R8 reason when only one space is added inside the block, and fails with the R5 reason when the scratch config pins the unmerged pull-request commit `a82c7876a111339dcd825d014fb2efce3fe3ad65`.
- **N1.** C14 elaborates nothing: no Lean, no Lake, no sandbox step.
- **N2.** No statement source for the FLT comparator.
- **N3.** No normalisation of whitespace, notation or `open` context before the byte comparison, and no Lean lexer or parser in Python.
- **N4.** No cache directory outside the run directory for statement sources.

## Multi-Lens Review

Reviewed at commit: `4c94189` (round 1, before the revision above)

### Goal-Fit

Finding: Worth building (C14 can fail where today nothing ties `beal_unfold` to DeepMind; output in `results.json`, the recorded run and the page). But the pinned commit `03130077` is dated 2026-12-17, after the audited commit (2026-12-15), so it cannot show which text came first; the definition is byte-identical at `a14440d1b2` (2025-08-29), `6fbb54f24c` and `c4b670b480`. Pin a commit before the audited one and show its date. Also: "identical" overstates `Iff.rfl`.
Assumption: no uncertain assumption found (checked: helper layer has no relevant notation; DeepMind's Mathlib at `03130077` is the audited `d13f23b`; the run directory is bound at `/w`, so the wrapper is visible).
Disposition: Addressed (operator, 2026-12-17: "accept all"): pinned `a14440d1` (2025-08-29), date shown on the page, wording "definitionally equal"; the Measurements now record DeepMind's 2025 toolchain and Mathlib at that commit.

### Ergonomics

Finding: (1) "no writable bind, exactly as C4" contradicts itself: C4 runs with `pristine/.lake/build` and `pristine/.lake/config` writable. (2) False premise: the fetch step keeps no cache; `fetch_src` clones fresh into the run directory. (3) Failure output: keep the full log published (`RECORD_LOGGED`), print expected and actual digests on a hash mismatch. (4) The source `repo` rule was stricter than the audited `repo` rule; a source on a family without `sanity` has no imports. (5) A dropped entry would pass as "no statement sources"; test the real `audit.json` and show "no independent statement source".
Assumption: a warm read-only `lake env lean` in `pristine/` after C4 writes nothing; unmeasured.
Disposition: Addressed (operator, 2026-12-17: "accept all"): C4's writable set adopted, so the assumption no longer bears; fetch into the run directory, no cache (N5); full log published; digests in the reason; `repo` validated as the audited `repo`; `sanity` required; a test asserts the R11 entry; the no-source wording.

### Risk

Finding: R7 required `does not depend on any axioms`, but `beal_unfold`, the same shape, prints `[propext, Classical.choice, Quot.sound]` in the stopped run's C4 log, so V1 would fail every time; judge axioms as C4 does, which also catches `sorryAx` (a `sorry` body exits 0). "Identical" overclaims definitional equality; add a definitionally-equal control to V2. ADR-0007 decision 7 and `RECORD_PUBLIC` name only S0 to C4.
Assumption: `FormalConjecturesUtil` adds no notation or instance changing `^`, `<`, `{A, B, C}` or `Finset.gcd`; settled by grepping it and `FormalConjecturesForMathlib` (Measurements: none).
Disposition: Addressed (operator, 2026-12-17: "accept all"): R7 judges axioms against the three permitted ones with no other output; V2 has both controls; R12 amends ADR-0007; the helper-layer grep is recorded.

### Adversarial Spec Review (comparison/judge designs only)

N/A — C14 is a pass/fail check judged by the Lean kernel (`Iff.rfl`) and a fixed axiom rule, with no judge model and no arms to compare; V2 measures both directions (a real change fails, a definitionally equal edit passes).

## Multi-Lens Review, round 2

Reviewed at commit: `7b82212` (the Lean definitional-equality design; this round's dispositions replaced it with the byte comparison above)

### Goal-Fit

Finding: GitHub serves pull-request head commits from anyone, and the clone helper accepts them: the unmerged `a82c7876a111339dcd825d014fb2efce3fe3ad65` (`refs/pull/10737/head`, a third-party author) checks out detached with HEAD equal to the pin, so a backdated PR commit would render as "DeepMind @ … 2025". Require ancestry of the default branch and record the committer. Both definition blocks are byte-identical, so a byte comparison proves more than definitional equality.
Assumption: DeepMind's 2025 body means under the audited Mathlib what it meant under its own (`5269898d`, v4.17.0); settle by diffing `Finset.gcd`, `insert` and `Nat` order definitions across the two revs.
Disposition: Addressed (operator, 2026-12-17: "C14 choose 1"): R5 requires ancestry of `refs/remotes/origin/HEAD`; R9 records the committer; the design claims identical text and states it says nothing about meaning under the 2025 Mathlib, so the assumption no longer bears.

### Ergonomics

Finding: V2 cannot run through the tool (a new run re-fetches, so the fail arm would pass on R4's hash mismatch); exit-0 failures would carry an empty reason; dropping the source's `open` lines limits future sources. Probed the defeq arm on v4.34.1 in bwrap: `2 < z` against `3 ≤ z` passed with no axioms, `3 < z` failed with `error: Type mismatch`.
Assumption: `Iff.rfl` accepts `2 < z` against `3 ≤ z`; settled by that probe.
Disposition: Addressed (operator, 2026-12-17: "C14 choose 1"): V2 names its harness (C14's code on a copy of the V1 run directory, never `make audit`) and requires the R5 and R8 reasons; with no Lean step the exit-0 cases are gone; the `open` limit is stated (Limits, N3).

### Risk

Finding: no false-PASS path and no effect on C13 or C5, but the Lean pipeline proves a weaker claim than a byte comparison of the two hash-pinned blocks, and "came first" was displayed, not gated.
Assumption: future sources are byte-identical to their challenges; uncertain only for later families.
Disposition: Addressed (operator, 2026-12-17: "C14 choose 1"): byte comparison (R7, R8), a date gate (R6), no Lean (N1); a non-identical source fails, which the Limits state.

### Adversarial Spec Review (comparison/judge designs only)

N/A — C14 compares two pinned files byte for byte and two git facts; no judge, no arms.

## Multi-Lens Review, round 3

Reviewed at commit: `c0aff1e` (the byte-comparison design)

### Goal-Fit

Finding: worth building, the cheapest mechanism for the claim. R3 forbade reading `pristine/`, but the file C1 verifies is `pristine/ComparatorChallenges/Beal.lean`; `%cI` carries per-commit offsets, so string comparison and printed dates are wrong without normalisation. Probed: `origin/HEAD` exists in a blobless clone; `a14440d1` is an ancestor, the PR commit `a82c7876` is not (exit 1) though it checks out through promisor fetch.
Assumption: no uncertain assumption found (V2's R5 arm depends on GitHub continuing to serve PR-head objects; a test-harness dependency, not a design one).
Disposition: Addressed (operator, 2026-12-17: "looks good"): R3 reads exactly the challenge and re-hashes it; R6 compares `%ct` instants and prints UTC dates.

### Ergonomics

Finding: the same R3 contradiction; the spec did not place C14 in `ALWAYS_FIRST` or the prerequisites, so `CHECKS=C14` would still cost a C2-to-C4 run and `make audit-pins` never reached it; the `%cI` dates.
Assumption: whether R3's `pristine/` ban was a real requirement or a leftover; it was a leftover of moving C14 to the host.
Disposition: Addressed (operator, 2026-12-17: "looks good"): C14 joins `ALWAYS_FIRST` after C1 and `make audit-pins` runs C1 and C14 (R3).

### Risk

Finding: the same two defects (dates; R3). Probed clean: ancestry gate refuses PR and fork commits, tags are never consulted, clone hooks are only samples and `GIT_EXTRA_ENV` nulls global and system config, the pinned hash and single definition occurrence hold, no ADR-0007 conflict. C14's git calls may fetch lazily from the promisor remote, so C14 runs on the host but is not offline.
Assumption: no uncertain assumption found after measuring the date offsets.
Disposition: Addressed (operator, 2026-12-17: "looks good"): R6 and the date unit test.

### Adversarial Spec Review (comparison/judge designs only)

N/A — byte comparison of two pinned files and two git facts; no judge, no arms.

### Stopping

Round 3's findings were wording and plumbing in text round 2 wrote (which file C14 reads, how dates compare, where C14 sits in the check order), all three lenses converged on them, and each round removed mechanism (round 2 dropped the Lean pipeline). Both stop signals agree; no round 4.
