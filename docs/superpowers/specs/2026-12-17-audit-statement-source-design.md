# External proof audit: checking a statement against an independent source

- **Date:** 2026-12-17
- **Status:** Draft
- **Related:** `docs/superpowers/specs/2026-12-16-external-proof-audit-design.md` (the audit tool, its checks S0 and C1 to C13), ADR-0007 (the audit sandbox and publication policy)

## Problem

The Beal audit checks that OpenAI's proof proves OpenAI's statement. It does not check that OpenAI's statement is the Beal conjecture someone else wrote down first. Andrew Sutherland reported that the statement is the same text as Google DeepMind's Formal Conjectures version, but our audit only cites that.

Our `audits/beal-385/Sanity.lean` proves, in C4, that OpenAI's `BealConjecture.bealConjecture` is definitionally equal to a hand-written right-hand side (`beal_unfold`, by `Iff.rfl`), and that right-hand side matches DeepMind's body up to whitespace. But nothing ties it to DeepMind's file: an edit to `Sanity.lean` that changed the right-hand side would still pass C4, and the site says nothing about where the statement came from.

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
| What C4 prints for the same shape              | `grep axioms logs/C4.log` of the stopped beal-385 run                                                                                                                                                                                    | `'beal_unfold' depends on axioms: [propext, Classical.choice, Quot.sound]`: `Finset.gcd` reaches all three                                                                                                                                                                                                                                                                          |

Populations: one DeepMind file over its 13-commit history, against the one Beal comparator; the helper-layer grep covers DeepMind's `03130077` (297 files) and, repeated on the pinned `a14440d1`, its 49 `FormalConjectures/Util` and `FormalConjectures/ForMathlib` files (one hit, `Answer.lean:42`, an elaborator for `answer(`, which the body does not use). The FLT comparator's statement is Mathlib's own `FermatLastTheorem` on both sides and is out of scope (N2).

## Design

### What C14 proves, and what it does not

C14 proves that DeepMind's definition body, as written at a commit dated before the audited commit, elaborates under the audited toolchain and Mathlib to a proposition definitionally equal to OpenAI's `BealConjecture.bealConjecture`. It does not prove the two texts are identical (`Iff.rfl` accepts any definitionally equal body), and it reads DeepMind's body under the audited Mathlib, not under DeepMind's own 2025 Mathlib. The body uses only `ℕ`, `≠`, `<`, `^`, `+`, `=`, `Finset.gcd`, `{A, B, C}` and `id`, and the helper-layer grep found no notation or instance changing them.

### Reviewed input

`audit.json` gains an optional `statement_sources` list. Each entry has six fields, all required:

- `repo`: validated exactly as the audited `repo` field is (an `https://` URL; beal-385's own is `https://github.com/openai/math.git`);
- `commit`: 40 lowercase hex;
- `path`: a relative path of plain components, validated like the targets paths;
- `sha256`: 64 lowercase hex, the file's SHA-256 at `commit`;
- `definition`: the exact header text that starts the definition, here `def bealConjecture : Prop :=`;
- `constant`: the audited constant it must equal, a dotted Lean name (the tool's `DOTTED` pattern), here `BealConjecture.bealConjecture`. Whether it names a real constant is decided by Lean in C14.

A family with `statement_sources` must have `sanity`, since C14 takes its imports from `Sanity.lean`. A change to `statement_sources` is a reviewed change like the rest of `audit.json`.

### Fetch

The fetch step fetches each source as it fetches the audited repo: a fresh blobless clone at `commit` into `<run>/sources/<index>/` (`<index>` counts entries from 0), with the existing clone helper, then `git cat-file blob <commit>:<path>` copied to `<run>/sources/<index>.lean`. No cache is added. Fetch failure is a setup error (exit 3), as for the audited repo.

### C14: statement source

C14 runs after C4, in `pristine/`, before C5, gated on C3 and C4 passing: no solution file exists yet, so only reviewed input, Mathlib, the challenge and the source text are read. For each entry:

1. `sources/<index>.lean` hashes to `sha256`, else `fail` with reason `<path>: sha256 mismatch: expected <sha256>, got <actual>`, so bumping a pin is a copy of the printed digest.
2. The definition body is extracted: the rest of the line after the single occurrence of `definition`, then each following line while it is non-empty and begins with a space. Exactly one occurrence and a non-empty body, else `fail` with reason `<path>: definition not found` or `<path>: definition not unique`.
3. `sources/<index>.Check.lean` is generated: the `import` lines of the family's `Sanity.lean`, the line `theorem audit_statement_source_<index> : <constant> ↔ (`, the body lines, the line `) := Iff.rfl`, and the line `#print axioms audit_statement_source_<index>`. The closing parenthesis has its own line so a trailing `--` comment in the body cannot swallow it.
4. The generated file is elaborated with `lake env lean` in the audit sandbox, in `pristine/`, with C4's writable set (`pristine/.lake/build` and `pristine/.lake/config`), exactly as C4 elaborates `Sanity.lean`. It passes only on exit 0 and the output judged as C4 judges its axiom lines: exactly one axioms line for `audit_statement_source_<index>`, every axiom in `propext`, `Classical.choice`, `Quot.sound`, and no other output line. Otherwise it fails with the first error line as reason; the full log is kept.

DeepMind's file itself is never elaborated: it imports DeepMind's own libraries, which are not Mathlib. Only the extracted body is, inside a theorem statement, so the source's attributes, docstrings and other declarations never run, and Lean, not a Python lexer, decides what the text means. A body containing `sorry` elaborates with a warning and exit 0, and the axiom judgement fails it on `sorryAx`.

C14 with no `statement_sources` passes with detail `no independent statement source`.

### Publication

C14 reads no solution file, so its `detail`, `reason` and log publish like those of S0 and C1 to C4: `make audit-record` adds C14 to the checks whose detail is kept and whose log is copied, and copies `sources/<index>.lean` and `sources/<index>.Check.lean` into the record as `sources/<index>.lean.txt` and `sources/<index>.Check.lean.txt`. The `.txt` suffix keeps stage 1's no-stray-`.lean` rule intact. The source is a third party's public text (Apache-2.0, its licence header kept); the wrapper is ours. ADR-0007 decision 7 is amended to name C14 beside S0 to C4.

The family page shows, per source, `statement definitionally equal to <owner>/<name> @ <first 8 hex of commit> (<commit date, YYYY-MM-DD>): <path>` linked to the file at that commit, or the failure reason; with no source it shows `no independent statement source`. The commit date comes from `git log -1 --format=%cs <commit>` in the source clone and is recorded in C14's detail.

## Testing

Unit tests with the existing fake tools: a matching source passes; a hash mismatch (reason carries both digests), a missing definition, a duplicate definition, a lake failure, an axioms line naming `sorryAx`, and an extra output line each fail with their reason; no sources passes with `no independent statement source`; the extraction stops at a blank line and at an unindented line; the generated file's text is pinned for the beal-385 entry; a source on a family without `sanity` is a setup error; and one test reads the real `audits/beal-385/audit.json` and asserts the R11 entry, so dropping it cannot pass unnoticed. A real run is V1; V2 runs C14's own code on edited copies of the real source.

## Requirements

- **R1.** `audit.json` accepts an optional `statement_sources` list whose entries each have exactly the fields `repo`, `commit`, `path`, `sha256`, `definition` and `constant`; any other field, a missing field, a `repo` the audited `repo` field's validation refuses, a `commit` that is not 40 lowercase hex, a `sha256` that is not 64 lowercase hex, a `path` with an empty, `.` or `..` component, an empty `definition`, a `constant` that does not match `[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*`, or a non-empty list on a family without `sanity` is a setup error (exit 3).
- **R2.** The fetch step makes a blobless clone of each source's `repo` at `commit` into `<run>/sources/<index>/` (`<index>` counting entries from 0) with the same clone helper as the audited repo, and copies `git cat-file blob <commit>:<path>` to `<run>/sources/<index>.lean`; a failed clone or a missing blob is a setup error (exit 3); nothing is written outside the run directory.
- **R3.** C14 runs after C4 and before C5, in `pristine/`, gated on C3 and C4 passing.
- **R4.** C14 fails with reason `<path>: sha256 mismatch: expected <sha256>, got <actual>` when `sources/<index>.lean` does not hash to the entry's `sha256`.
- **R5.** C14 extracts the body as the rest of the line after the single occurrence of `definition`, followed by each next line while that line is non-empty and begins with a space, and fails with reason `<path>: definition not found` when `definition` does not occur or the body is empty, and `<path>: definition not unique` when it occurs more than once.
- **R6.** C14 generates `sources/<index>.Check.lean` holding the `import` lines of the family's `Sanity.lean`, then the line `theorem audit_statement_source_<index> : <constant> ↔ (`, the body lines, the line `) := Iff.rfl` and the line `#print axioms audit_statement_source_<index>`, and elaborates it with `lake env lean` in the audit sandbox in `pristine/` with exactly C4's writable binds, `pristine/.lake/build` and `pristine/.lake/config`.
- **R7.** C14 passes for an entry only on exit 0 and output consisting of exactly one `#print axioms` result for `audit_statement_source_<index>` whose axioms are all among `propext`, `Classical.choice` and `Quot.sound`, with no other output line; otherwise it fails with the first error line of the output as reason, and its log is kept as `logs/C14.log`.
- **R8.** C14 passes with detail `no independent statement source` when `statement_sources` is absent or empty.
- **R9.** `make audit-record` keeps C14's `detail` and `reason` unredacted and copies `logs/C14.log`, as it does for S0 and C1 to C4, and copies each `sources/<index>.lean` and `sources/<index>.Check.lean` into the recorded run with `.txt` appended to the name.
- **R10.** The family page shows, per source, `statement definitionally equal to <owner>/<name> @ <first 8 hex of commit> (<YYYY-MM-DD commit date>): <path>` linked to `<repo without .git>/blob/<commit>/<path>` when C14 passed, the failure reason when it failed, and `no independent statement source` when the family has none.
- **R11.** `audits/beal-385/audit.json` carries one source: `repo` `https://github.com/google-deepmind/formal-conjectures`, `commit` `a14440d1b227bf4c40b680d025d8e95d33b1cedb`, `path` `FormalConjectures/Wikipedia/BealConjecture.lean`, `sha256` `fb88787e7c0c08b4455473f2b9922989a1d583f7113039b6586ad7c8f9cba043`, `definition` `def bealConjecture : Prop :=`, `constant` `BealConjecture.bealConjecture`; a unit test reads the committed file and asserts this entry.
- **R12.** ADR-0007 decision 7 names C14 beside S0 to C4 as a check whose details are published.
- **V1.** A full beal-385 run from master has C14 `pass` with the R11 source, and the published page shows the `definitionally equal` line with the date `2025-08-29`.
- **V2.** On the V1 run directory, C14's own code run against an edited copy of `sources/0.lean` (with `sha256` updated in a scratch config) fails when `2 < z` becomes `3 < z`, and passes when `2 < z` becomes `3 ≤ z` (definitionally equal on `ℕ`), showing the check decides by meaning and refuses a real change.
- **N1.** DeepMind's file is never elaborated as a module; only the extracted body is.
- **N2.** No statement source for the FLT comparator.
- **N3.** No Lean lexer or parser in Python: the body is cut at line boundaries and Lean decides its meaning.
- **N4.** C14 reads no file under `sol/` and runs before C5.
- **N5.** No cache directory outside the run directory for statement sources.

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
