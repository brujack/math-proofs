# External proof audit: checking a statement against an independent source

- **Date:** 2026-12-17
- **Status:** Draft
- **Related:** `docs/superpowers/specs/2026-12-16-external-proof-audit-design.md` (the audit tool, its checks S0 and C1 to C13), ADR-0007 (the audit sandbox and publication policy)

## Problem

The Beal audit checks that OpenAI's proof proves OpenAI's statement. It does not check that OpenAI's statement is the Beal conjecture anyone else wrote down. Andrew Sutherland reported that the statement is the same text as Google DeepMind's Formal Conjectures version, but our audit only cites that.

Our `audits/beal-385/Sanity.lean` already proves, in C4, that OpenAI's `BealConjecture.bealConjecture` is definitionally equal to a hand-written right-hand side (`beal_unfold`, by `Iff.rfl`). That right-hand side matches DeepMind's body up to whitespace. But nothing ties it to DeepMind's file: an edit to `Sanity.lean` that changed the right-hand side would still pass C4, and the site would say nothing about where the statement came from.

## Measurements (2026-12-17, on `claude`)

| What                       | Command                                                                            | Result                                                                                                                                                               |
| -------------------------- | ---------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| DeepMind file              | `gh api repos/google-deepmind/formal-conjectures/git/trees/main?recursive=1`       | `FormalConjectures/Wikipedia/BealConjecture.lean`, `main` at `03130077df83b7682951510be104c24549272283`                                                              |
| Its SHA-256 at that commit | `gh api .../contents/<path>?ref=03130077… --jq .content \| base64 -d \| sha256sum` | `029df56225788223cfb45e8e82c97967152df654de5a1c1e168cac775e39273b` (103 lines)                                                                                       |
| Its definition             | the same file, line 30                                                             | `def bealConjecture : Prop := ∀ {A B C x y z : ℕ},` then two continuation lines, ending `A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id`, then a blank line and `/--` |
| Its imports                | the same file                                                                      | `public import FormalConjecturesUtil` only: the file cannot be elaborated against Mathlib alone                                                                      |
| Its toolchain              | `lean-toolchain` at that commit                                                    | `leanprover/lean4:v4.34.1`, the audited toolchain                                                                                                                    |
| OpenAI's name              | `audits/beal-385/Sanity.lean`, `beal_unfold`                                       | `BealConjecture.bealConjecture`, the same fully qualified name as DeepMind's                                                                                         |

Population: one file at one DeepMind commit, against the one Beal comparator. The FLT comparator's statement is Mathlib's own `FermatLastTheorem` on both sides and is out of scope (N2).

## Design

### Reviewed input

`audit.json` gains an optional `statement_sources` list. Each entry has six fields, all required:

- `repo`: an `https://github.com/<owner>/<name>` URL, validated like `repo`;
- `commit`: 40 hex;
- `path`: a relative path of plain components, validated like the targets paths;
- `sha256`: 64 hex, the file's SHA-256 at `commit`;
- `definition`: the exact header text that starts the definition, here `def bealConjecture : Prop :=`;
- `constant`: the audited constant it must equal, a dotted Lean name (the tool's `DOTTED` pattern), here `BealConjecture.bealConjecture`. Whether it names a real constant is decided by Lean in C14: an unknown name is an elaboration error.

A change to `statement_sources` is a reviewed change like the rest of `audit.json`. The beal-385 entry is the row of the Measurements table.

### Fetch

The fetch step, which already clones the audited repo into the tool's own cache tree, also fetches each source: `git fetch --depth 1 <repo> <commit>` into `<cache>/sources/<owner>/<name>.git` (a bare repository, outside `audit/runs/`), then `git cat-file blob <commit>:<path>`. The bytes are copied into the run directory as `sources/<index>.lean` and are never read from the cache again. Fetch failure is a setup error (exit 3), as for the audited repo.

### C14: statement source

C14 runs after C4, in `pristine/`, before C5: no solution file exists yet, so only reviewed input, Mathlib, the challenge and the source text are read. For each entry:

1. `sources/<index>.lean` hashes to `sha256`, else `fail` with reason `<path>: sha256 mismatch`.
2. The definition body is extracted: the rest of the line after the single occurrence of `definition`, then each following line while it is non-empty and begins with a space. Lean source continues a definition on indented lines, and DeepMind's next item (a blank line, then `/--`) ends it. Exactly one occurrence of `definition` and a non-empty body, else `fail` with reason `<path>: definition not found` or `<path>: definition not unique`.
3. A file `sources/<index>.Check.lean` (`<index>` counts entries from 0) is generated: the `import` lines of the family's `Sanity.lean` (the challenge modules and Mathlib, which C4 already elaborates), then `theorem audit_statement_source_<index> : <constant> ↔ (`, the body on its own lines, a line `) := Iff.rfl`, and `#print axioms audit_statement_source_<index>`. The closing parenthesis has its own line so a trailing `--` comment in the body cannot swallow it.
4. The generated file is elaborated with `lake env lean` inside the audit sandbox, in `pristine/`, with no writable bind, exactly as C4 elaborates `Sanity.lean`. It passes only on exit 0 and an axioms line reading `'audit_statement_source_<index>' does not depend on any axioms`; anything else is `fail` with the first error line as reason.

DeepMind's file itself is never elaborated: it imports `FormalConjecturesUtil`, which is not Mathlib. Only the extracted body is, inside a theorem statement, so the source's attributes, docstrings and other declarations never run. Lean parses the body, so no lexer in Python decides what the text means.

C14 is skipped with status `pass` and detail `no statement sources` when `statement_sources` is absent or empty. It is gated on C3 and C4 passing, like every later check.

### Publication

C14 reads no solution file, so its `detail` and `reason` publish like C1 to C4: the record keeps them, and the family page shows, per source, `statement identical to <owner>/<name> @ <commit[:8]>: <path>` linked to `<repo>/blob/<commit>/<path>`, or the failure reason. `make audit-record` adds the source and the generated wrapper to the published record as `sources/<index>.lean.txt` and `sources/<index>.Check.lean.txt`: they are a third party's public text (Apache-2.0, its licence header kept) and our own generated wrapper, and the `.txt` suffix keeps stage 1's no-stray-`.lean` rule intact.

## Testing

Unit tests with the existing fake tools: a matching source passes; a hash mismatch, a missing definition, a duplicate definition and a lake failure each fail with their reason; an absent `statement_sources` passes with `no statement sources`; the body extraction stops at each of its terminators; the generated file's text is pinned for the beal-385 entry. A real run is V1.

## Requirements

- **R1.** `audit.json` accepts an optional `statement_sources` list whose entries each have exactly the fields `repo`, `commit`, `path`, `sha256`, `definition` and `constant`; any other field, a missing field, a `repo` that is not `https://github.com/<owner>/<name>`, a `commit` that is not 40 lowercase hex, a `sha256` that is not 64 lowercase hex, a `path` with an empty, `.` or `..` component, an empty `definition`, or a `constant` that does not match `[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*` is a setup error (exit 3).
- **R2.** The fetch step fetches each source with `git fetch --depth 1 <repo> <commit>` into a bare repository under the tool's cache tree outside `audit/runs/`, and copies `git cat-file blob <commit>:<path>` into the run directory as `sources/<index>.lean`; a failed fetch or a missing blob is a setup error (exit 3).
- **R3.** C14 runs after C4 and before C5, in `pristine/`, gated on C3 and C4 passing.
- **R4.** C14 fails with reason `<path>: sha256 mismatch` when `sources/<index>.lean` does not hash to the entry's `sha256`.
- **R5.** C14 extracts the body as the rest of the line after the single occurrence of `definition`, followed by each next line while that line is non-empty and begins with a space, and fails with reason `<path>: definition not found` when `definition` does not occur or the body is empty, and `<path>: definition not unique` when it occurs more than once.
- **R6.** C14 generates `sources/<index>.Check.lean` (`<index>` counting entries from 0) holding the `import` lines of the family's `Sanity.lean`, then the line `theorem audit_statement_source_<index> : <constant> ↔ (`, the body lines, the line `) := Iff.rfl` and the line `#print axioms audit_statement_source_<index>`, and elaborates it with `lake env lean` in the audit sandbox in `pristine/` with no writable bind.
- **R7.** C14 passes for an entry only on exit 0 and the output line `'audit_statement_source_<index>' does not depend on any axioms`; otherwise it fails with the first error line of the output as reason.
- **R8.** C14 passes with detail `no statement sources` when `statement_sources` is absent or empty.
- **R9.** `make audit-record` keeps C14's `detail` and `reason` unredacted, as it does for S0 and C1 to C4, and copies each `sources/<index>.lean` and `sources/<index>.Check.lean` into the recorded run with `.txt` appended to the name, since stage 1 refuses a `.lean` file outside a project.
- **R10.** The family page shows, per source, `statement identical to <owner>/<name> @ <first 8 hex of commit>: <path>` linked to `<repo>/blob/<commit>/<path>` when C14 passed, or the failure reason otherwise.
- **R11.** `audits/beal-385/audit.json` carries one source: `repo` `https://github.com/google-deepmind/formal-conjectures`, `commit` `03130077df83b7682951510be104c24549272283`, `path` `FormalConjectures/Wikipedia/BealConjecture.lean`, `sha256` `029df56225788223cfb45e8e82c97967152df654de5a1c1e168cac775e39273b`, `definition` `def bealConjecture : Prop :=`, `constant` `BealConjecture.bealConjecture`.
- **V1.** A full beal-385 run from master has C14 `pass` with the beal-385 source, and the published page shows the DeepMind line.
- **V2.** A negative control: a run with one character of the pinned body changed in the copied source (`2 < z` to `3 < z`, with `sha256` updated in a scratch `audit.json`) fails C14 with a Lean error.
- **N1.** DeepMind's file is never elaborated as a module; only the extracted body is.
- **N2.** No statement source for the FLT comparator.
- **N3.** No Lean lexer or parser in Python: the body is cut at line boundaries and Lean decides its meaning.
- **N4.** C14 reads no file under `sol/` and runs before C5.
