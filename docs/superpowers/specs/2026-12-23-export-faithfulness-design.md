# Export Faithfulness Check (C19) — Design

- **Date:** 2026-12-23
- **Scope:** item 2 of the operator's 2026-12-22 independence bar (no single wrong component yields a false pass). Item 1 is the Mathlib-from-source check (C18, #40).
- **Design approved in conversation:** 2026-12-23, operator: "A" (Lean's `.olean` loader stays a disclosed shared component), then "yes" to the six-part design.

## Problem

Three claims make an audit pass mean something. Two of them rest on the exporter alone:

| Claim | Evidence that does not use an export |
| ----- | ------------------------------------ |
| The solution's proofs type-check | C9, C10 and C15 replay `.olean` files |
| The solution proves the challenge's statement | none: C12 and C17 compare two exports |
| The solution uses only the three permitted axioms | C7 only, which the audit labels corroboration because `lean` runs the closure's initializers in the process that answers |

C16 does not close this. It re-exports with a second build of the same exporter source, so an error in that source appears in both exports. From v4.35.0 the exporter is Lean core's `leanexport`, which is the merged `lean4export`; the parser core ships beside it has the same origin.

The false pass: an exporter that renders two different statements identically passes C12 and C17, while C9, C10 and C15 accept the proof of the statement the solution really holds. No occurrence is known. The bar asks that one wrong component not be enough, not that a wrong component exist.

C12 and C17 also share one comparison program, so faithful exports alone would leave the statement claim resting on `lake comparator`.

## Measurements (2026-12-23, `claude`, Threadripper 3960X)

A throwaway Lean prototype with its own export reader ran read-only, without network, on the exports and trees kept from runs `euclid/20261222T230644Z` (v4.36.0) and `beal-385/20261222T223834Z` (v4.34.1). One source compiled unchanged under both toolchains. These are single runs on one machine; workstation is not measured.

Export against the `.olean` files of the module it was exported from:

| Export | Constants | Result | Wall | Peak memory |
| ------ | --------- | ------ | ---- | ----------- |
| Euclid challenge | 688 | match | 0.8 s | 1.6 GB |
| Euclid solution | 4,379 | match | 1.6 s | 1.6 GB |
| Beal challenge | 1,497 | match | 4.4 s | 6.7 GB |
| Beal solution | 129,739 | match | 79 s | 7.6 GB |
| FermatLastTheorem challenge | 837 | match | 3.6 s | 6.7 GB |
| FermatLastTheorem solution | 129,741 | match | 73 s | 7.6 GB |

Challenge statements against the solution's `.olean` files: Euclid 687 constants in 0.8 s, Beal 1,496 in 2.4 s, FermatLastTheorem 836 in 2.3 s, all match. Each is one fewer than the challenge export holds, consistent with `sorryAx` being outside every statement.

Altered Euclid exports. Rejected: a theorem's type replaced by another theorem's, a changed proof term, a dropped axiom, a theorem recorded as an axiom, an axiom recorded as a theorem, an export holding only its header, a challenge with a swapped statement, a challenge with a changed `Nat.Prime` body. Accepted: one changed `binderInfo`. In v4.36.0, `Expr` `==` returned `true` for two `forallE` terms differing only in binder name and for two differing only in binder kind; the exporter indexes expressions by that equality, so it can emit either term's names and kinds for both.

For scale, C12 took 12,602 s and C11 209 s in the same Beal run.

## Design

### 1. The checker

`scripts/ExportCheck.lean`, a standalone Lean program importing only `Lean`. It has its own reader for the NDJSON format and does not import `LeanExport` or `Export`. It loads a module with `importModules` at `loadExts := false`, so no initializer of the closure runs, and at the private level, so theorem values are present. Two modes:

- `faithful <module> <export> <target>...`: every constant record equals its `.olean` twin; every target and every constant referenced by a record is itself recorded. The second rule makes a separate reachability walk unnecessary: nothing reachable from a target can be absent. It prints the axioms it found.
- `statements <module> <challenge export> <theorem,...> <target>...`: starting from the targets, compares the challenge export with the solution module's constants. For a pinned theorem only the universe parameters and the type are compared, since the challenge's body is `sorry`. Every other constant reached is compared whole, transitively.

Comparison ignores what the exporter cannot carry or drops by design: `mdata`, binder names, binder kinds and the `nonDep` flag of `let`. Everything else in a record is compared.

### 2. The check

C19 (`export faithfulness`) runs after C11 and before C12. Once per run it compiles the checker with the audited release toolchain inside the sandbox. Then, per comparator and one process at a time: `faithful` on the challenge export in `pristine/`, `faithful` on the solution export in `sol/`, `statements` on the challenge export in `sol/`. Before reading an export it re-hashes it against `exports.sha256`, so C19 judges the bytes C12 and C17 consume.

One at a time follows C9 to C12, costs about three minutes on Beal by the figures above, and keeps peak memory near 8 GB.

C19 does not stop the run when it fails: C12 onward still produce evidence. The run's verdict is not `pass`.

### 3. What a wrong component can still do

After C19, a wrong exporter must also fool C19's reader, and a wrong `lake comparator` must also be matched by a wrong `statements` mode. Remaining shared components, disclosed on the audit page:

- Lean's `.olean` loader. `lean`, `leanchecker`, lean4lean, the exporter and C19 all use it. A reader written outside Lean would remove it (Backlog).
- Binder names and kinds are not compared. They do not affect what the kernel checks, but `{x}` and `[x]` read differently in source.

## Rejected

- **Compare only statements and axioms on `.olean` files.** Closes both weak claims, but the C12 and C17 kernel verdicts would still concern terms nobody tied to the `.olean` files.
- **An `.olean` reader outside Lean.** Removes the shared loader, at the cost of tracking Lean's internal object layout across toolchains. Deferred by the operator, 2026-12-23.
- **Reuse `LeanExport.Parse`.** It ships with the exporter and shares its origin; a shared misreading would cancel out.

## Testing

- Unit tests in `tests/` for C19's command lines, output judging, hash gate, and the `fail` and `error` split.
- Checker tests on a small core-only fixture project, so they need no Mathlib: an unaltered export passes with a pinned non-zero constant count, and each altered export of R9 is rejected. The count is what proves the reader read something.

## Requirements

- **R1.** `scripts/ExportCheck.lean` imports only `Lean`, contains its own NDJSON export reader, imports neither `LeanExport` nor `Export`, and calls `importModules` with `loadExts := false` and `level := .private`.
- **R2.** `faithful` mode exits 1 naming the constant when any record's name, universe parameters, type, value, `all`, safety, unsafe flag, reducibility hints, quotient kind, inductive, constructor or recursor field, or recursor rule differs from the constant of that name in the module's environment, or when the record's kind differs from that constant's kind.
- **R3.** `faithful` mode exits 1 when a constant is recorded twice, a target has no record, a constant referenced by a type, value or recursor rule has no record, an inductive block's `types`, `ctors` or `recs` is not exactly the environment's set for that block, a natural-number literal appears and `Nat` has no record, or a string literal appears and `String` has no record.
- **R4.** The reader exits 1 on an unknown record or node kind, an unknown, missing or duplicate key, a name, level or expression index that is out of order or undefined, invalid JSON, or trailing bytes on a line.
- **R5.** `statements` mode compares, for each pinned theorem, the universe parameters and type in the challenge export with the solution environment's theorem of that name, and compares every other target and every constant transitively reached from those types whole, under R2's rules; any difference, or a reached constant absent from the challenge export, exits 1 naming the constant.
- **R6.** Both modes ignore only `mdata`, binder names, binder kinds and the `nonDep` flag of `let`.
- **R7.** On success each mode prints one line `export-check: <mode> <module>: <n> constants, axioms: <sorted, comma-separated names or none>` with n the number of constants compared, and exits 0; a refusal prints `export-check: <mode> <module>: <reason>` and exits 1; a usage error or a module that cannot be loaded exits 2.
- **R8.** `audit_external.py` runs check `C19` (`export faithfulness`) after C11 and before C12. It compiles the checker with the audited release toolchain in the sandbox without network, re-hashes each export against `exports.sha256` before using it, and per comparator runs `faithful` on the challenge export in `pristine/`, `faithful` on the solution export in `sol/`, and `statements` on the challenge export in `sol/`, one process at a time.
- **R9.** Tests on a core-only fixture reject each of these altered exports with exit 1: a theorem's type replaced, a proof term changed, an axiom record dropped, a theorem recorded as an axiom, an axiom recorded as a theorem, a referenced definition dropped, a header-only export, a challenge whose pinned statement differs from the solution's, and a challenge whose statement reaches a definition with a different body; and accept the unaltered export with a pinned non-zero constant count.
- **R10.** C19 reports `fail` when a checker process exits 1, when an export does not match `exports.sha256`, or when the solution's `faithful` axioms are not a subset of `propext`, `Classical.choice` and `Quot.sound`; it reports `error` when the checker does not compile, exits with any other non-zero status, is killed or times out, prints truncated output, or exits 0 without R7's line or with n = 0.
- **R11.** The audit page of a run whose C19 passed states that every constant in the exports was compared with the `.olean` files by a reader independent of the exporter, that the challenge's statements were compared with the solution's `.olean` files without `lake comparator`, that Lean's `.olean` loader is shared by all checks, and that binder names and kinds are not compared. The page of a run without a passing C19 states none of the first two.
- **R12.** Stage 1 accepts `scripts/ExportCheck.lean` as a Lean source outside a project by its exact path, and still refuses any other new `.lean` file under `scripts/`.
- **R13.** `CLAUDE.md` names the checker and C19, and the Backlog holds a row for an `.olean` reader written outside Lean.
- **V1.** Euclid audits on `claude` and on workstation pass with C18 and C19 and are recorded; both report the same C19 constant counts.
- **V2.** Beal audits on `claude` and on workstation pass with C18 and C19 and are recorded; both report the same C19 constant counts.
- **V3.** On a copy of a passing Beal run's exports, a solution export whose `BealConjecture.beal_conjecture` type is replaced makes C19's `faithful` mode exit 1 naming that theorem.
- **V4.** After V1 and V2, the republished Beal and Euclid pages carry R11's statements.
- **N1.** No `.olean` reader outside Lean.
- **N2.** No change to what C3, C9 to C12 or C15 to C17 check or how they judge.
- **N3.** No new third-party dependency and no change to `audits/tools.json`.
- **N4.** No change to any challenge, `comparator.json`, `forbidden.json`, `lean-toolchain` or Mathlib pin.
