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

A third claim is weaker than it looks. C12 and C17 report that five kernels accept the solution, but they judge the export, so nothing ties those verdicts to the `.olean` files C9, C10 and C15 replay. C19 supplies that tie; it is a goal of its own (operator, 2026-12-23, choosing this design over the statements-only one).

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

The prototype was then tightened to the rules below for exact key sets, exact inductive-block sets and literals (R3, R4) and rerun: every solution export, the Euclid and Beal challenge exports, and both of those challenges against their solutions still match with the same constant counts, the Beal solution in 80 s and the FermatLastTheorem solution in 80 s with all runs in parallel. It did not check the `meta` record, the unreached rule of R5 or the pinned refusal reasons of R9.

Lean behaviours the review measured on v4.36.0, each of which would let a naive checker pass or misreport: an out-of-bounds `a[i]!` prints a backtrace, returns a default and exits 0, and exits 134 under `LEAN_ABORT_ON_PANIC=1`; an uncaught `IO` error exits 1; a `Lean.olean` planted on `LEAN_PATH` shadows the toolchain's. On v4.34.1 `Lean.Json` keeps the last of two duplicate keys, where v4.36.0 refuses them.

The kept solution exports hold one nested inductive block each, no mutual block, no non-`safe` definition, and natural literals up to 5,139 digits (Beal). The missing shapes are covered by R9's fixture.

For scale, C12 took 12,602 s and C11 209 s in the same Beal run.

## Design

### 1. The checker

`scripts/ExportCheck.lean`, a standalone Lean program importing only `Lean`. It has its own reader for the NDJSON format, tokenizer included: it uses neither `LeanExport` nor `Export` nor `Lean.Json`, which the exporter writes with. It loads a module with `importModules` at `loadExts := false`, so no initializer of the closure runs, and at the private level, so theorem values are present. Two modes:

- `faithful <module> <export> <target>...`: every constant record equals its `.olean` twin; every target and every constant referenced by a record is itself recorded. The second rule makes a separate reachability walk unnecessary: nothing reachable from a target can be absent. It prints the axioms it found.
- `statements <module> <challenge export> <theorem,...> <target>...`: starting from the targets, compares the challenge export with the solution module's constants. For a pinned theorem only the universe parameters and the type are compared, since the challenge's body is `sorry`. Every other constant reached is compared whole, transitively, and reaching any member of an inductive block reaches the whole block. That last rule matters: two structures that differ only in a constructor's field type have equal type records, and nothing in a statement need mention the constructor. A challenge record the walk did not reach is allowed only when a pinned theorem's challenge body needs it (`sorryAx`), so a walk that stops early is refused.

Comparison ignores what the exporter cannot carry or drops by design: `mdata`, binder names, binder kinds and the `nonDep` flag of `let`. Everything else in a record is compared.

### 2. The check

C19 (`export faithfulness`) runs after C11 and before C12. Once per run it compiles the checker with the audited release toolchain to a native binary, inside the sandbox, with neither audited tree mounted and no `LEAN_PATH`, so an audited build cannot shadow `import Lean`. The binary is mounted read-only for the runs. Then, per comparator and one process at a time: `faithful` on the challenge export in `pristine/`, `faithful` on the solution export in `sol/`, `statements` on the challenge export in `sol/`. Before reading an export it re-hashes it against `exports.sha256`, so C19 judges the bytes C12 and C17 consume.

A refusal is `fail`; anything that is not a judgment is `error`: a panic, a crash, or an export format version the checker does not know. A future format revision must not read as a failed proof. The Python side counts each export's constants itself and requires the checker's counts to agree, so a checker that compared less than the whole export cannot pass.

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

- Python unit tests for C19's command lines, environment, output judging, hash gate, constant count, and the `fail` and `error` split.
- Checker tests on a small core-only fixture project, so they need no Mathlib (R9). Each rejection pins the reason and the constant, because an altered export can be refused for the wrong reason.
- CI has only the root toolchain. A test compiles the checker under every `audits/*/audit.json` toolchain installed locally and runs R9's cases there; the audits themselves (V1, V2) are the backstop for a toolchain CI does not hold.

## Requirements

- **R1.** `scripts/ExportCheck.lean` imports only `Lean`, contains its own NDJSON export reader and JSON tokenizer, uses none of `LeanExport`, `Export` and `Lean.Json`, and calls `importModules` with `loadExts := false` and `level := .private`.
- **R2.** `faithful` mode refuses, naming the constant, when any record's name, universe parameters, type, value, `all`, safety, unsafe flag, reducibility hints, quotient kind, inductive, constructor or recursor field, or recursor rule differs from the constant of that name in the module's environment, or when the record's kind differs from that constant's kind.
- **R3.** `faithful` mode refuses when a constant is recorded twice; a target has no record; a constant named by a `const` node, a projection's type name, an `all`, `ctors` or `induct` field or a recursor rule has no record; an inductive block's `types`, `ctors` or `recs` is not exactly the environment's set for that block; a natural-number literal appears and `Nat` has no record; or a string literal appears and `String` has no record.
- **R4.** The reader refuses an unknown record or node kind, an unknown, missing or duplicate key, a name, level or expression index that is out of order or undefined, invalid JSON, trailing bytes on a line, and a `meta` record that is repeated or not first. A first line that is a `meta` record whose format version is not `3.1.0` is no judgment: exit 2 naming the found and the supported version.
- **R5.** `statements` mode compares, for each pinned theorem, the universe parameters and type in the challenge export with the solution environment's theorem of that name, and compares whole, under R2's rules, every other target and every constant reached. Reached means: named in a pinned theorem's type; or, for any other reached constant, named in its type or value, as a projection's type name, in its `all`, `ctors` or `induct` field or in its recursor rules; reaching any type, constructor or recursor of an inductive block reaches every type, constructor and recursor of that block. A difference, a reached constant absent from the challenge export, or an unreached record that is not itself reached from a pinned theorem's value in the challenge export is refused, naming the constant. A pinned theorem that is not a target exits 2.
- **R6.** Both modes ignore only `mdata`, binder names, binder kinds and the `nonDep` flag of `let`. A cache of compared expressions is keyed on both sides of the comparison and never on the address of a term that can be freed during the run.
- **R7.** On success a mode prints exactly one line on stdout, `export-check: <mode> <module>: <n> constants, <u> unreached`, with n the constants compared (types, constructors and recursors each counted, pinned theorems included) and u the unreached records (0 in `faithful` mode), nothing on stderr, and exits 0. A refusal prints `export-check: <mode> <module>: refused: <reason>` with control characters escaped and exits 1. Every other failure, uncaught exceptions included, exits 2.
- **R8.** `faithful` mode takes `--solution`, under which it also refuses, naming the axiom, any recorded axiom whose `Name` is not one of `propext`, `Classical.choice` and `Quot.sound`, compared as `Name` values and not as printed text.
- **R9.** Tests on a core-only fixture, whose exports hold a mutual inductive, a nested inductive, a structure, a `partial` definition's opaque constant, `Quot`, and natural and string literals, accept the unaltered exports in both modes with pinned non-zero constant counts, accept an export with one changed binder kind, and refuse each of these with the pinned reason and constant: a theorem's type replaced; a proof term changed; an axiom record dropped; a theorem recorded as an axiom; an axiom recorded as a theorem; a referenced definition dropped; a header-only export; a duplicated constant; a changed universe parameter, reducibility hint, safety, `all`, quotient kind, inductive field, constructor field, recursor field and recursor rule; a missing constructor and a missing recursor; a missing `Nat` and a missing `String` record; each malformed input of R4; a solution that uses a fourth axiom, under `--solution`; a challenge whose pinned statement differs from the solution's; a challenge whose statement reaches a definition with a different body; a challenge and solution whose statements mention a structure that differs only in a constructor's field type; and a challenge export with an extra unreached record. An unknown format version exits 2.
- **R10.** `audit_external.py` runs check `C19` (`export faithfulness`) after C11 and before C12, with prerequisites C3 and C11, not in `STOP_ON_NOT_PASS`. It compiles the checker with the audited release toolchain in the sandbox, without network, without either audited tree mounted and without `LEAN_PATH`, runs the binary by absolute path from a read-only mount with `LEAN_ABORT_ON_PANIC=1`, re-hashes each export against `exports.sha256` before using it, and per comparator runs `faithful` on the challenge export in `pristine/`, `faithful --solution` on the solution export in `sol/`, and `statements` on the challenge export in `sol/`, one process at a time. Targets are the frozen targets file and pinned theorems the comparator's `theorem_names`.
- **R11.** C19 reports `fail` when a checker process exits 1 with R7's refusal line, or when an export does not match `exports.sha256`. It reports `error` when the checker does not compile, a process exits 1 without that line, exits with any other non-zero status, is killed or times out, prints truncated output, prints anything on stderr, or exits 0 without exactly R7's one line; and when n plus u differs from the number of constants `audit_external.py` itself counts in that export (non-inductive records plus each block's types, constructors and recursors), or n = 0.
- **R12.** C19's `counts` in `results.json` hold n for each of the three runs of each comparator. Its reason and logs stay in the run directory and are not published, as for C9 to C11.
- **R13.** `scripts/ExportCheck.lean` is an attested input: it is in `_input_paths` and `_required_inputs` of `audit_external.py` and in `_required_inputs` of `render_audit_site.py`, the last only where the recording commit holds the file, so pages of earlier runs still render.
- **R14.** The audit page of a run whose C19 passed states that every constant in the exports was compared with the `.olean` files by a reader independent of the exporter, that the challenge's statements were compared with the solution's `.olean` files without `lake comparator`, that Lean's `.olean` loader is shared by all checks, and that binder names and kinds are not compared. The page of a run without a passing C19 states none of the first two.
- **R15.** Stage 1 accepts `scripts/ExportCheck.lean` as a Lean source outside a project by its exact path, and still refuses any other new `.lean` file under `scripts/`.
- **R16.** `CLAUDE.md` names the checker and C19, and the Backlog holds a row for an `.olean` reader written outside Lean.
- **V1.** Euclid audits on `claude` and on workstation pass with C18 and C19 and are recorded; both report the C19 counts 688, 4,379 and 687.
- **V2.** Beal audits on `claude` and on workstation pass with C18 and C19 and are recorded; both report the C19 counts 1,497, 129,739 and 1,496 for Beal and 837, 129,741 and 836 for FermatLastTheorem.
- **V3.** On a copy of a passing Beal run: a solution export whose `BealConjecture.beal_conjecture` type is replaced makes `faithful` refuse naming that theorem, and a challenge export with that type replaced makes `statements` refuse naming it.
- **V4.** On a copy of a Euclid run whose solution export is altered consistently with `exports.sha256`, C19 reports `fail` and the audit's verdict is not `pass`.
- **V5.** After V1 and V2, the republished Beal and Euclid pages carry R14's statements.
- **N1.** No `.olean` reader outside Lean.
- **N2.** No change to what C3, C9 to C12 or C15 to C17 check or how they judge.
- **N3.** No new third-party dependency and no change to `audits/tools.json`.
- **N4.** No change to any challenge, `comparator.json`, `forbidden.json`, `lean-toolchain` or Mathlib pin.

## Multi-Lens Review

Reviewed at commit: `d58df8b`. The body above was revised afterwards; "Revision" says what changed. Dispositions are the operator's.

### Goal-Fit

Finding: the statements-only alternative closes both weak claims with a much smaller program (a 52-line probe ran on Euclid and Beal); tying the C12 and C17 kernel verdicts to the `.olean` files was an unstated third goal. Also: no end-to-end case showed the audit verdict changing, no case held a faithfully recorded forbidden axiom, and axioms printed by two of the three runs had no consumer.
Revision: the third goal is stated in Problem; V4 added; R9 has the fourth-axiom case; axioms are judged inside the checker, only for the solution (R8).
Assumption: the strict rules of R3 and R4 accept the real Beal exports; the first prototype did not enforce them. Settled 2026-12-23: a prototype with exact key sets, exact block sets and the literal rules accepted both Beal-family solution exports with unchanged counts.
Disposition:

### Ergonomics

Finding: the checker was not an attested input; format drift would read as `fail`; CI holds one of the two toolchains; prerequisites and record policy were unstated; a run's count had no expected value.
Revision: R13, R4 with R7 (format version exits 2), the local multi-toolchain test in Testing, R10, R12, and expected counts in V1 and V2.
Assumption: the export format's record kinds and keys stay the same on the next audited toolchain; a diff of `LeanExport` between v4.36.0 and the next release settles it. Not settled; the version gate makes a declared change an `error`, but a key added under the same version would still read as `fail`.
Disposition:

### Risk

Finding: a Lean panic exits 0, so C19 could pass on default values; `Lean.Json` drops duplicate keys on v4.34.1; checker faults read as `fail`; any n above 0 passed; mutual blocks, `partial` definitions and multi-name `all` lists were unmeasured; the compile location was unstated.
Revision: `LEAN_ABORT_ON_PANIC=1` and the empty-stderr rule (R10, R11); own tokenizer (R1); a refusal line required for `fail` (R11); n plus u must equal an independent count (R11); fixture shapes (R9); compile outside both trees (R10).
Assumption: the prototype enforced R2 to R4. It did not fully; see Goal-Fit's settlement. The `meta` rule remains unmeasured on real exports by a checker; both toolchains' exports open with format version `3.1.0`.
Disposition:

### Adversarial Spec Review (comparison/judge designs only)

Findings: (1) demonstrated: `statements` could pass a challenge and solution whose structures differ only in a constructor's field type, because "reached" was undefined; `lake comparator` rejects that pair. (2) demonstrated: the panic exit. (3) demonstrated: the solution tree can shadow `import Lean`. (4) axioms were judged by printed names, which can be forged. (5) the source of the targets and pinned theorems was unstated. (6) a crash exited as a refusal. (7) R9 left most record fields untested. (8) R9 did not pin refusal reasons.
Revision: R5 defines "reached", takes whole blocks and refuses unexplained unreached records; R10; R8; R10 and R5's subset rule; R7 and R11; R9 extended and its reasons pinned.
Disposition:
