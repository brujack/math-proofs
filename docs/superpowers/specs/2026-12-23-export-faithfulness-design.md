# Export Faithfulness Check (C19) — Design

- **Date:** 2026-12-23
- **Scope:** item 2 of the operator's 2026-12-22 independence bar (no single wrong component yields a false pass). Item 1 is the Mathlib-from-source check (C18, #40).
- **Design approved in conversation:** 2026-12-23, operator: "A" (Lean's `.olean` loader stays a disclosed shared component), then "yes" to the six-part design.
- **Approved:** 2026-12-23, operator: "spec approved"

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

The prototype was then tightened to the rules below for exact key sets, exact inductive-block sets and literals (R3, R4) and rerun: every solution export, the Euclid and Beal challenge exports, and both of those challenges against their solutions still match with the same constant counts, the Beal solution in 80 s and the FermatLastTheorem solution in 80 s with all runs in parallel. It did not check the `meta` record, the unreached rule of R5 or the pinned refusal reasons of R8.

Lean behaviours the review measured on v4.36.0, each of which would let a naive checker pass or misreport: an out-of-bounds `a[i]!` prints a backtrace, returns a default and exits 0, and exits 134 under `LEAN_ABORT_ON_PANIC=1`; an uncaught `IO` error exits 1; a `Lean.olean` planted on `LEAN_PATH` shadows the toolchain's. On v4.34.1 `Lean.Json` keeps the last of two duplicate keys, where v4.36.0 refuses them.

The kept solution exports hold one nested inductive block each, no mutual block, no non-`safe` definition, and natural literals up to 5,139 digits (Beal). The missing shapes are covered by R8's fixture.

For scale, C12 took 12,602 s and C11 209 s in the same Beal run.

## Design

### 1. The checker

`scripts/ExportCheck.lean`, a standalone Lean program importing only `Lean`. It has its own reader for the NDJSON format, tokenizer included: it uses neither `LeanExport` nor `Export` nor `Lean.Json`, which the exporter writes with. It loads a module with `importModules` at `loadExts := false`, so no initializer of the closure runs, and at the private level, so theorem values are present. Two modes:

- `faithful <module> <export> <target>...`: every constant record equals its `.olean` twin; every target and every constant referenced by a record is itself recorded. The second rule makes a separate reachability walk unnecessary: nothing reachable from a target can be absent. The `all` list of a definition, theorem or opaque is compared but its other members need no record: the exporter names a mutual definition's unused sibling without exporting it, and `lake comparator` treats the list the same way.
- `statements <module> <challenge export> <theorem,...> <target>...`: starting from the targets, compares the challenge export with the solution module's constants. For a pinned theorem only the universe parameters and the type are compared, since the challenge's body is `sorry`. Every other constant reached is compared whole, transitively, and reaching any member of an inductive block reaches the whole block. That last rule matters: two structures that differ only in a constructor's field type have equal type records, and nothing in a statement need mention the constructor. The records the walk did not reach must be exactly `sorryAx`; anything else is no judgment, because either the walk stopped early or the challenge has a shape the checker does not know.

Comparison ignores what the exporter cannot carry or drops by design: `mdata`, binder names, binder kinds and the `nonDep` flag of `let`. Everything else in a record is compared.

### 2. The check

C19 (`export faithfulness`) runs after C11 and before C12. Once per run it compiles the checker with the audited release toolchain to a native binary, inside the sandbox, with neither audited tree mounted and no `LEAN_PATH`, so an audited build cannot shadow `import Lean`. The binary is mounted read-only for the runs, which resolve modules exactly as C9 to C11 do, through `lake env` in the tree, so C19 reads the `.olean` files the other checks read. `lake env` also puts the tree's `.lake/build/lib` on `LD_LIBRARY_PATH`, where a library named like one of glibc's would load into the checker before `main` and could print a success line. The checker is therefore started through the system loader with an explicit glibc library path, which ignores that variable. Then, per comparator and one process at a time: `faithful` on the challenge export in `pristine/`, `faithful` on the solution export in `sol/`, `statements` on the challenge export in `sol/`. Before reading an export it re-hashes it against `exports.sha256`, so C19 judges the bytes C12 and C17 consume.

A refusal is `fail`; anything that is not a judgment is `error`: a panic, a crash, or an export format version the checker does not know. A future format revision must not read as a failed proof. The Python side counts each export's constants itself and requires the checker's counts to agree, so a checker that compared less than the whole export cannot pass.

One at a time follows C9 to C12, costs about three minutes on Beal by the figures above, and keeps peak memory near 8 GB.

C19 does not stop the run when it fails: C12 onward still produce evidence. The run's verdict is not `pass`.

C19 has no axiom rule of its own. C11 already refuses a solution export that records an axiom outside the permitted three, and `faithful` proves that export equal to the `.olean` files, record kinds included, so C11's judgment carries over.

The checker supports export format `3.1.0`, which v4.34.1 through v4.37.1 write. v4.38.0-rc2 writes `3.2.0` and adds a byte-array literal to `Expr` (reported by the round-2 review from the upstream tags). Auditing or moving to v4.38 therefore starts with extending the checker and rerunning R8 under every audited toolchain; until then C19 reports `error` there, naming the version. Building for an unreleased format now is not worth it.

### 3. What a wrong component can still do

After C19, a wrong exporter must also fool C19's reader, and a wrong `lake comparator` must also be matched by a wrong `statements` mode. Remaining shared components, disclosed on the audit page:

- Lean's `.olean` loader. `lean`, `leanchecker`, lean4lean, the exporter and C19 all use it. A reader written outside Lean would remove it (Backlog).
- The audited release's compiler and runtime, which build and run C19's checker as they do the solution.
- Binder names and kinds are not compared. They do not affect what the kernel checks, but `{x}` and `[x]` read differently in source.

## Rejected

- **Compare only statements and axioms on `.olean` files.** Closes both weak claims, but the C12 and C17 kernel verdicts would still concern terms nobody tied to the `.olean` files.
- **An `.olean` reader outside Lean.** Removes the shared loader, at the cost of tracking Lean's internal object layout across toolchains. Deferred by the operator, 2026-12-23.
- **Reuse `LeanExport.Parse`.** It ships with the exporter and shares its origin; a shared misreading would cancel out.

## Testing

- Python unit tests for C19's command lines, environment, output judging, hash gate, constant count, and the `fail` and `error` split.
- Checker tests on a small core-only fixture project, so they need no Mathlib (R8). Each rejection pins the reason and the constant, because an altered export can be refused for the wrong reason.
- CI has only the root toolchain (v4.36.0); Beal is audited on v4.34.1. R16 covers the other toolchains locally, and V6 makes one such run an obligation.
- The checker is compiled once per test class and reused: a build takes about 2 s.

## Requirements

- **R1.** `scripts/ExportCheck.lean` imports only `Lean`, contains its own NDJSON export reader and JSON tokenizer, uses none of `LeanExport`, `Export` and `Lean.Json`, and calls `importModules` with `loadExts := false` and `level := .private`.
- **R2.** `faithful` mode refuses, naming the constant, when any record's name, universe parameters, type, value, `all`, safety, unsafe flag, reducibility hints, quotient kind, inductive, constructor or recursor field, or recursor rule differs from the constant of that name in the module's environment, or when the record's kind differs from that constant's kind.
- **R3.** `faithful` mode refuses when a constant is recorded twice; a target has no record; a constant named by a `const` node, a projection's type name, an inductive's or recursor's `all`, a `ctors` or `induct` field or a recursor rule has no record; or an inductive block's `types`, `ctors` or `recs` is not exactly the environment's set for that block, the recursor set being every recursor in the environment whose `all` names a type of the block. The `all` list of a definition, theorem or opaque is compared under R2 and requires no record.
- **R4.** The reader refuses a missing or duplicate key, a name, level or expression index that is out of order or undefined, invalid JSON, and trailing bytes on a line. A first line that is not a `meta` record of format version `3.1.0`, a second `meta` record, and an unknown record kind, node kind or key are no judgment: exit 2 naming what was found.
- **R5.** `statements` mode compares, for each pinned theorem, the universe parameters and type in the challenge export with the solution environment's constant of that name, both of which must be theorems, and compares whole, under R2's rules, every other target and every constant reached. Reached means: named in a pinned theorem's type; or, for any other reached constant, named in its type or value, as a projection's type name, in its `ctors` or `induct` field, in an inductive's or recursor's `all`, or in its recursor rules; reaching any type, constructor or recursor of an inductive block reaches every type, constructor and recursor of that block. A difference, or a reached constant absent from the challenge export or from the solution environment, is refused, naming the constant. If the unreached records are not exactly `sorryAx`, the mode exits 2 naming the first other one. A pinned theorem that is not a target exits 2.
- **R6.** Both modes ignore only `mdata`, binder names, binder kinds and the `nonDep` flag of `let`. A cache of compared expressions is keyed on both sides of the comparison and never on the address of a term that can be freed during the run.
- **R7.** On success a mode prints exactly one line on stdout, `export-check: <mode> <module>: <n> constants, <u> unreached`, with n the constants compared (types, constructors and recursors each counted, pinned theorems included) and u the unreached records (0 in `faithful` mode, 1 in `statements` mode), nothing on stderr, and exits 0. A refusal prints `export-check: <mode> <module>: refused: <reason>` with control characters escaped and exits 1. Every other failure, uncaught exceptions included, exits 2.
- **R8.** Tests on a core-only fixture export with the audits' standard built-in targets (those of `audits/euclid/Euclid.targets.txt` that are not `Euclid.` names) plus the fixture's theorems. The fixture holds a mutual inductive, a nested inductive, a structure, `Quot`, natural and string literals, and mutual `def`, `theorem` and `partial def` pairs of which the exported theorems use one member only. Accepted: the unaltered exports in both modes, with n + u equal to an independent count and the fixture's named constants recorded; and an export whose bytes differ by one binder kind, with the same n. Refused by `faithful`, each otherwise well-formed and with the reason and constant pinned: a theorem's type replaced; a proof term, an opaque value, a natural literal, a string literal, a projection index, a `let` value and a constant's level arguments changed; an axiom record dropped; a theorem recorded as an axiom; an axiom recorded as a theorem; a referenced definition dropped; a header-only export; a duplicated constant; a changed universe parameter, reducibility hint, safety, `all`, quotient kind, inductive field, constructor field, recursor field and recursor rule; a missing constructor; a missing recursor; and each malformed input R4 refuses. Refused by `statements`, likewise: a pinned statement that differs; a pinned theorem absent from the solution, and one present there as an axiom; a reached definition with a different body; an unpinned target that differs; and a structure that differs only in a constructor's field type. Exit 2: each no-judgment input of R4, an extra unreached record, and a pinned theorem that is not a target. A walk that does not enter pinned types exits 2 rather than 0; the test builds it by patching a copy of the source, fails if the patch does not apply, and the shipped checker has no option that weakens a mode. A glibc-named library planted in the solution tree's `.lake/build/lib`, whose constructor prints a success line, does not load into the checker started as R9 says, and does load when it is started without the loader form.
- **R9.** `audit_external.py` runs check `C19` (`export faithfulness`) after C11 and before C12, with prerequisites C3 and C11, not in `STOP_ON_NOT_PASS`. It compiles the checker with the audited release toolchain's `lean` and `leanc`, named by absolute path, in the sandbox, without network, without either audited tree mounted and without `LEAN_PATH`. It applies the manifest gate C9 to C11 apply, re-hashes each export against `exports.sha256` before using it, and runs the binary by absolute path from a read-only mount, as `lake -f <lakefile> env /lib64/ld-linux-x86-64.so.2 --library-path <the system glibc directories> <binary> ...`, with the lakefile C9 to C11 use in that tree and `LEAN_ABORT_ON_PANIC=1`; `lake env` supplies `LEAN_PATH` and `LEAN_SYSROOT`. Per comparator it runs `faithful` on the challenge export in `pristine/`, `faithful` on the solution export in `sol/`, and `statements` on the challenge export in `sol/`, one process at a time. Targets are the frozen targets file and pinned theorems the comparator's `theorem_names`.
- **R10.** C19 reports `error` when the checker does not compile, or when any process is killed or times out, prints truncated output, prints anything on stderr, exits 1 without R7's refusal line, exits with any other non-zero status, or exits 0 without exactly R7's one line; when n plus u differs from the number of constants `audit_external.py` itself counts in that export (non-inductive records plus each block's types, constructors and recursors); when n = 0; or when u is not 0 in `faithful` mode and 1 in `statements` mode. Otherwise it reports `fail` when a process exits 1 with R7's refusal line, when the manifest gate refuses the tree, or when an export does not match `exports.sha256`. All three runs of every comparator are made before judging, and a refusal in one is `fail` even when another run is an `error`.
- **R11.** C19's `counts` in `results.json` hold n and u for each of the three runs of each comparator. Its reason and logs stay in the run directory and are not published, as for C9 to C11.
- **R12.** `scripts/ExportCheck.lean` is an attested input: it is in `_input_paths` and `_required_inputs` of `audit_external.py` and in `_required_inputs` of `render_audit_site.py`, the last only where the recording commit holds the file, so pages of earlier runs still render.
- **R13.** The audit page of a run whose C19 passed states that every constant in the exports was compared with the `.olean` files by a reader independent of the exporter, that the challenge's statements were compared with the solution's `.olean` files without `lake comparator`, that Lean's `.olean` loader, compiler and runtime are shared by the checks, and that binder names and kinds are not compared. The page of a run without a passing C19 states none of the first two.
- **R14.** Stage 1 accepts `scripts/ExportCheck.lean` as a Lean source outside a project by its exact path, and still refuses any other new `.lean` file under `scripts/`.
- **R15.** ADR-0007 has a dated amendment for C19 stating what it adds to the trust argument and the components it shares with other checks. `CLAUDE.md` names the checker and C19, and says a move to Lean v4.38 or later starts with extending the checker's format support. The Backlog holds rows for that extension and for an `.olean` reader written outside Lean.
- **R16.** A test compiles the checker under each `audits/*/audit.json` toolchain other than the root one and runs R8's cases with that toolchain's exporter (the audit tools' `lean4export` below v4.35.0, `bin/leanexport` from it). It names each toolchain it covered, and skips one that lacks the toolchain or its exporter with a message naming the remedy.
- **V1.** Euclid audits on `claude` and on workstation pass with C18 and C19 and are recorded; both report the C19 counts 688, 4,379 and 687.
- **V2.** Beal audits on `claude` and on workstation pass with C18 and C19 and are recorded; both report the C19 counts 1,497, 129,739 and 1,496 for Beal and 837, 129,741 and 836 for FermatLastTheorem. The numbers in V1 and V2 are acceptance values for the current pins, not standing tests.
- **V3.** On a copy of a passing Beal run: a solution export whose `BealConjecture.beal_conjecture` type is replaced makes `faithful` refuse naming that theorem, and a challenge export with that type replaced makes `statements` refuse naming it.
- **V4.** With every other check's result passing, `verdict` returns `fail` for a C19 `fail` and `error` for a C19 `error`. On a copy of a complete Euclid run, with the challenge and solution exports altered alike so that `lake comparator` accepts them and `exports.sha256` updated to match, C19's rules report `fail`.
- **V5.** After V1 and V2, the republished Beal and Euclid pages carry R13's statements.
- **V6.** On `claude`, R16's test runs with v4.34.1 covered, not skipped.
- **V7.** For Euclid and Beal, every module C19 loads resolves to the same `.olean` path as under C9's `lake env` in that tree.
- **N1.** No `.olean` reader outside Lean.
- **N2.** No change to what C3, C9 to C12 or C15 to C17 check or how they judge.
- **N3.** No new third-party dependency and no change to `audits/tools.json`.
- **N4.** No change to any challenge, `comparator.json`, `forbidden.json`, `lean-toolchain` or Mathlib pin.

## Multi-Lens Review

Reviewed at commit: `d58df8b`. The body above was revised afterwards; "Revision" says what changed. Dispositions are the operator's. Requirement numbers in this section are those of `96a12b7`; the round-2 revision then removed R8 and moved R9 and later down by one.

### Goal-Fit

Finding: the statements-only alternative closes both weak claims with a much smaller program (a 52-line probe ran on Euclid and Beal); tying the C12 and C17 kernel verdicts to the `.olean` files was an unstated third goal. Also: no end-to-end case showed the audit verdict changing, no case held a faithfully recorded forbidden axiom, and axioms printed by two of the three runs had no consumer.
Revision: the third goal is stated in Problem; V4 added; R9 has the fourth-axiom case; axioms are judged inside the checker, only for the solution (R8).
Assumption: the strict rules of R3 and R4 accept the real Beal exports; the first prototype did not enforce them. Settled 2026-12-23: a prototype with exact key sets, exact block sets and the literal rules accepted both Beal-family solution exports with unchanged counts.
Disposition: Addressed (operator, 2026-12-23)

### Ergonomics

Finding: the checker was not an attested input; format drift would read as `fail`; CI holds one of the two toolchains; prerequisites and record policy were unstated; a run's count had no expected value.
Revision: R13, R4 with R7 (format version exits 2), the local multi-toolchain test in Testing, R10, R12, and expected counts in V1 and V2.
Assumption: the export format's record kinds and keys stay the same on the next audited toolchain; a diff of `LeanExport` between v4.36.0 and the next release settles it. Not settled; the version gate makes a declared change an `error`, but a key added under the same version would still read as `fail`.
Disposition: Addressed (operator, 2026-12-23)

### Risk

Finding: a Lean panic exits 0, so C19 could pass on default values; `Lean.Json` drops duplicate keys on v4.34.1; checker faults read as `fail`; any n above 0 passed; mutual blocks, `partial` definitions and multi-name `all` lists were unmeasured; the compile location was unstated.
Revision: `LEAN_ABORT_ON_PANIC=1` and the empty-stderr rule (R10, R11); own tokenizer (R1); a refusal line required for `fail` (R11); n plus u must equal an independent count (R11); fixture shapes (R9); compile outside both trees (R10).
Assumption: the prototype enforced R2 to R4. It did not fully; see Goal-Fit's settlement. The `meta` rule remains unmeasured on real exports by a checker; both toolchains' exports open with format version `3.1.0`.
Disposition: Addressed (operator, 2026-12-23)

### Adversarial Spec Review (comparison/judge designs only)

Findings: (1) demonstrated: `statements` could pass a challenge and solution whose structures differ only in a constructor's field type, because "reached" was undefined; `lake comparator` rejects that pair. (2) demonstrated: the panic exit. (3) demonstrated: the solution tree can shadow `import Lean`. (4) axioms were judged by printed names, which can be forged. (5) the source of the targets and pinned theorems was unstated. (6) a crash exited as a refusal. (7) R9 left most record fields untested. (8) R9 did not pin refusal reasons.
Revision: R5 defines "reached", takes whole blocks and refuses unexplained unreached records; R10; R8; R10 and R5's subset rule; R7 and R11; R9 extended and its reasons pinned.
Disposition: Addressed (operator, 2026-12-23)

### Round 2 (reviewed at `96a12b7`)

All four reviews were rerun by fresh agents because the first revision changed the design.

- **Goal-Fit.** Findings: V4 could hold without C19 doing anything, since a partial run is never `pass`; the run-time module path was unstated; R8's axiom rule duplicated C11, whose judgment `faithful` already carries to the `.olean` files; the shared compiler and runtime were undisclosed; u was not kept. Revision: V4, R10, R8 removed, R14 and section 3, R12. Assumption: C19 resolves modules to the files C9 to C11 use; V7 settles it.
  Disposition: Addressed (operator, 2026-12-23)
- **Ergonomics.** Findings: format `3.2.0` arrives with v4.38 and one source cannot name a constructor older toolchains lack; the multi-toolchain test was prose, silent when it covered nothing, and named no exporter; fixture totals differ by toolchain; unknown keys read as `fail`. Revision: section 2 and R16 state the v4.38 procedure; R17 and V6; R9 compares with an independent count; R4 exits 2 on unknown kinds and keys. Assumption: one source serves every audited toolchain; true for v4.34.1 and v4.36.0, expected false at v4.38, handled then.
  Disposition: Addressed (operator, 2026-12-23)
- **Risk.** Findings: reproduced, R3 and R5 refused faithful exports in which a mutual definition's sibling is unused, a defect the first revision introduced; V4 as above; the compile and run environments were underspecified. Revision: R3, R5, R9's mutual pairs, R10. Assumption: a faithful export records every name its records mention, `all` included; settled as false, hence the revision.
  Disposition: Addressed (operator, 2026-12-23)
- **Adversarial.** Findings: demonstrated, the same mutual-sibling refusal on four honest pairs `lake comparator` accepts; demonstrated, the unreached-record rule caught nothing, because a pinned theorem's `sorry` body contains its statement, so a walker that skipped pinned types still passed with u = 94; the fixture needs the audits' built-in targets; `fail` and `error` had no precedence; R9 missed several failure classes. No unfaithful export or mismatched pair was found that a correct implementation passes. Revision: R3, R5 and R11 (unreached is exactly `sorryAx`), R9, R11. The literal rule was dropped as redundant.
  Disposition: Addressed (operator, 2026-12-23)

The round-2 revision was not put through a third lens round: the external review reads it next.

## External Review

### Round 1 (reviewed at `1372a1cd16ef032d0aac17edd63a92f3bcaca6e3`)

Report: [round1.md](2026-12-23-export-faithfulness-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | R9 starts the checker through the system loader with an explicit library path; R8 has the planted-library test with a positive control; section 2 states the hazard. The release checks' share of it was already a P2 Backlog row, now extended | unjudged | |
| F1.2 | Fixed | `LEAN_SYSROOT` removed from R9's settings; `lake env` supplies it | unjudged | |
| F1.3 | Fixed | R10 lists the manifest gate's refusal as `fail` | unjudged | |
| F1.4 | Fixed | R8: the weakened walk is a patched copy of the source, and a patch that does not apply fails the test | unjudged | |
| F1.5 | Fixed | R15 requires the ADR-0007 amendment | unjudged | |
| F1.6 | Rebutted | The review procedure asks the operator for dispositions after this round, and the author may not write them | unjudged | rebuttal accepted (2026-12-23) |

Stopped: reviewer recommended stopping in round 1

## Amendments

- finding R16 (2026-12-23, reviewer A): DIFFERS — OtherToolchainTests (tests/test_export_check.py:1874) reruns only the CheckerCase subclasses of that file, so R8's planted glibc-named library case (C19LaunchTests in tests/test_audit_external.py) runs under the root toolchain only; the compile, exporter choice, `covered` line and skip messages match.
- R16 reviewed: fixed by "test(audit): plant the library under every audited toolchain"; the planted-library cases now run on v4.34.1, the only audited toolchain other than the root one, and a test fails if an audited toolchain has no launch class
- finding R2 (2026-12-23, reviewer A): DIFFERS — Every listed field and the kind are compared and refused by name in compareEntry (scripts/ExportCheck.lean:686), but a safety, reducibility hint or quotient kind whose text is outside the reader's known values (e.g. safety `total`) ends in exit 2 `line N: unknown safety total` (lines 456-467, 492; pinned by test_unknown_values, tests/test_export_check.py:1255) instead of a refusal naming the constant, and R4's exit-2 list covers only unknown record kinds, node kinds and keys, not values.
- R2 reviewed: an unknown value is no judgment under R4 as amended below; R2 governs values the reader knows
- R4 -> The reader refuses a missing or duplicate key, a name, level or expression index that is out of order or undefined, invalid JSON, and trailing bytes on a line. A first line that is not a `meta` record of format version `3.1.0`, a second `meta` record, and an unknown record kind, node kind, key, or safety, reducibility hint, quotient kind or binder kind value are no judgment: exit 2 naming what was found. — operator, 2026-12-23: "yes"; an unknown value most likely means a newer export format, which must not read as a failed proof, and neither outcome can be a pass

## Spec alignment (2026-12-23)

- spec: docs/superpowers/specs/2026-12-23-export-faithfulness-design.md
- anchor: dc1bfbc3f97458c71ac6922667b55e5d3cfc9e00
- in scope: R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16
- out of scope: none

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |
| R2 | A | DIFFERS | Every listed field and the kind are compared and refused by name in compareEntry (scripts/ExportCheck.lean:686), but a safety, reducibility hint or quotient kind whose text is outside the reader's known values (e.g. safety `total`) ends in exit 2 `line N: unknown safety total` (lines 456-467, 492; pinned by test_unknown_values, tests/test_export_check.py:1255) instead of a refusal naming the constant, and R4's exit-2 list covers only unknown record kinds, node kinds and keys, not values. | - R2 reviewed: an unknown value is no judgment under R4 as amended below; R2 governs values the reader knows |

### Reviewed

- R16 reviewed: fixed by "test(audit): plant the library under every audited toolchain"; the planted-library cases now run on v4.34.1, the only audited toolchain other than the root one, and a test fails if an audited toolchain has no launch class
- R2 reviewed: an unknown value is no judgment under R4 as amended below; R2 governs values the reader knows

### Verifications

- V1: 2026-12-24: euclid/20261223T230851Z (claude) and euclid/20261224T150144Z (workstation) pass 19 of 19 with C18 and C19; C19 counts 688, 4,379 and 687 on both; exports.sha256 identical. An earlier workstation run passed too but carries the claude run's id, so it is not recorded
- V2: 2026-12-24: beal-385/20261224T011534Z (claude) and beal-385/20261223T231335Z (workstation) pass 19 of 19 with C18 and C19; C19 counts 1,497, 129,739 and 1,496 for Beal and 837, 129,741 and 836 for FermatLastTheorem on both; exports.sha256 identical
- V3: 2026-12-23, copy of beal-385/20261222T223834Z: with the type of BealConjecture.beal_conjecture replaced in both exports, faithful (challenge and solution) and statements each refused naming it
- V4: 2026-12-23: verdict tests pass; on a copy of euclid/20261222T230644Z with both exports altered alike, C12 passed and C19 failed naming Euclid.infinite_primes_mathlib_form
- V5: 2026-12-24: `make audit-site` published master 99129e7 as gh-pages b21886d; the live Euclid and Beal pages are byte-identical to it and carry all four of R13's statements
- V6: 2026-12-23, claude: OtherToolchainTests printed covered leanprover/lean4:v4.34.1
- V7: 2026-12-23, Beal comparator on claude: 6,776 solution and 10,745 challenge modules resolve to the same paths under C19's launch and C9's; Euclid and FermatLastTheorem not compared
