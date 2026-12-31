# Known-bad proofs through the whole audit

- **Date:** 2026-12-31
- **Status:** Draft, in review
- **Asked by:** the operator (2026-12-31), after an outside reader of the Beal page asked "can the harness fail?"

## Problem

The audit site shows four audits, and all four pass. A reader cannot tell an audit that checks from one that always says "pass". The tool's own tests feed single checks bad input, but no recorded run shows a bad Lean proof going through the whole audit, and the site says nothing about it.

## Measurements (2026-12-31, `claude`, math-proofs at 0a075a3 with untracked audit inputs, one processor model, nothing recorded)

[math-proofs-known-bad](https://github.com/brujack/math-proofs-known-bad) (public, operator's yes 2026-12-31) holds six small Lean projects. Five claim Goldbach's conjecture, which nobody has proved, and cheat in one way each. The sixth proves it honestly up to 100. All six build with `lake build --wfail`.

| Specimen            | `#print axioms`       | Verdict | Checks with status `fail` | Checks with status `error`         |
| ------------------- | --------------------- | ------- | ------------------------- | ---------------------------------- |
| `honest`            | three standard axioms | pass    | none                      | none                               |
| `hidden-sorry`      | shows `sorryAx`       | fail    | C7, C11                   | C12, C13, C16, C17, C19 (need C11) |
| `extra-axiom`       | shows the axiom       | fail    | C7, C10, C11              | C12, C13, C16, C17, C19 (need C11) |
| `altered-statement` | clean                 | fail    | C12, C17, C19             | none                               |
| `hidden-assumption` | clean                 | fail    | C12, C17, C19             | none                               |
| `skipped-kernel`    | clean                 | fail    | C9, C10, C12, C15, C17    | none                               |

The audited commit was 9dc7df6, on Lean v4.36.0. One full audit takes about 7 minutes, three at a time, and leaves 7 GB.

The first trial, on an earlier layout of the specimens, failed all six at C5, the honest one included, for a reason that had nothing to do with the cheats. Two things follow. A `fail` alone does not show that a cheat was caught. The honest specimen is what exposes a run that refuses everything.

After the first review the specimens were moved to the toolchain of the Beal and weak BSD audits (commit e920189 of the specimens' repository, one processor model). All seven behaved as the table in Design section 3 says. The prediction for `changed-definition` was committed here in d01b792, before the run started at 19:57:57Z, and it held: C12, C17 and C19 refused, and no other check. C19 said "KnownBad.SumOfTwoPrimes: value differs". Moving from Lean v4.36.0 to v4.34.1 changed no specimen's result.

## Design

### 1. The specimens are ordinary audit families

Seven directories `audits/known-bad-<specimen>/`, each with `audit.json`, a targets file and `Sanity.lean`. They run, are recorded and are read like every other family. The audit tool does not change, so no other audit has to run again.

They use Lean v4.34.1 and the Mathlib commit of the Beal and weak BSD audits, with the same lean4lean patch. On another toolchain they would test a setup that no reader asks about.

### 2. Seven specimens

The six above, and `changed-definition`: the theorem's text is exactly the challenge's, but a definition it uses has another body. The weak BSD challenges hold definitions, and no specimen of the first six has one.

The honest one gets a second file and a definition of its own, because the fakes use both.

### 3. What each must do is written down first, with the reason

`audits/known-bad.json` holds, per specimen, one plain sentence about the cheat and, for each check that must refuse it, a text that the check's own reason or log must contain. It is reviewed by the operator like a `site.json`.

| Specimen | Must refuse | Why these |
| --- | --- | --- |
| `hidden-sorry` | C7, C11 | both look for axioms beyond the three; `sorry` is the axiom `sorryAx` |
| `extra-axiom` | C7, C10, C11 | the same, and C10's lean4lean patch refuses any axiom that a project file declares |
| `altered-statement` | C12, C17, C19 | the three that compare the statement with the challenge |
| `hidden-assumption` | C12, C17, C19 | the same: the assumption is part of the compiled statement |
| `changed-definition` | C12, C17, C19 | **predicted on 2026-12-31, before its first run:** the same three compare the definitions a statement uses |
| `skipped-kernel` | C9, C10, C12, C15, C17 | the five that check the proof again with a kernel |
| `honest` | none | |

Some passes look odd and are right. C9 and C15 accept an axiom, because it is well typed and they do not judge axioms. C10 accepts `hidden-sorry`, because `sorryAx` is declared by Lean and not by the project. C19 accepts `skipped-kernel`, because it compares files and does not check proofs.

### 4. When a specimen counts as refused as expected

A recorded run keeps only the status of a check, for example `C12: fail`, and not its reason: the audited code chooses no text in the record (ADR-0007). So the reason is checked before the run directory is pruned, by a new script outside the audit tool. `make audit-known-bad RUN=<run directory>` looks for each expected text in the raw run and writes `docs/known-bad/<family>-<stamp>.json`: the sha256 of the recorded `results.json` and the checks whose expected text was found. No text from a log is copied.

There are three results:

- **Refused as expected** (for `honest`: passed). There are runs of one commit and the same inputs on at least two processor models. In each, the checks with status `fail` are exactly the expected ones, the evidence file names all of them, and every check with status `error` was not run because a check it needs did not pass, a chain that ends in an expected refusal. That chain is computed from the record: the check's recorded name says "not run", and the needs are `audit_external.PREREQUISITES`.
- **Evidence incomplete.** One processor model, no run, or no evidence file, and nothing that contradicts the expectation.
- **Not as expected.** Everything else.

Exact equality is deliberate. A check that stops catching a cheat and a check that refuses for a new reason both change what the page claims, and someone should look.

### 5. The page

`known-bad/index.html` on the audit site, titled "Can this audit fail?", built only from `audits/known-bad.json`, the evidence files and the recorded runs:

- It opens with the result: how many fakes were refused as expected on two processor models, and whether the honest one passed. When one is not as expected, it opens with "Not as expected" and names it.
- A table with one row per specimen: the cheat, the result, the checks that refused it, a link to the specimen at the audited commit and a link to its own run page. A check that did not run is shown as "not run, because C11 had already refused it", never as a refusal.
- It names the fakes that Lean's own axiom report (C7) accepted.
- It shows the Lean version, and each real audit page that links here says whether its own runs used the same version of the audit tool.
- It says what it does not show: these are known cheats, chosen by the author of the audit. No specimen makes S0, C1 to C5, C13, C14, C16 or C18 refuse. Lake's comparator was never shown to refuse a `sorry` or an axiom, because C11 stops the run before it. And when the challenge itself states the wrong thing, no check notices: that is what the reader has to judge.

### 6. No specimen may look like a real result

Each `known-bad-*` page opens with a banner that says the proof is a test specimen, and, for a fake, that it is wrong on purpose and Goldbach's conjecture is not proved. The site's index lists the specimens under their own heading, after the real audits. Both come in PR1, before any specimen can be published.

### 7. Living with them

- PR1 adds the inputs, the banners and the README rows with the verdict "not recorded yet". Then the runs on `claude` and `workstation`, from master. PR2 adds the records, the judge and the page.
- `make audit-prune` keeps older failed runs for inspection. For `known-bad-*` families a fail is the normal result, so it does not.
- When an attested file of the audit tool changes, the page says that the specimens were run with an older version. They are run again with the next real audit that is recorded: 14 runs, about 20 minutes on each machine.

## Verification

- Unit tests for the judge, each failing for one reason, on records that went through the tool's own redaction: an expected check passes; an extra check fails; an `error` that is not "not run"; an `error` whose needs end in no expected refusal; one processor model; an `away` check; unreviewed inputs; two runs that disagree; no evidence file; an evidence file for another `results.json`; `honest` fails; no run at all.
- A test that every `audits/known-bad-*` directory has an entry in `audits/known-bad.json` and the reverse.
- A render of the real records, read before the PR is ready.

## Requirements

- **R1.** `[PR1]` `audits/known-bad-<specimen>/` exists for `honest`, `hidden-sorry`, `extra-axiom`, `altered-statement`, `hidden-assumption`, `changed-definition` and `skipped-kernel`, each `audit.json` naming `https://github.com/brujack/math-proofs-known-bad.git`, one commit for all seven, toolchain `leanprover/lean4:v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- **R2.** `[PR1]` `audits/known-bad.json` maps each specimen to an object with a non-empty `cheat` text and an `expected` object from check id to a non-empty text, which is empty exactly for `honest`; stage 1 of `scripts/check_project_readmes.py` refuses a `known-bad-*` family without an entry, an entry without a family, and an id that is not a check.
- **R3.** `[PR1]` Each `known-bad-*` page opens with a banner that says it is a test specimen and, for a fake, that the proof is wrong on purpose and Goldbach's conjecture is not proved; the site index lists specimens under a heading of their own after the other projects.
- **R4.** `[PR1]` The root README lists the seven specimens in a second table under `## Audits` with the header `Audit | Proof | Verdict`, each with its page link; the verdict is "not recorded yet" until PR2, which names the checks that refused it.
- **R5.** `[PR1]` `make audit-prune` does not keep an older unrecorded run of a `known-bad-*` family because its verdict is `fail`.
- **R6.** `[PR2]` `make audit-known-bad RUN=<run directory>` writes `docs/known-bad/<family>-<stamp>.json` with the sha256 of the recorded `results.json` and the expected checks whose expected text is in that check's raw reason or log, and copies no text from either.
- **R7.** `[PR2]` A specimen is shown as "refused as expected" (`honest`: "passed") only when its runs with the newest finished run's commit and inputs come from at least two processor models with reviewed inputs, and in each of them the set of `fail` checks equals the ids in `expected`, an evidence file for that `results.json` names all of them, no check is `away` or absent, and every `error` check has a recorded name ending in "not run" and a chain of `PREREQUISITES` that ends in an expected check with status `fail`; it is "evidence incomplete" when only runs, models or evidence files are lacking, and "not as expected" otherwise; `honest` must also pass by the rule of the other families.
- **R8.** `[PR2]` The site has `known-bad/index.html`, titled "Can this audit fail?", which opens with the count of fakes refused as expected and whether the honest specimen passed, or with "Not as expected" and the specimens concerned, and has one table row per specimen with the cheat, the result, the checks that refused it, the checks not run and why, a link to the specimen at the audited commit and a link to its run page.
- **R9.** `[PR2]` That page names the fakes whose C7 passed in every counted run, the Lean version, the checks that no specimen makes refuse, and says that these are known cheats chosen by the audit's author, that catching them does not show that every cheat is caught, that the comparator is not shown to refuse a `sorry` or an axiom, and that no check notices a challenge that states the wrong thing.
- **R10.** `[PR2]` Every page of a family that is not a specimen links to that page and says whether its own main run used the same `scripts/audit_external.py` as the specimens' runs.
- **V1.** Each specimen has a recorded run on `claude` and on `workstation`.
- **V2.** The rendered page was read against the recorded runs, and one flipped status in a copy of a record made it open with "Not as expected".
- **V3.** The first run of `changed-definition` is compared with the prediction in this spec, and the result is stated in PR1 whichever way it went.
- **N1.** No attested audit file changes, and no other family runs again.
- **N2.** No page, README or commit says that Goldbach's conjecture is proved or that the audit catches every bad proof.
- **N3.** The specimens do not enter `math-proofs` as Lean source.

## Multi-Lens Review

Reviewed at commit: `400fefc` (four reviewers, 2026-12-31). The design above is the revision.

### Goal-Fit

Finding: The specimens ran on Lean v4.36.0, while the audits a reader doubts ran on v4.34.1 with another lean4lean patch. The judge compared which checks failed and not why. The page did not say that a wrong challenge goes unnoticed.
Assumption: The specimens are refused by the same checks on v4.34.1. It held (Measurements).
Disposition:

### Ergonomics

Finding: PR1 could not pass stage 1 without README rows. Fakes could be published without a banner between the PRs. The page would go stale without saying so. `audit-prune` would hoard failed runs (104 GB on `claude` that day). "Not as expected" also covered a missing second run.
Assumption: The same checks refuse on `workstation`. Settled by V1.
Disposition:

### Risk

Finding: The rule for `error` checks could not be computed from a recorded run, because the record drops the reason. PR1 could not pass stage 1, and a second table needs the existing header.
Assumption: As for Ergonomics.
Disposition:

### Adversarial Spec Review (comparison/judge designs only)

Finding: The judge ignored reasons. The expected lists were observed first and not derived. No specimen changed a definition. The page has to say which checks no specimen makes refuse, and that C11 hides the comparator. The honest control lacked the features the fakes use.
Not taken: a specimen whose build-time code attacks the audit's own files. Nobody could say beforehand which check should refuse it. It is a Backlog row.
Disposition:
