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

The audited commit was 9dc7df6. The merge commit 7e68548 has the same tree. One full audit takes about 7 minutes, three at a time.

The first trial, on an earlier layout of the specimens, failed all six at C5, the honest one included, for a reason that had nothing to do with the cheats. Two things follow. A `fail` alone does not show that a cheat was caught. The honest specimen is what exposes a run that refuses everything.

## Design

### 1. The specimens are ordinary audit families

Six directories `audits/known-bad-<specimen>/`, each with `audit.json`, a targets file and `Sanity.lean`, all pinned to 7e68548. They run, are recorded and are read like every other family. The audit tool does not change, so no other audit has to run again.

### 2. What each must do is written down first

`audits/known-bad.json` holds, per specimen, one plain sentence about the cheat and the exact list of checks that must have status `fail` (empty for `honest`). It is reviewed by the operator like a `site.json`.

### 3. When a specimen counts as caught

A specimen is judged from its recorded runs. It behaves as expected only when all of this holds:

- Its runs with the newest finished run's commit and inputs come from at least two processor models, and their inputs are those of the commit that recorded them.
- In every one of those runs, the checks with status `fail` are exactly the expected ones.
- In every one of those runs, each check with status `error` says that a check it needs did not pass, and at least one check it names is in the expected list. Any other `error` is a fault of the run, not a catch.
- No check is `away` or missing.
- `honest` passes by the rule every other family is judged by.

Exact equality is deliberate. A check that stops catching a cheat and a check that starts refusing for a new reason both change what the page claims, and someone should look.

### 4. The page

`known-bad/index.html` on the audit site, titled "Can this audit fail?", built only from `audits/known-bad.json` and the recorded runs:

- It opens with the result: how many fakes were refused as expected on two processor models, and whether the honest one passed. When anything is not as expected, it opens with "Not as expected" and names the specimen and the difference.
- A table with one row per specimen: the cheat, the verdict, the checks that refused it, a link to the specimen at the audited commit and a link to its own run page.
- It says which cheats Lean's own axiom report does not show. That comes from each run's C7 status, not from fixed text.
- It says what it does not show: these are six known cheats, chosen by the author of the audit, and a pass here does not show that every cheat is caught.

Every other audit page links to it from "Trust base and limits".

### 5. No specimen may look like a real result

Each `known-bad-*` page opens with a banner that says the proof is a test specimen, and, for the five fakes, that it is wrong on purpose and Goldbach's conjecture is not proved. The site's index lists the specimens under their own heading, after the real audits. The root README lists them in a second table under `## Audits`.

## Verification

- Unit tests for the judge, each failing for one reason: an expected check passes; an extra check fails; an unrelated `error`; one processor model; an `away` check; unreviewed inputs; two runs that disagree; `honest` fails; no run at all.
- A test that every `audits/known-bad-*` directory has an entry in `audits/known-bad.json` and the reverse.
- A render of the real records, read before the PR is ready.

## Requirements

- **R1.** `[PR1]` `audits/known-bad-<specimen>/` exists for `honest`, `hidden-sorry`, `extra-axiom`, `altered-statement`, `hidden-assumption` and `skipped-kernel`, each `audit.json` naming `https://github.com/brujack/math-proofs-known-bad.git` at commit `7e68548fa552313705893cc8b8e1cd230f5f4ed9`.
- **R2.** `[PR1]` `audits/known-bad.json` maps each specimen to an object with a non-empty `cheat` text and an `expected` list of check ids, which is empty exactly for `honest`; stage 1 of `scripts/check_project_readmes.py` refuses a `known-bad-*` family without an entry, an entry without a family, and an id that is not a check.
- **R3.** `[PR2]` A specimen is shown as behaving as expected only when its runs with the newest finished run's commit and inputs come from at least two processor models with reviewed inputs, every such run's set of `fail` checks equals `expected`, every `error` in them says that a named check did not pass and names one in `expected`, none of their checks is `away` or absent, and, for `honest`, the family passes by the rule of the other families.
- **R4.** `[PR2]` The site has `known-bad/index.html`, titled "Can this audit fail?", which opens with the count of fakes refused as expected and whether the honest specimen passed, or with "Not as expected" and each specimen's difference, and has one table row per specimen with the cheat, the verdict, the checks that refused it, a link to the specimen at the audited commit and a link to its run page.
- **R5.** `[PR2]` That page names the fakes whose C7 passed in every counted run, and says that these are known cheats chosen by the audit's author and that catching them does not show that every cheat is caught.
- **R6.** `[PR2]` Every page of a family that is not a specimen links to that page.
- **R7.** `[PR2]` Each `known-bad-*` page opens with a banner that says it is a test specimen and, for a fake, that the proof is wrong on purpose and Goldbach's conjecture is not proved; the site index lists specimens under a heading of their own after the other projects.
- **R8.** `[PR2]` The root README lists the six specimens in a second table under `## Audits`, each with its page link and the checks that refused it.
- **V1.** Each specimen has a recorded run on `claude` and on `workstation`.
- **V2.** The rendered page was read against the recorded runs, and one flipped status in a copy of a record made it open with "Not as expected".
- **N1.** No attested audit file changes, and no other family runs again.
- **N2.** No page, README or commit says that Goldbach's conjecture is proved or that the audit catches every bad proof.
- **N3.** The specimens do not enter `math-proofs` as Lean source.
