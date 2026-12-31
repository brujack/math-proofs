Tools: Read, Bash, SubagentHandback

The core design is right. The specimens run as ordinary families through the unchanged tool, the expectations are written down first with a reason, the `fail` set must match exactly, and an honest control exposes a run that refuses everything. I recomputed the check statuses from the seven raw `results.json` files in scratch (commit e920189). Every specimen matches the table in Design section 3, including `changed-definition`. The "not run" rule in R7 also holds against `_unmet`, `_not_run_name` and `PREREQUISITES`: a memory refusal or a failed source attestation cannot pass as a chained refusal. Do not change those parts.

## F1.1 R10 compares one file, but the tool is several, and the Beal page will say "different version" from the first day

**Defect.** R10 decides "same version of the audit tool" from `scripts/audit_external.py` alone. The attested shared inputs also include `scripts/ExportCheck.lean` (all of C19, one of the three checks that catch three of the six fakes), `audits/tools.json` (tool pins), the patches, and `audit_sources.py`, `audit_toolchain.py`, `audit_mathlib.py` and `audit_jobs.py`. Design section 7 says "when an attested file of the audit tool changes", which is a wider rule than R10.

**Failure.** A change to `ExportCheck.lean` or `tools.json` alone leaves every real page saying "same version", although the checker that refused the fakes is a different one.

**Measurement.** Python 3 on Linux: I compared the `inputs` of the trial `known-bad-honest` run with each family's newest recorded run, leaving out the per-family files.

| Family | Lean | Same `audit_external.py` | Shared inputs that differ |
| --- | --- | --- | --- |
| `openai-bsd` | v4.34.1 | yes | none |
| `beal-385` (20261227T215150Z) | v4.34.1 | no | `ExportCheck.lean`, `audit_external.py`, `audit_jobs.py` |
| `euclid`, `fib` | v4.36.0 | no | the same three, and the lean4lean patches |

The question came from a reader of the Beal page. N1 says no other family runs again, so that page will answer "yes, it can fail, but these runs used another version of the tool". The spec does not mention this.

**Fix.** R10 compares every shared attested input (all `inputs` keys outside `audits/<family>/`) and the Lean version, and names what differs. Record the Beal consequence in Design section 7. Either accept it, or plan a Beal re-run and amend N1. This changes R10, Design section 7 and possibly N1.

## F1.2 R5 lets `audit-prune` delete the runs that contradict the claim

**Defect.** R5 drops the "verdict `fail`, not recorded" protection for every `known-bad-*` family, because "a fail is the normal result". That is false for `honest`. It is also false for a fake that failed with the wrong set of checks.

**Failure.** `honest` fails once, or `hidden-sorry` fails without C7. The operator does not record that run, re-runs, and records a good one. In `_keep_reason` (`scripts/audit_prune.py`), an unrecorded run older than the newest recorded one is kept only through `WAITING`. With `fail` removed, the next prune deletes the only evidence that a check missed a cheat. Nothing in the spec requires a contradicting run to be recorded, so the page can say "refused as expected" with no trace of it. I read this from the code and did not run it.

**Fix.** R5 stops protecting an unrecorded run only when the family is not `honest` and the run's `fail` set equals the ids in `expected`. Add one rule: every finished full run of the counted commit and inputs is recorded, or its omission is stated in the PR. This changes R5, and adds a prune test for an `honest` fail and for a fake with a wrong `fail` set.

## F1.3 The evidence file does not say which text was found

**Defect.** R6 stores the hash of the recorded `results.json` and the ids of the checks whose text was found. It does not store the text, or a hash of it. `audits/known-bad.json` can change later and the old evidence still counts.

**Failure.** Someone edits an expected text after the runs, for example to tighten a vague one. R7 still finds every id named, and the page still says "refused as expected" for a text that was never searched for. The raw run may already be pruned, so nobody can check.

**Fix.** The evidence file stores the sha256 of each expected text (or of the specimen's entry). R7 treats a mismatch as "evidence incomplete". The script reads the expectations from `origin/master`, as `make audit-record` does for its inputs. This changes R6 and R7, and adds one judge test.

## F1.4 Nothing stops an expected text that also appears when the check passes

**Defect.** R2 asks only for a non-empty text. The spec lists no actual texts and sets no rule for choosing one.

**Failure.** The raw logs carry ordinary words on success. `KnownBad.goldbach` is in the passing C7 and C10 logs of `altered-statement`. `WARNING: Sandbox disabled, this run is not trustworthy.` is in the C12 log of both `honest` and the refused fakes. Either text would satisfy R6 and prove nothing about the reason. That is the gap the evidence file was added to close.

**Fix.** Put the texts in the spec's table. The trial runs already supply good ones:

| Check | Text in the trial output |
| --- | --- |
| C7, C11 (`hidden-sorry`) | `sorryAx` |
| C10 (`extra-axiom`) | `KnownBad.Nat.split_even: an axiom` |
| C12, C17 (`altered-statement`, `hidden-assumption`) | `theorem statement do not match` |
| C12, C17 (`changed-definition`) | `Const does not match between challenge and target` |
| C19 | `type differs` or `value differs` |
| C9, C15 | `declaration type mismatch` |

Add to R6 that the script refuses a text also found in the same check of a given `honest` run. This changes R2 and R6.

## Smaller items

- F1.5 Design section 4 says a recorded run "keeps only the status of a check". That is not true of C12 and C17: their logs are recorded, cut to Lake's fixed lines (`RECORD_VOCABULARY`). I ran `_c12_vocabulary` on the trial logs. For `skipped-kernel` it keeps "rejected the solution" for all five kernels. For the statement fakes it withholds the reason, so the evidence file is still needed. Correct the sentence. The page can cite the recorded log for `skipped-kernel`.
- F1.6 One recorded run with a timeout or another transient `error` makes a specimen "Not as expected" until the commit or inputs change, because R7 requires every run in the group to match. Say how that is cleared, or show it as its own reason on the page.
- F1.7 `audits/known-bad.json` is not a stage-1 trigger. `pre_push_plan.plan(["audits/known-bad.json"], [])` returns `['lint', 'test-python']`, while `audits/rejudge-reasons.json` returns `['stage1', 'lint', 'test-python']`. Add it to `_AUDIT_LISTS` with R2, and to the PR-only list in `CLAUDE.md`, since it is reviewed like a `site.json`.
- F1.8 Two machines that start in the same second share a stamp (`audit_prune.py` says so). `make audit-known-bad` should check that the raw run and the record agree on `finished`, `machine` and `verdict` before it hashes the record.
- F1.9 Stale or incomplete text: Measurements says the repository "holds six small Lean projects" and the index row says "six specimens", but there are now seven. The list of checks that no specimen makes refuse leaves out C6, which is informational and never counts. V3 reads as pending although Measurements already gives its result.

There is no earlier external round, so there are no `Author response` rows to answer.

Fix F1.1 to F1.4 in the spec before the plan: F1.2 and F1.4 affect PR1, F1.1 and F1.3 affect PR2. Each is a change of a sentence or two to a requirement, and none moves the design. The smaller items can go into the plan. Another review round is not worth running; the judge's unit tests will find the rest.

Recommend: stop
