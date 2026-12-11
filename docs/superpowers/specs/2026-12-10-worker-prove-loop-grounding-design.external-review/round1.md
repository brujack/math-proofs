Tools: Read, Bash, SubagentHandback

The design is close and should not move much. Keep these as they are: the narrowing to the one-shot loop; running the lookup inside the same job under the same lock (`pipeline._execute` deletes the job directory in its `finally`, so nothing else works); `signatures: done <n>`, which tells an all-local lookup from a dead one; the `!X`-replaces-`X` rule; and keeping `lookup_ok` separate from `sandbox_ok`. I checked the premise against the code. `_build` raises `"\n".join(findings)[-DETAIL_KEEP:]` (pipeline.py:89), `build_prompt` never sends the previous proof (lean_worker.py:309–326), and `/check` reads `_unavailable()` before it takes the lock (lean_worker.py:604). The spec states all three correctly. My two findings are both in R5's Lean semantics, the one part the archive cannot cover.

## F1.1 Projection resolution will report common valid names as UNKNOWN

**Defect.** R5 resolves `P.s` through "the conclusion of P's type, after its ∀ binders". The v7 generator implemented that with `forallTelescopeReducing` (gen3.py.txt line 49), and an implementer copying v7 will do the same. A reducing telescope whnf-unfolds a conclusion whose head is a definition that reduces to a pi, and keeps going.

**Failure.** For `one_ne_zero.symm`, `two_ne_zero.symm` or `Euclid.infinite_primes.mono`, the conclusion `a ≠ b`, `¬ p` or `Set.Infinite s` reduces through `Ne`, `Not` or `Set.Infinite` to `… → False`. The head becomes `False`, `False.symm` does not exist, and the first component is a constant. So the mode prints `UNKNOWN one_ne_zero.symm; nearest:`, telling the model that a name Lean accepts does not exist. That is round 1's false-UNKNOWN defect again. The Evidence shows the model drops every name it is told is unknown (7/7, 5/5, 8/8), so it will abandon a correct name.

Lean's own field resolution tries the unreduced head first (`Ne.symm`) and unfolds only on a miss. The fixed head for `Nat.Prime p` is safe for a different reason: as I recall, `forallTelescopeReducing` passes the unreduced body when whnf does not reach a pi.

**Why V6 and R11 miss it.** The v7 archive's projection names are only `Nat.not_lt.mp` plus local-prefixed names such as `hp.pos.ne'` and `hmod.symm` (counted from the logs' `names`). None of R11's fixture cases has a definition-headed conclusion either.

**Measurement.** Unmeasured. Lean is installed only under the real home, which I may not read. To check, run this in bwrap on a core module: `#eval show MetaM _ from do forallTelescopeReducing (← getConstInfo ``Nat.one_ne_zero).type fun _ b => return b.getAppFn.constName?`, or the same with any constant typed `a ≠ b` and no explicit arguments. If it prints `some False`, the defect is real.

**Fix.** R5 should resolve the way Lean's field notation does: strip the syntactic ∀ binders (no whnf), try `C.s` for the head `C`, and on a miss unfold the head one step and retry. Add an R11 fixture case: a constant typed `a ≠ b` with `.symm` prints `KNOWN … -> <that constant>`.

## F1.2 An environment that fails to load gives an "ok" lookup

**Defect.** v7 ran the query as a file through `lake env lean`, so any error loading the imports or elaborating the prefix made `lean` exit non-zero, which v7 recorded as `failed:exit`. The merged mode is a `--run` program that elaborates the text itself. R5 says it exits 0 unless the module source is missing, and says nothing about error messages from the header or prefix. `parseWithoutElab` (CheckProofs.lean ~575–598) shows the existing pattern: errors are collected into an array, not turned into an exit status.

**Failure.** As I recall, `processHeader` returns an empty environment plus an error message when an import cannot be loaded. Then:

- names starting with `Nat.` print nothing, because `Nat` is not a namespace in an empty environment;
- `!` names print an empty nearest list;
- the run ends `signatures: done <n>`.

R7 records this as `ok known=0 unknown=<k>`, the opposite of what the done line was added to show. The core-only probe cannot see a Mathlib load failure. V4's "some feedback has a KNOWN line" catches only a failure on every run, not one confined to a single job. The same silence covers any prefix that elaborates differently after R5's `module`/`public` rewrite.

**Fix.** Add to R5: when the header or the elaborated prefix logs any error-severity message, print `signatures: <module>: <first error>` and exit 1. R7 then reports `exit 1`. Add an R11 fixture case with a broken import. Warnings, such as a sibling theorem's `sorry`, stay allowed.

## F1.3 A failed probe now disables the whole worker at deploy

**Defect.** R10 makes `selftest` exit 8 on `lookup_ok` false. The Design also says the ansible role's rescue "stop[s] and disable[s] the worker" when `selftest` fails. So a broken advisory lookup takes `/check` down at every redeploy. That is the failure round 4 removed at run time, now moved to deploy time, and it conflicts with "a broken lookup must not refuse `/check` or `/prove` jobs".

**Fix.** This is a decision for you: either refuse to deploy a broken lookup, or warn and keep `/check` up. If you keep exit 8, state in R10 and the ADR that the lookup is a deploy gate. If you do not, `selftest` prints the FAIL line and exits 0, or uses a distinct exit code the role does not rescue on.

## Smaller items

- **F1.4** (re-raises round 6's `requireInProject` row). In `requireInProject` (CheckProofs.lean ~1349), the line `<mode>: <module>: <reason>` goes to stdout only for modes in `isCandidate` (`candidate`, `candidate-pre`, `locate`). Every other mode `throw`s to stderr. R5 names the source list and the optional list but not `isCandidate`, so R11's missing-source test would fail as written. Name all three lists.
- **F1.5** R11 tests "a forbidden name absent from the result" against the R5 mode. The mode takes no forbidden list: dropping and filtering are R6's Python. Move that case to the pipeline tests.
- **F1.6** "Budget" names two things: the probe's 60 s time budget and the mode's `--budget <n>` comparison count. An implementer could pass `--budget 60`. Rename the probe's to "timeout".
- **F1.7** The Design says reading the sandbox verdict after the lock means "a job never runs on a verdict older than the lock wait". `/prove` reads it once in `_prove_claimed` and then runs for up to 12600 s. Limit the sentence to `/check`.
- **F1.8** The first probe now delays the bind by up to 60 s plus the self-test. I could not read the role's `/health` wait in terraform_ansible. Confirm it allows that, or V1's redeploy can fail.

Checked and not raised:

- the lock arithmetic (630 s wait against a 600 s hold);
- `CHECK_TIMEOUT_S` of 1800 against 630 + 300;
- V6's comparability with v7's harness: the names and the findings source match;
- the `ppExpr` scope: Euclid has no `open`.

No previous External Review round, so there are no `accepted` / `not accepted` lines.

Fix F1.1 and F1.2 before the plan; both are local changes to R5 with one fixture test each. F1.3 needs your decision, recorded in R10. The rest can wait for the first red tests. Another round is not worth it: once these are folded in, red tests will find the rest more cheaply.

Recommend: stop
