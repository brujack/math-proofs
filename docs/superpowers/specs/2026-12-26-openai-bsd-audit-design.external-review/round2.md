Tools: Read, Bash, SubagentHandback

Round 1's repairs are mostly right and should stay. Grouping runs by attested inputs and commit only (R29) closes the lost-failure hole. Judging C10 by module from R15's record gives the site data it can use. Hashing the checkers in the home run (R23, R26) ties the package to what was tested. The PR1 to PR3 requirements no longer read PR4 fields. The recorded runs fit the grouping: the newest two runs of Beal, Euclid and Fibonacci have identical `inputs` on two CPU models. One real defect remains, where the new list rules meet a C10 run that did not finish. The rest is wording.

## F2.1 An unfinished C10 module turns into a permanent `fail` through the expected lists

R12 says C10 **fails** unless the printed entries equal `expected_dupproofs`, with no exception for a module that did not finish. R2 says a module stopped by memory or time is never `fail`, and R10 and R16 make it `error`. R29 then makes the damage permanent: any recorded `fail` with the same inputs withholds the pass, and "for each home run" the observed entries must equal `audit.json`'s.

**Failure 1:** `Transfer.Generate` hits 8 GiB or its hour on one home run. Its `dupproof` and `dupskip` entries are missing, so R12 gives `fail` although nothing was rejected. Once that run is recorded, the family cannot pass for those inputs, whatever later runs show. The way out is to change an input and repeat the home runs and the rented jobs.

**Failure 2:** the status is correctly `error`, and a later home run on the same machine passes. R29's "for each home run" clause still blocks the family, because the first run's entries stay incomplete. A recorded home run that stopped before C10 has the same effect. Design section 4 asks only for passes on two models, no failure and no differing hash.

**Failure 3:** the response to F1.5 says the `away` clauses moved to R22, but R22 has none for C10's rules. R10 ("passes only if every module of the closure has exactly one completed run") and R12 give no C10 status when a module is `away`. If the away module has a listed entry, R12 makes the home run `fail`. This is latent for BSD, because `Frob` prints no duplicate.

**Measurement:** the current tool already handles this, and R12's text would remove it. `_c10_judge` calls `_set_gaps` only when no invocation is `unrun`. I called both functions directly (Python 3.14.8, Linux, `claude`), with an expected dupskip and one module that ran out of resources:

- `_set_gaps` alone: `the dupskip set differs from expected_dupskips`
- `_c10_judge`: `ToolError A: ran out of resources`, which is `error`

**Fix:**
- R12 and R14: an extra entry always fails. A missing entry fails only when the module it belongs to completed, or, for `expected_dupskips`, which names no module, only when every module completed.
- R22: C10 is `away` when every module that ran passed and at least one is `away`.
- R29: apply the list equality only to home runs whose C10 is `pass` or `away`. Extra entries already give `fail` elsewhere.
- R16: add a case where a module that has a listed entry is stopped by its limit, giving `error`. R30: add a positive case, an `error` run beside enough passing runs.

This changes R12, R14, R16, R22, R29 and R30.

## Smaller items

- F2.2 R24 defines a job's `MemoryMax` as its `needs_memory_gib` entry "or a lower figure given in `LIMITS`". Jobs marked by `AWAY`, which are all three jobs in V4 and V5, have no entry, so the rule gives them no limit. V4's 16 GiB is also higher than R10's 8 GiB for a C10 module, not lower. State the default without an entry (8 GiB for a module, R1's figure for a check) and that `LIMITS` may set any figure for such a job.
- F2.3 R1 says `MemoryMax` is R1's figure "unless R10 or R24 sets another". The F1.6 fix made R22 set it too, so R1 should name R10, R22 and R24.
- F2.4 V4 requires the away results to be "rendered", but the judging and page rules are R29 and R31, both `[PR5]`. The renderer's `FINISHED` is `("pass", "fail", "error")` today, so it treats an `away` run as unfinished. Say in V4 or Delivery that V4 runs after PR5, or on its branch, and still before the recorded home runs.
- F2.5 R30 tests only that a pass is withheld, so a rule that always withholds would satisfy it. Add one fixture in the shape of the real audit that passes: two home runs with `away` checks and one `away` module, plus away results on two CPU models.
- F2.6 R23 and R24 compare the tool checkout with the attested inputs. Those are a fixed list; the recorded Fibonacci run names four Python scripts and `ExportCheck.lean`. If the plan puts `audit-pack` or `audit-away` in a new script, that code is not compared. Require every first-party script that runs or judges an away job to be an attested input.
- F2.7 Design section 4 says "no failure can be replaced by a later pass", but R29 sees only recorded runs. R27 keeps and names an unrecorded `fail`, and nothing makes the operator record it. Say in the runbook (R33) that a `fail` of the full audit is recorded before any later run of the same inputs. This rule is instruction-only.

I did not check the trial timings, the AWS sizes and prices, the outside sources, or the patched checker on BSD modules.

F1.1: accepted
F1.2: accepted
F1.3: accepted
F1.4: accepted
F1.5: not accepted — the PR order is fixed, but the `away` clauses the response places in R22 are not there (F2.1, failure 3)
F1.6: accepted
F1.7: accepted
F1.8: accepted
F1.9: accepted

F2.1 must be fixed before the plan, and F2.2 to F2.4 belong in the same edit. All are changes of a sentence or two to existing requirements. F2.5 to F2.7 can go into the plan. The design has stopped moving, and the tests F2.1 adds would show a wrong repair, so another review round is not worth its cost.

Recommend: stop
