Tools: Read, Bash, SubagentHandback

The design is sound, and the theorem statements should not change. I read both programs at `math` `origin/master`. `PerfectNumbers.rust`, `PerfectNumbers.python` and `PerfectNumbers.generator` match the code: trial divisions, loop starts (2, 0, 0), bounds (`bits/2 + 3` inclusive, `range(bit_length)`), the stop at the first number above the limit, and the corrected remainder. Both programs accept N from 1 to 54, so 10^54 in `PerfectNumbers.ten` is right, and `REFERENCE.md` line 192 does call the list theorem-backed. By script, all 24 statements and docstrings agree between skeleton and draft. The six headlines also agree with the scratch challenge, and their statements with the spec. Both sha256 values are correct. The R7 command exits 0 on the draft, as the spec says. Both findings are about that command, which is new in this revision and is the only gate on four of the six banned lemmas.

### F1.1 Run "right after its proof", the section 5 command judges the old build and passes

**Defect.** Mode `forbidden` reads the compiled `.olean`, not the source. `worker_client.py prove --apply` changes the source, and section 5 gives no build step before the check.

**Failure.** The worker returns a body for `PerfectNumbers.zero_prime` that uses `LucasLehmer.order_ω`, the shortcut that section 5 warns about, and `--apply` writes it. The command then reads the `.olean` in which the theorem is still `sorry`, and exits 0. The campaign goes on, and every later proof builds on a body that must be taken out. If the build is also stale when the R7 evidence is made, R7 passes wrongly too.

**Measurement.** Lean 4.36.0, x86_64 Linux, in a scratch copy. I compiled the skeleton, then put a use of `@LucasLehmer.order_ω` into the body of `zero_prime`:

```
forbidden PerfectNumbers.Basic LucasLehmer.order_ω     (source changed, not rebuilt)
rc=0
forbidden PerfectNumbers.Basic LucasLehmer.order_ω     (after recompiling)
forbidden: PerfectNumbers.zero_prime reaches LucasLehmer.order_ω
rc=1
```

**Smallest fix.** Put `lake build PerfectNumbers.Basic &&` in front of the command in section 5. It has to be without `--wfail`, because the other bodies are still open at that point. Say in R7 that the evidence is made from a build of the PR1 head. This changes section 5 and R7.

### F1.2 The command exits 0 for a name that does not exist

**Defect.** Mode `forbidden` gives the same signal for "not reached" and "no such constant". `make check-proofs` closes this gap for the two names in `forbidden.json` by running `forbidden-names` first. The other four names get no such check.

**Failure.** A mistyped or differently encoded `ω`, or a lemma renamed in Mathlib, makes R7 pass without checking anything. The control in section 5 (`LucasLehmer.X.ω_mul_ωb`) shows that the tool can find a lemma. It does not show that these four names are spelled right. They are right today: `#check` accepts all six.

**Measurement.** Same Lean version and platform, on the built draft:

```
forbidden PerfectNumbers.Basic LucasLehmer.order_w
rc=0
forbidden-names LucasLehmer.order_w Mathlib.NumberTheory.LucasLehmer
forbidden: unknown constant LucasLehmer.order_w in Mathlib.NumberTheory.LucasLehmer
rc=1
forbidden-names LucasLehmer.order_ω Mathlib.NumberTheory.LucasLehmer LucasLehmer.ω_pow_formula Mathlib.NumberTheory.LucasLehmer
rc=0
```

**Smallest fix.** Run the existing mode `forbidden-names` on all six names, each with `Mathlib.NumberTheory.LucasLehmer`, before `forbidden`. It takes the non-ASCII names, and no gate has to change, so N2 holds. R7 then asks for both commands with exit 0, and both outputs.

Smaller items:

- F1.3 Section 5 calls a body that reaches a banned lemma "a failed run", but the client reports it as closed. The `factorial` campaign script skips any theorem that has an `rc=0` line in `runs.txt`. If that script is reused, it will skip `PerfectNumbers.zero_prime` after the body is taken out. Say that the operator of the run starts the next one by hand, or that the script reads the ban result, and that the taken-out run counts towards the three.
- F1.4 R2 asks for the skeleton's docstrings in the challenge, but no check is named. The command in R11 compares only the library. Let the same command compare the six challenge entries too. They agree today.
- F1.5 R12 has no check named, and the Goal-Fit review already noted that the gates let an Archive import through. One `grep` of the import lines, with its output in the evidence directory, is enough.

There is no `Author response` table from an earlier round.

F1.1 and F1.2 must be fixed before the first prove run, so before the plan copies the command. Together they are one build step and one more call to an existing mode. F1.3 to F1.5 can go into the plan. I found no defect in the theorem statements, their docstrings, the hypothesis table or the order of proofs, and the fixes are small enough to check by running them, so another round is not worth its time.

Recommend: stop
