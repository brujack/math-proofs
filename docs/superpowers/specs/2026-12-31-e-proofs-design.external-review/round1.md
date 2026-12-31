Tools: Read, Bash, SubagentHandback

The design is sound, and the parts this revision changed do what their sentences say. I re-ran them on Lean 4.36.0, Mathlib `fc4f59e5`, linux x86_64.

- **Proofs:** `Full.lean` compiles in 19 s. All 18 theorems have no axioms beyond the three allowed ones.
- **Ban:** a separate breadth-first closure walk, not the file's own memoised one, found no banned name behind any headline. The five "also refused" lemmas in section 5 do reach the ban. The two series lemmas do not.
- **Challenge:** I built one with the seven current statements. Preflight, `challenge-pre` and `challenge` (`EChallenge 7 theorems`, rc 0) all accept it, so `E.digits_zeros` and `E.program`, which the spec's own gate trial did not cover, are fine there. I did not run comparator.
- **Module form:** the same proofs compile without warnings as a `module` file, with `Mathlib.Tactic` and named imports in place of `import Mathlib`.
- **Premise:** both programs write `floor(Q * 10^D / P)` by integer division, and their leaves and merges match `hR`. I found no irrationality proof of e in Mathlib, Archive or Counterexamples.

Dropping `a < m` in `E.split`, the wider ban, and using the review's proofs instead of the worker's should all stay.

## F1.1 The proofs PR1 depends on have no durable location

Section 6 says PR1 uses the existing proofs, and Verification cites "one file" as done. The spec gives no path, commit or hash for that file.

- **Failure:** if the session scratchpad is cleaned before PR1, both the input to PR1 and the evidence for "Done already" are gone. Nobody could then check that claim.
- **Measurement:** a `git grep` for `split_no_left` and `expSeries_div_hasSum_exp` over every ref of math-proofs finds only this spec, on `origin/master`. The only copy I was given is `/tmp/claude-1000/s/016323131859/scratchpad/external-review/2026-12-31-e-proofs-design/round1/scratch/Full.lean`. I did not search outside the repo for others.
- **Smallest fix:** commit the file on the PR1 branch now, and name the branch and commit in section 6 and in the Verification bullet. No requirement changes.

## F1.2 The counterexample table claims more than its theorems prove

Section 4 says "Each hypothesis gets a named theorem". Two rows also name `E.program`, but the theorems written for them (`E.split_needs`, `few`) negate only `E.split` and `E.digits`. `hR` as a whole and `h : R …` have no row.

- **Failure:** R5 asks each theorem to contradict "its headline". A reviewer checking PR1 against section 4, which is the only check on these names, cannot tell whether `E.program` needs its own theorem.
- **Measurement:** the `E.program` case for the cut is true and short. With the always-true relation and `N = 4, D = 1, p = q = 1`, the statement without `m < b` is refuted, and Lean accepts the proof.
- **Smallest fix:** either add that theorem and a matching one for `hD`, or say that `E.program` inherits its counterexamples from `E.split` and `E.digits` and that `hR` and `h` are the definition of the setting. This changes section 4 and R5.

Smaller items:

- F1.3 The counts in Verification state no full population, and I could not reproduce them. For `N` from 1 to 59 I get 2,081 pairs with 23 in the second case, not 2,080 and 22. "40 cases" of `E.digits_zeros` matches `N` up to 80, but 34 of those have `j = 0`, where the conclusion is trivial. No case failed. The Lean proofs supersede these checks, so give the ranges or delete the bullet.
- F1.4 Three theorems in the file have names other than those in R5: `E.split_needs`, `few` and `ez` stand for `E.split_needs_cut`, `E.digits_too_few` and `E.digits_exact_zero`. Rename them when tidying, because no gate would notice.
- F1.5 R7 makes the README say that Claude wrote the proofs. R10 does not ask the same of `site.json`, although fib's `site.json` does say who wrote its proofs. Add it to R10.
- F1.6 The gate trial in Verification covers only the first draft's five theorems. It can now record that the preflight and both challenge modes accept all seven. The comparator run on the final statements remains for PR1.

There is no previous `Author response` table to answer.

Fix F1.1 before the plan, since the plan takes that file as its input. F1.2 can be settled in the same edit or in PR1. The rest is wording. I found no defect in the seven statements, the ban or the project layout, so another review round is not worth running.

Recommend: stop
