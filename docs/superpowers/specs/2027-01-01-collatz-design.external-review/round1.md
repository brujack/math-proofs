Tools: Read, Bash, SubagentHandback

The statements match the two programs. I compared `T`, `B`, `S`, `W`, `A`, the record loops and the returned length with `collatz.py` and `lib.rs` at `3f301890`, line by line, and found no difference within the limits that section 4 discloses. These points are right and should not change:

- The first wide value `3 * x + 1` is taken without a remainder.
- `A x` is at least 1, and counts as many numbers as the Rust `above` does.
- The first number of the path is pushed before the placeholders.
- The stop entry is read before the writing loop.
- The record test is strict, and the two programs take their length from different places, as the statements say.
- If the wide walk never falls below `U`, `A x = 0` does not create a false finished run while `hV` holds: every later number stays at or above `U`, so it never meets the list.

What I ran (Linux, Lean v4.36.0 in `/var/tmp/mp-drafts/repo`, rustc stable):

| Check | Result |
| ----- | ------ |
| `draft.lean.txt` compiled | no error, 16 s; the five headlines use only `propext`, `Classical.choice`, `Quot.sound` |
| `skeleton.lean.txt` against the draft | the same 44 theorems, in the same order, with the same statements and docstrings |
| The five statements in section 3 against the skeleton | equal apart from white space |
| R2, R5 and R6 | together they name all 44 theorems |
| sha256 of both files, and the proof lengths in section 7 | as stated |
| `check.py.txt` with the `math` checkout and rustc | output identical to `check-output.txt`, `failures: 0`, 3.3 s |

On the new parts:

- **`Collatz.table` with `M`**: says what its sentence says.
- **The list clauses of `Collatz.rust_records`**: the same.
- **The `loop_to_...` blocks**: they join without a gap. Each starts with the pair that the last one ended with, over 1 to 250, 251 to 500, 501 to 750 and 751 to 1000.
- **`Collatz.counts_end`**: a patience of 179 is enough for the longest length, 178.
- **`Collatz.turn_without_one`**: right as described.

### F1.1 The new condition `hM` of `Collatz.table` is needed, and has no counterexample

**Defect.** This revision added `hM : M ≤ N` to a signed-off headline. `CLAUDE.md` line 107 asks for "a counterexample for each hypothesis it needs", and its Definition of Done repeats it. Section 5 lists `hM` under "These have no counterexample of their own". The reason it gives is only what the condition means, not that it can be dropped.

**Concrete failure.** With `N = 1` and `M = 2`, `h₀`, `hp`, `hC` and `hB` all hold for the Collatz step. But the number 2 has had its turn and `C 2 2 = 0`, because the list has no place for 2. So the second and third parts of `Collatz.table` are false. No headline is wrong. The gap is against the repo's own rule, and it would come up at PR1 or at the sign-off.

**Measurement.** I proved this statement. `#print axioms` gives `[propext]`:

```lean
theorem Collatz.table_too_short : ∃ (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ), (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) ∧
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 1 then Function.update c x.1 (b + x.2 + 1) else c) c) ∧
      (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < 2, IsLeast {k | T^[k] (n + 1) ≤ 1 ∧ C n (T^[k] (n + 1)) ≠ 0} (p n)) ∧
      (∀ n < 2, C (n + 1) =
        B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) ∧
      C 2 2 = 0
```

The proof body has about 15 lines: `/tmp/claude-1000/s/016323131859/scratchpad/external-review/collatz/round1/scratch/HM.lean`.

**Smallest fix.** Add this theorem after `Collatz.table_broken_off`, and a row for `hM` in the table of section 5. Move the `hM` bullet there, and say that `Collatz.rust_run` has the same condition. This changes R5 (eight counterexamples), the count of 44 in section 7, the draft, and both sha256 values.

### Smaller items

- F1.2 Section 2 says that subtraction "is used only where nothing is cut off: an entry that is not 0 less 1". That is not so in `Collatz.table_broken_off`. There `C 2 2 = 0`, and its record loop works out `C 2 2 - 1`, which Lean cuts off to 0 (`#eval` gives 0). The result is the same as with -1, because neither is larger than 0. Add "except in `Collatz.table_broken_off`, where it changes nothing", or limit the sentence to the headlines.
- F1.3 Section 4 says that the project README tells, with the five headlines, which of them is about a finished run, and that the one for 1,000 is about Python. R7 asks for neither, so a README without them would meet every requirement. An earlier review raised the same kind of gap for "any step rule". Add one clause to R7.
- F1.4 Section 4 ("The project README says all of this") and the Verification section ("the README checker passes with the project README") rest on a README draft that is not in the repo at this commit. I could not check either claim. Either put the draft beside the skeleton, or write "will say" in section 4 and leave the result to PR1.

I did not rerun the scan of 10^12 starts. I read `peak.rs.txt`: its sieve and its stop below the start are sound for the highest point. I also did not rerun the `make fidelity` and `make check-proofs` results from the scratch clone, or the three-stage timing of the worker.

There is no earlier `Author response` table to answer.

Fix F1.1 before the plan, because it changes the skeleton, its hash and R5. F1.2 to F1.4 are one-sentence edits for the same commit. No finding is against a headline or the method, and the added theorem is already proved, so another review round is not worth running.

Recommend: stop
