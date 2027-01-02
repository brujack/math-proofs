Tools: Read, Bash, SubagentHandback

The design holds, and the revised loops should not change. I compared `hM`, `hE`, `hW`, `hQ`, `hI` and `hO` line by line with `build_sieve`, `is_prime` and `goldbach_pairs` in `goldbach-rs/src/lib.rs` (`cdca9c34`, identical to the `math` repo's `origin/master`). Start, step, test, order, the short-circuit `&&` and the word/bit index all agree. Every read the Rust would panic on gives `none`, and every write follows a read of the same word. No theorem is empty: `sieve_run_exists` and `pairs_run_exists` give the loops for every limit. `conditions.lean.txt` does show what the spec says of it, because Lean itself compares each `met_<name>` with its theorem. One sentence in a headline docstring claims more than its theorem proves.

Re-measured on `claude` (Linux, Lean 4.36.0):

| Check | Result |
| ----- | ------ |
| `conditions.lean.txt` against the built draft | `31 theorems with conditions, each matched; 12 without` |
| sha256 of skeleton and draft | as the spec gives them; the built library is the draft byte for byte |
| 43 statements and docstrings, skeleton against draft | equal, same order |
| The 5 challenge entries against the skeleton | equal |
| The 5 statements in the spec against the skeleton | equal |
| R4, R5 and R6 together | name exactly the 43 theorems |
| `check.py.txt` | output identical to `check-output.txt`, `failures: 0`, 4.5 s |

I did not re-run `make fidelity`, `make build`, `make check-proofs`, the worker timings or the lean4lean, nanoda and con-ron runs. I did not open the historical letters or Hodges' article.

## F1.1 The docstring of `Goldbach.whole_run` claims "never reads or writes outside the list" for every limit; at limits 4 and 5 the theorem does not show it

**Defect.** The docstring says: "For every limit the run has a result `F`, so it never reads or writes outside the list." Section 2 generalises this: "So a theorem that gives a result also says that no loop read or wrote outside the list." The Rust program builds the list first. In the model, `W` is an `Option` that is looked at only when `Q` is asked about an odd number. At limits 4 and 5 the search asks only for `Q 2`, and at limit 3 it asks nothing. So the run has a result there even when the sieve failed.

**Concrete failure.** This is Goal-Fit finding (1) in a smaller form: a result that cannot see a bad read. I compiled this against the built library, with `W` replaced by `none` in `hQ` and with `hI` and `hO` unchanged:

```
theorem lazy (limit : ℕ) (hl : limit = 4 ∨ limit = 5) ... :
    O 4 ([], 0) = some ([(4, 2, 2)], 1) ∧ Q 3 = none
'lazy' depends on axioms: [propext, Quot.sound]
```

That is the complete, correct result of `whole_run` on a sieve that stopped with an error. From limit 6 on the inference is sound, because `n = 6` asks `Q 3`, which needs `W`. The fact itself is true for every limit, because `Goldbach.sieve` proves it: from limit 3 on, `Q 3` is among its answers. The program's own limits start at 10. So no statement is false and the program is not affected. Only the "so" in a text that the operator signs is wrong.

**Smallest fix.** Words only, no new proof.
- In the docstring of `Goldbach.whole_run`, replace "so it never reads or writes outside the list" with, for example, "That no loop reads or writes outside the list is a part of `Goldbach.sieve`."
- In section 2, limit the general sentence to the loops whose result is used.
- This changes the skeleton, the draft, the challenge (R2) and the skeleton and draft sha256 values in section 7.

The alternative is to add `(∃ L, W = some L) ∧` to the conclusion. It is stronger and follows the program's order, but it changes a headline and its proof. I would take the words.

## Smaller items

- F1.2 The index row in `docs/superpowers/README.md` (line 50) describes this spec as "the search for two primes, its shortcut and its checkpoint, and the two stubborn numbers". The spec proves nothing about a shortcut or a checkpoint. Correct the row when the spec is next committed.

There is no earlier external round, so there are no author responses to accept.

Fix F1.1 before PR1, because the sentence goes into the challenge that the operator signs. F1.2 can go in the same commit. Neither changes a statement, a proof or the plan. Another round is not worth running: what is left is wording, and comparing the skeleton, draft and challenge again after the edit is enough.

Recommend: stop
