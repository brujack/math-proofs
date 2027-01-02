Tools: Read, Bash, SubagentHandback

The mathematics and the match with the Python program are right; do not touch the four statements. I compared `Primepi.lmo` line by line with `_leaves_of`, `_special_leaves_of`, `_special_leaves`, `_two_large_primes` and `lmo` in `primepi.py`. These all agree: both loops and their order, `seen` and `start` (0 and 1 at first, then `u + 1`), the sign, the sheet rule below `p * p`, the clipping of the count at `x / y`, `crossed_out`, `ones`, and the P2 range. `legendre`, `meissel` and `table` agree too, including the early stop, the two passes, and the large pass reading the old small list. The steps to the running count (`running_split` to `large_run`) say what their docstrings say, and `running_falls` is a fair counterexample.

What I ran (Linux x86-64, Mathlib `fc4f59e5`):

| Check | Result |
| ----- | ------ |
| `lake env lean` on the skeleton | 49 `sorry` warnings, no other message |
| `lake env lean` on the draft, with `#print axioms` for all 49 | exit 0, no error or warning; only `propext`, `Classical.choice`, `Quot.sound` |
| Draft statements against the skeleton, and the spec's section 3 against the skeleton | the same |
| R5 and R6 names | 9 and 36, all in the skeleton |
| `check.py.txt` against the `math` repo | `failures: 0` in 16 s, with the expected case numbers; 30, 38 and 31 at x = 125 |
| Both sha256 values, commits `3f301890` and `e51070c3`, the Mathlib premise | as the spec says |

## F1.1 The signed-off docstrings say "the program", but the order and the running count are only the Python program's

**Defect.** The headline docstrings of `Primepi.lmo` and `Primepi.table` describe "the program" without saying which. The skeleton's header speaks of "the four methods of two programs". For the Rust program, the new part of `Primepi.lmo` is not just organised differently, it is a different algorithm. Section 4 lists only strips, odd-number bits and threads, so it does not say this.

**What the Rust source does** (`primepi-rs/src/lmo.rs` at `origin/master`; read, not run):

- **Order.** `each_leaf` runs `for m in below + 1..=most`, so `m` goes up and the quotients fall within a segment. That is the order that section 6 says "would be wrong". I worked out the order for x = 1000, cut 20, prime 3, taking all the leaves as one stretch:

  ```
  Rust order (m up): [47, 30, 25, 19, 17]
  theorem/Python order (m down): [17, 19, 25, 30, 47]
  ```

- **Count.** There is no `seen` and no `start`. Each leaf is answered by `before + segment.up_to(u)`, a fresh lookup in block counts. That is why the falling order does no harm there.
- **Sheet.** `Leaves.pi` goes up to `y`, not to `x / y`. For `u` above `y`, `look_up` takes the prime count from the sieved segment itself.

**Concrete failure.** The challenge docstring is the text that the operator signs off, and the audit page will draw on the same wording. It says "`A b L` is the loop of the program over the leaves `L` ... in the program's order". That is false for the Rust `lmo`, which the `math` README says is the only one that counts above 10^16. A reader who compares theorem and Rust code finds the opposite order, and section 6 tells them that this order gives 38 in place of 30. `Primepi.table` has a smaller version of the same problem: section 4 covers the order in Rust, but its docstring does not.

**Smallest fix.** Text only, no statement or proof changes:

1. In the docstrings of `Primepi.lmo` and `Primepi.table`, write "the Python program" where the order, the in-place change or the running count is meant. Do the same in the docstrings of `Primepi.small_rise`, `Primepi.large_rise`, `Primepi.small_run` and `Primepi.large_run`. `perfect-numbers` already names its program this way ("The whole Rust program lists ...").
2. In the Rust `lmo` item of section 4, add that it takes the leaves of a strip in the other order, answers each from block counts without `seen` and `start`, and keeps the sheet only up to `y`. So the running count in `Primepi.lmo` is the Python program's.
3. In section 6, say "the Python program would be wrong".
4. Add the same point to R7's "not covered" list and to N1.

This changes the skeleton's sha256 in section 7. It also affects R2, whose docstrings come from the skeleton, and the draft's docstrings if the two are to stay equal.

## Smaller items

- F1.2 The `Primepi.lmo` docstring says plainly what is assumed about `T`, but not about `C`. It says `C b s u` "is how many numbers from `s` to `u` still stand", which reads as a result. Section 4 says that the crossing out on the second list is not proved. Add one sentence to the docstring: the second list ends at `x / y`, only primes up to the fourth root of `x` cross out on it, and that the program's crossing out leaves just these is assumed. Do it in the same edit as F1.1.

I left these alone on purpose: the size of `Primepi.leaves_step` (helper statements are already planned), the absence of a counterexample for side conditions such as `1 ≤ z`, and the check's reuse of the statement author's model (the Lean draft is the stronger evidence). I did not re-run `make fidelity` or `make check-proofs`, and I did not re-measure the line counts in the table of longest proofs.

Fix F1.1, with F1.2, before PR1, because the challenge docstrings are fixed there and signed off; the plan can be written now. No finding touches a statement, a proof or the design, so another review round is not worth running. A check that the skeleton still compiles and that only docstrings changed is enough.

Recommend: stop
