Tools: Read, Bash, SubagentHandback

The design is sound, and I found no empty or false headline. `TwinPrimes.program` follows `lib.rs` at `e51070c3` line by line: the small sieve, the first odd multiple, the bit marks, the carried prime, the missing limit test in the first pass, and the order of the comparisons. `TwinPrimes.division` follows `every_odd` and `six_k`, and the `range` lengths are right for small limits too. The existence theorems do their job. Keep their form, with every rule of the program as a condition and a theorem beside it that the rules can hold together.

What I measured (platform: `claude`, Linux x86_64; Lean with the toolchain of `/var/tmp/mp-twin-primes/repo`, whose `Basic.lean` has the sha256 of `draft.lean.txt`):

| Check | Result |
| ----- | ------ |
| Each headline applied, in Lean, to the witnesses of its `_met` theorem: `program`, `page`, `small_sieve`, `division`; also `sieve_and_scan` with `small_sieve_met (L-1)`, and `join` with `join_met` (its `hP` assumed, its `hA` by `rfl`) | compiles, no errors; `#print axioms` on the `program` one gives `propext, Classical.choice, Quot.sound` |
| `conditions.lean.txt` | compiles with no output; 37 `met_` theorems, and I count 37 theorems with conditions in the skeleton |
| `program.lean.txt` | output identical to `program-output.txt` |
| `check.py.txt` with the stable `rustc` | exit 0, output identical to `check-output.txt`, 14.6 s |
| The five statements in section 3 against the skeleton | equal after whitespace is normalised |
| Skeleton statements against the draft | 58 names in each. 55 are equal by script. The other three (`places`, `page_met`, `division_met`) have term proofs, which my script could not cut. I read `places` and `division_met` in full and `page_met` in part, and saw no difference |

The first row is the strongest evidence on the point you asked about. Lean itself accepts that the `_met` theorems supply every hypothesis of the headlines, so none of those headlines is vacuous.

### F1.1 The `0 < seg` half of `hseg` is not needed, and `zero_page` is not a counterexample

**Defect.** Section 5 is called "Conditions and their counterexamples", and the skeleton's header says that the other theorems include "checks that the conditions are needed". For `0 < seg` that is not so. `TwinPrimes.program` is true without it. With `seg = 0`, `hk` usually cannot hold, so the theorem says nothing there, but it is not false.

**Measurement.** I copied the draft's proof of `TwinPrimes.program`, changed `hseg` to `seg % 2 = 0`, and replaced its only use, `hseg.2`, by `hseg`. It compiles, with the same three axioms. The draft's proof never uses `hseg.1`.

**Concrete failure.** The operator signs a headline with a condition that the spec presents as necessary, and the README and audit page would repeat that. Lean gives no warning, because the other half of `hseg` is used. Nothing false is proved.

**Smallest fix.** Choose one before the challenge is written:

- **(a) Keep `hseg`, which I prefer.** It limits the theorem to page lengths for which the loop ends. Say so in section 5, in the docstring of `zero_page` and in the skeleton's header: "the theorem is also true without `0 < seg`, but for the length 0 it would as a rule say nothing, since the loop does not end". No statement changes. The docstring edit changes the skeleton's sha256 in section 7.
- **(b) Ask only for `seg % 2 = 0`.** This is slightly stronger, and `TwinPrimes.runs` then carries the fact that the pages end. It changes R2, `program_met`, `conditions.lean.txt` and section 2.

Smaller items:

- F1.2 Section 5 rests "the same conditions as the headline" on "a script compared … word for word", and the header of `conditions.lean.txt` says "made from the skeleton by a script". Neither script is among the spec's files, and no requirement names them. Lean can carry this instead. In `conditions.lean.txt`, add for each of the four headlines a theorem that takes the witnesses from `_met` and applies the headline to them. All four took me about 20 lines and compile in under 3 seconds together with the proof for F1.1. For `program` the last line is `TwinPrimes.program (10^15) 31622777 (2^19) h1 h2 h3 c h4 h5 K h6 P h7 a hi n h8 h9 h10 f g B h11 h12 h13 G h14 E h15 h16 W h17 h18 k h19`. Add half a sentence to R12. This is not a present defect, since the match holds.
- F1.3 `TwinPrimes.short_root` concludes only about `(W 1).1`, while its siblings `short_sieve` and `odd_page` also state that `hk` holds (`10 < a 1`, `8 < a 4`). Here it is true by plain arithmetic (`a 1 = 3 + 2^19`). Adding `10 < a 1 ∧` would show inside the theorem that only `hL` fails. Optional.

Checked and not raised: the bounds of `words` against the code; `s = 0` and the smallest limits; `long_root` and `unfinished`, which cover only the first pass, as the spec says; and the assumption on the floating-point root, which is disclosed and tested at all 15 limits. I did not rerun `make fidelity`, `make check-proofs`, the other kernels or the worker.

There is no earlier `Author response` table to answer.

Settle the wording of F1.1 before the challenge is written in PR1, because the operator signs that text. F1.2 is cheap and worth doing in the same edit. Neither touches the design, and nothing else must be fixed before the plan. Another review round is not worth running.

Recommend: stop
