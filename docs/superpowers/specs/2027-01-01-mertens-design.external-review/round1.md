Tools: Read, Bash, SubagentHandback

The spec is sound, and I found no defect in the design. The seven headlines state what the programs do. I read each one against the sources at `3f301890`, including the parts that are easy to get wrong:
- **Weights:** the cut-off subtraction in the weight count of `inside_part`.
- **Loop split:** the split of the two loops in `by_pairs`.
- **Batch record:** the record from before the batch, and the request of the other end, in `walk_pieces`.
- **Sieve:** the sieve's marks from the square on.

Keep the decision to drop `hu` from `Mertens.pieces` and to ask for the scores up to `max u (x / (u + 1))`. It is right, and it is the true difference between the two programs. Section 4, on what the theorems do not say, is also accurate.

Measured on Linux x86-64:

| Check | Result |
| ----- | ------ |
| `lake env lean` on `draft.lean.txt`, in `/var/tmp/mp-drafts/repo` | Exit 0 in 6 s, no warning and no `sorry`. With `#print axioms`, nothing beyond `propext`, `Classical.choice` and `Quot.sound` |
| Skeleton against draft | 67 statements and 67 docstrings, all equal |
| The `lean` block in section 3 against the skeleton | All seven headlines equal |
| Names in R4 to R8 against the skeleton | 7 + 18 + 7 + 33 + 2 = 67, none missing and none extra |
| Both sha256 values in section 7 | Match |
| `check.py.txt` on a clone of `math` | 1,103,097 checks passed, and the counts are those in Verification (924, 1,476, 526, 163, 17,918, 15,096) |
| My own Python copy of the formulas of `Mertens.pieces`: every x below 45, every u below x, w in 1, 2, 5, 50, three splits | Always M(x) |
| Names and premise | No file under Mathlib, Archive or Counterexamples uses `namespace Mertens`. `sum_Ioc_mul_eq_sum_sum` is there, as the spec says |

I did not repeat the run of the real Rust files, or `make fidelity`, `make build` and `make check-proofs` in a clone. I take those from the spec.

## F1.1 No requirement brings the check script, or the Rust run, into the repo

**Defect.** Verification rests on two pieces of evidence that are not in the clone: `check.py.txt`, and the changed build of `fast.rs`, `sieve.rs` and `walk.rs`. The spec says in prose that the script "comes into the directory of this spec with the pull request of the proofs". R12 lists what that directory holds and does not name the script. Nothing says where the Rust changes are kept.

**Failure.** PR1 can meet every requirement without the script. The counts in Verification then point to a file that nobody has. The claims of 87,724 pieces and 10,500 walks on the real Rust code cannot be repeated at all. They are the strongest evidence that `Mertens.pieces` and `Mertens.walk_pieces` describe the Rust program.

**Smallest fix.** Add to R12 that the directory also holds `check.py.txt` with its output. Add the Rust patch and its driver as `.txt` files with their output, or say in Verification that this run is not kept. This changes R12 only, and no statement.

## Smaller items

- F1.2 Section 5 gives no theorem for `hux`, `hw` and `hr` in `Mertens.pieces`, and says so openly. All three are needed. My copy of the formulas gives a wrong sum without each one:

  | Condition dropped | x | u | w | Sum | M(x) |
  | ----------------- | - | - | - | --- | ---- |
  | `hr`, with `r` one above the largest `i` | 6 | 3 | 1 | -2 | -1 |
  | `hw` | 2 | 1 | 0 | 1 | 0 |
  | `hux` | 1 | 1 | 1 | 0 | 1 |

  One sentence with these numbers in section 5, and in the README text that R9 asks for, would be stronger than pointing to side theorems. It is optional, and no new theorem is needed.

F1.1 should be fixed before PR1. It is a one-line change to R12 and need not hold up the plan. F1.2 is optional. Another round is not worth running: the statements are proved, match the programs and agree across all the files, and what is left concerns evidence and wording.

Recommend: stop
