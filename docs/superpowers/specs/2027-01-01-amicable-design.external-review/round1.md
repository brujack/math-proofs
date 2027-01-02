Tools: Read, Bash, SubagentHandback

The restated headlines `Amicable.table`, `Amicable.python` and `Amicable.rust` match the two programs at `origin/master`, whose last change to `amicable/` is `3f301890`, as the spec says. I read them against the source line by line:

| Program line | Statement | Result |
| --- | --- | --- |
| Python `[0] * (limit + 1)`, Rust `vec![0u32; limit + 1]` | `Fin (L + 1) → ℕ`, `S 1 = fun _ => 0` | same places, same start |
| Python `enumerate(range(2, len(s), 2), start=1)`, Rust `1..=(limit / 2)` | table read at `S (L / 2 + 1)`, walk from `2 * d` | same `d` and same start, also at `L` = 0 and 1 |
| Python `range(double, len(s), d)`, Rust `while m <= limit` | `if h : m < L + 1`, then `m + d` | same |
| Rust `s[m] += d as u32` | `(t ⟨m, h⟩ + d) % 2 ^ 32` | same for `L ≤ 10 ^ 8` |
| Python `enumerate(s)`, Rust `2..=limit` | `List.finRange (L + 1)`, and the same with `.drop 2` | same. By `#eval`, `drop 2` gives `[]` at `L` = 0 and 1, and `[2, 3, 4, 5]` at `L` = 5 |
| `a < b`, then `b <= limit`, then `s[b] == a` | `x.1 < x.2 ∧ ∃ h : x.2 < L + 1, …` | same test. The bound supplies the proof that the lookup needs |

Do not change these statements. The `Fin` table closes the hole that Goal-Fit found, and section 4 and N1 state honestly what is left out.

No findings.

What I measured (Linux x86-64, Lean v4.36.0, Mathlib `fc4f59e5`):

- **Statements:** the five in the spec equal those in `skeleton.lean.txt`, and all 45 in the skeleton equal those in `draft.lean.txt`. I compared by script with whitespace normalised. The one mismatch the script gave, `Amicable.rust_open`, came from my script; I read both and they are the same. The two sha256 values in section 7 are right.
- **Proofs:** `draft.lean.txt` compiles without error in 42 s. `#print axioms` for the five headlines and `Amicable.rust_limit` gives only `propext`, `Classical.choice` and `Quot.sound`.
- **Script:** `check.py.txt`, run again against the `math` repo, gives exactly the kept `check-output.txt` (197,857 checks).
- **Counterexamples, recomputed with separate code:**
  - (m, n) = (4, 7), (1, 4) and (2, 3) fail only at `p`, only at `q` and only at `r`, and none gives an amicable pair.
  - (0, 1) gives 2, 5 and 17, and no pair.
  - 4,312,833,832 and 4,346,519,768 are amicable, and both sums are above 2^32.
  - Up to 10^6 there are 42 pairs by the smaller number and 40 with both numbers.
- **Premise:** no `.lean` file in `Mathlib`, `Archive` or `Counterexamples` contains "amicable", "Thabit" or "aliquot". `docs/1000.yaml` has only the title of Thabit's theorem.

I did not rebuild the Rust driver, and I did not run `make fidelity`, `make check-proofs` or the worker. Those results are the spec's own.

Smaller items:

- F1.1 The `decide +kernel` work of the four parts is timed only with Lean's own kernel. V2 also needs audit check C10, which replays each module with lean4lean, and the spec gives no time for it. I could not measure it, because the audit tools are outside what I may read.
  - The risk is small. The default limit is 3,600 s per module, and `time_limits` in `audit.json` can raise it. The last audited family, `perfect-numbers`, took 8 s and 13 s in C10.
  - If lean4lean turned out far slower, the form of `Amicable.by_list` and the four parts would have to change after PR1 is merged. One lean4lean run on the compiled draft before the first prove run settles it. That adds one line to Verification and changes no requirement.
- F1.2 The three `Disposition:` lines in `## Multi-Lens Review` are empty. Fill them when the spec is approved.

There is no previous external round, so there are no author responses to accept or refuse.

Nothing must be fixed before the plan. F1.1 is worth one command before the first prove run. Another review round is not worth running: the design has stopped moving, and the restated headlines hold.

Recommend: stop
