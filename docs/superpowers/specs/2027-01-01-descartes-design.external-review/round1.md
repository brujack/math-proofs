Tools: Read, Bash, SubagentHandback

The statements are right, and the plan should not change them. In the built project, all 31 statements and docstrings of `skeleton.lean.txt` occur verbatim in the draft. The six challenge entries match too, and so do the six Lean blocks in the spec, and both sha256 values. I printed the axioms of the six headlines and six of the side theorems: only `propext`, `Classical.choice` and `Quot.sound`. `check.py.txt` reproduces every figure in the Verification section (exit 0, 4 s, Python program from `math` `origin/master`). The walk in `hR`/`hT` is the Rust program's `children` and `frontier` line for line, including the first swaps being tested with `<= n` only. The Mathlib search also holds: no hit for Soddy or Apollonian in Mathlib, Archive or Counterexamples, and Descartes only as the rule of signs. I found no defect in a statement. What is left is wording and one wrong planning figure.

## F1.1 The Problem section claims more than the theorems prove

"This project proves both" refers to, among others, "that `pack`'s counts equal the true circle count".

- `pack` is program code. Section 4 and N1 say that no theorem is about the programs' code.
- Section 4 also says that the packing here is only what swaps can reach, and that filling the ring is another theorem.

Concrete failure: this sentence is the natural source for the README and for `site.json`, which the operator signs. Copied there, it contradicts R7's own list of what is not covered.

Smallest fix: "This project proves the rule, and that the walk which `pack` follows counts exactly the circles that swaps reach, each once. That the code carries out this walk stays a matter of tests." No requirement changes.

## F1.2 "The longest proof left is about 140 lines" does not match the draft

Section 7 says that with the steps of section 5 the longest proof left is about 140 lines. That figure fits `Descartes.walk` (139 lines in section 5), but not every theorem.

I measured the draft with Lean 4.36.0 on x86_64 Linux. For each theorem I walked the constants its proof uses and added up the non-blank source lines of its own block and of every helper that is not in the skeleton:

| Theorem | Draft lines with helpers | Bytes | Skeleton steps its draft proof uses |
| ------- | ------------------------ | ----- | ----------------------------------- |
| `Descartes.other_circle` | 216 | 12,818 | none |
| `Descartes.two_paths` | 204 | 11,209 | none |
| `Descartes.first_ring` | 331 | 19,362 | none |

These are upper bounds. `first_ring` could use `Descartes.other_circle`, and `two_paths` could use `Descartes.first_step`. `other_circle` has only the rule theorems and `Descartes.two_answers` above it. Nothing above it states the table of products that its draft proof rests on; `Descartes.independent` comes later in the file and states only a consequence.

Concrete failure: proofs run in file order, and step 4 of section 7 stops the work at a theorem that stays open. `other_circle` is therefore the first real risk, and the spec points the reader at `walk` instead.

It does not block the design. In `perfect-numbers` the longest proof body in the library is 327 lines (`PerfectNumbers.game`), so 216 is within what has been closed before.

Smallest fix: replace the figure. Say that `Descartes.other_circle` is about 216 lines in the draft with no step above it, and that it is where helpers are most likely. Optionally, name the product table now as the first helper to add. No requirement changes.

## Smaller items

- **F1.3** `Descartes.every_ring` asks that the three other bends are greater than 0, but the programs only test that exactly one is negative, so a 0 is not excluded by that test. The docstring and section 5 say "four whole numbers that pass their test". The claim is true, because Descartes' rule with one negative bend excludes a 0 (I checked this in Lean: `nlinarith` closes it), but no theorem says so. Add one sentence to section 5, or weaken `hn` to `0 ≤ k j`. Weakening changes the statement, the draft and the sha256 values; the sentence is enough.
- **F1.4** The same number has two names. Section 5 calls it "the third number of section 6"; section 6 calls it "this fourth number", because it counts a place as two numbers. The docstring of `Descartes.carry` says "third". In section 5, write "the extra number of section 6".
- **F1.5** The Python program skips the swap that would undo the last one (`if i == j: continue` in `_children`). The statement and the Rust program try it and let the test `old < k` refuse it. The result is the same, since that swap never raises a bend. Section 4 lists how the programs differ from `T`, so one clause belongs there under "The order".
- **F1.6** The spec does not say which commit of the `math` repo the quotes, the program reading and `check.py.txt` used. The last commit on `origin/master` that touches `descartes/` is `dcd8fbcb`. Name the commit in the Verification section, so that the check can be repeated.
- **F1.7** "One reviewer proved `Descartes.walk` from these steps alone, in 139 lines. So they are enough" has no file behind it. The draft's own proof does not go that way: apart from `Descartes.neg_one` it uses no skeleton step. Keep the reviewer's proof beside the draft, or say that it was not kept.

There is no previous round, so there are no responses to accept.

F1.1 and F1.2 should be corrected before the plan; both are edits of one or two sentences. F1.3 to F1.7 can go in the same edit. None touches a headline statement, a requirement or the sha256 values. Another round is not worth running: nothing was found against the design, and the first prove runs, `Descartes.other_circle` above all, will show more than another reading.

Recommend: stop
