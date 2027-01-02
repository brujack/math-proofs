Tools: Read, Bash, SubagentHandback

The six headline statements are right, and I would not change any of them. I read each one against `triangle.py` at `3f301890`. The bracketing, the tests, the order of the list, the `atan2` argument order and the included-angle sine in the area all match the code. Using `Set.encard` in `Triangle.how_many` is the right repair: 0 now means empty, and the table agrees with the README's Theorem 8 row by row. Stating the results as "exactly when", over Mathlib's own distance, angle and area, means a wrong or missing answer would make the theorem false.

Measured on linux, Lean v4.36.0, Python 3.14.8:

| Check | Result |
| --- | --- |
| `lake env lean` on the draft | exit 0, no output |
| `#print axioms` on the six headlines and `Triangle.ambiguous_needed` | only `propext`, `Classical.choice`, `Quot.sound` |
| `lake env lean` on the skeleton | exit 0, 38 `sorry` warnings |
| The six headlines alone, with only the four `public import` modules | exit 0, 6 `sorry` warnings |
| Skeleton against draft | the same 38 names in the same order, with identical statements and docstrings |
| Spec section 3 against skeleton | six identical statements |
| R4, R5 and R6 | name all 38 theorems once (6 + 3 + 29) |
| sha256 of skeleton and draft | as the spec gives them |
| `check.py.txt` | exit 0, output identical to `check-output.txt` |
| Heron in the pinned Mathlib | exactly the three banned forms, all in the named file; none in Archive |

I did not re-run `make fidelity`, `make check-proofs`, lean4lean, nanoda or con-ron.

## F1.1 The docstring of `Triangle.three_sides` still makes the claim that the last round called false

**Defect.** The docstring ends: "So, when nothing is rounded, the program finds a triangle whenever there is one, and the right one." Goal-Fit (2) found the same claim false in section 3, and it was corrected there to speak of "the formulas and their tests". The docstring was not corrected. R2 copies it into the challenge, which the operator signs.

**Concrete failure.** The program refuses some triangles that exist, by explicit range checks and not by rounding. For three sides of 1e-200, `_unscale` compares the area with `sys.float_info.min`, and exact arithmetic would give the same refusal. So the signed text contradicts section 4, "The range of the numbers", and N1 ("No theorem claims ... that the program accepts every triangle whatever the size of its numbers").

**Measurement.** `P.solve` on the program at `origin/master` (`e51070c3`):

```
a=b=c=1e-200       TriangleInputError values out of floating-point range: a side, the area or the perimeter is too small for a double
a=b=c=1e200        TriangleInputError values out of floating-point range: a side, the area or the perimeter exceeds the largest double
a=b=1e300, c=1e-20 TriangleInputError the sides differ by more than a double can carry in one triangle
```

**Smallest fix.** Replace the sentence with, for example: "So the test and the formulas give a triangle whenever there is one, and the right one. (The program also refuses sides that are too large, too small or too far apart for its numbers.)" Change it in `skeleton.lean.txt` and `draft.lean.txt`, then update both sha256 values in section 7. No statement, proof, requirement or non-goal changes. Do it before the first prove run, because R2 and R10 tie the library and the challenge to the skeleton.

## Smaller items

- F1.2 The Problem section says that the edge routine "ends and stays on the line". `Triangle.line` proves that each dot is at most half a dot from the line, in the shorter direction. Say "stays within half a dot of the line".
- F1.3 Section 1 says "none has a headline" without naming the search. Step 1, item 4 of the roadmap asks that every "Mathlib does not have it" names the search. One sentence with the searched terms is enough. My own search for "heron" agrees with the ban.
- F1.4 Verification gives 8,889 cases with the angle not between the sides. It does not say that the check skips cases within 1e-3 of a right angle, of `x = h` or of `x = y`; that is why the count is 8,889 and not 9,000. Say so. The separate runs on the table and on the height cover most of what is skipped.

There is no earlier `Author response` table, so there are no `accepted` lines.

Fix F1.1 before the plan's first prove run. F1.2 to F1.4 are wording and can go in the same edit. I found nothing against the design, the six statements, the ban or the conditions. Another round is not worth running: check the edited docstring and the two new hashes by reading the diff.

Recommend: stop
