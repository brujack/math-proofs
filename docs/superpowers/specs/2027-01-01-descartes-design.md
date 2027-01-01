# descartes: circles that touch, and a walk that meets each one once

- **Date:** 2027-01-01
- **Status:** Approved
- **Approved:** 2027-01-01, operator: "Yes", to the question "Do you approve the descartes spec, so that I can start the proofs with Opus 5.6 on the worker?"
- **Requested by:** the operator, 2027-01-01: "Yes", to the design with Descartes' rule, the other circle, whole numbers and the theorem that the walk meets each circle once.

## Problem

The `math` repo's `descartes` project counts the circles of a packing: a ring with circles in it, every gap filled with one more circle, without end. It counts eleven thousand million of them and remembers none, because it goes only from larger circles to smaller ones and, as the README says, meets each one once.

Its reference page is exact about what is not proved there. Of Descartes' rule: "Proof not reproduced here." Of the walk: "Checked by test, not proven: that `pack`'s counts equal the true circle count." This project proves the rule, and that the walk which `pack` follows takes exactly the circles that swaps reach, each once. That the code carries out this walk stays a matter of tests.

It follows `perfect-numbers` in the [roadmap](../plans/2026-12-31-better-proofs-roadmap.md).

Checked against the pinned Mathlib (`fc4f59e5`), its Archive and its Counterexamples: no hit for Descartes' circle theorem, Soddy or Apollonian. The one "Descartes" there is his rule of signs, another theorem. So nothing is banned, and the challenge has no converse.

## Design

### 1. The project

A project `descartes`, library `Descartes`, laid out like `perfect-numbers`. All imports are named modules, settled before the first prove run. `descartes/forbidden.json` is `{"forbidden": {}}`.

### 2. How a circle is written

A circle has a bend `k`, which is 1 over its radius, and a place `z`, its centre as a complex number. A ring around the others has a negative bend. Two circles touch when the distance of their places is |1/k + 1/l|: the sum of the radii for two circles side by side, and the difference when one is a ring around the other. This is the definition of the reference page.

In the walk a circle is the pair of its bend, a whole number, and its bend times its place. Where the bend is not 0, the pair fixes the circle. The swap of circle `i` in four circles `q` is then one rule for both: twice the sum of the three others minus the old one, written as `2 * (sum of all four) - 3 * q i`.

### 3. The headline theorems

```lean
theorem Descartes.rule (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) :
    (∑ i, k i) ^ 2 = 2 * ∑ i, k i ^ 2

theorem Descartes.rule_places (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) :
    (∑ i, k i * z i) ^ 2 = 2 * ∑ i, (k i * z i) ^ 2

theorem Descartes.other_circle (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|)
    (i : Fin 4) (l : ℝ) (w : ℂ) :
    (∀ j, j ≠ i → ‖w - z j‖ = |1 / l + 1 / k j|) ↔
      (l = k i ∧ w = z i) ∨
        (l = 2 * ∑ j, k j - 3 * k i ∧ l * w = 2 * ∑ j, k j * z j - 3 * (k i * z i))

theorem Descartes.walk (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
    (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (hk : ∀ i, k i ≠ 0) (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|)
    (hred : ∀ m, (∀ j, k j ≤ k m) → k m ≤ 2 * ∑ j, k j - 3 * k m)
    (hc : ∀ j, c j = (k j, (k j : ℂ) * z j))
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (n : ℤ) (R : (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ)) (T : List (ℤ × ℂ))
    (hR : ∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
      if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then R (σ q i) i else [])
    (hT : T = ((List.finRange 4).filter fun j => 0 < k j ∧ k j ≤ n).map c ++
      (List.finRange 4).flatMap fun i => if (σ c i i).1 ≤ n then R (σ c i) i else []) :
    T.Nodup ∧
      ∀ C, C ∈ T ↔ (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ n

theorem Descartes.whole (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
    (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (hn : ∃ m, k m < 0 ∧ ∀ j, j ≠ m → 0 < k j) (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|)
    (hc : ∀ j, c j = (k j, (k j : ℂ) * z j))
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (w : List (Fin 4)) :
    ∃ z' : Fin 4 → ℂ, (∀ i, (w.foldl σ c i).1 ≠ 0) ∧
      (∀ i, (w.foldl σ c i).2 = ((w.foldl σ c i).1 : ℂ) * z' i) ∧
      ∀ i j, i ≠ j → ‖z' i - z' j‖ = |1 / ((w.foldl σ c i).1 : ℝ) + 1 / ((w.foldl σ c j).1 : ℝ)|

theorem Descartes.counts (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
    (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (ht : ∀ i j, i ≠ j →
      ‖z i - z j‖ = |1 / ((![-1, 2, 2, 3] i : ℤ) : ℝ) + 1 / ((![-1, 2, 2, 3] j : ℤ) : ℝ)|)
    (hc : ∀ j, c j = (![-1, 2, 2, 3] j, ((![-1, 2, 2, 3] j : ℤ) : ℂ) * z j))
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) :
    ∀ p ∈ ([(10, 8), (100, 168), (1000, 3328)] : List (ℤ × ℕ)),
      Set.ncard {C : ℤ × ℂ |
        (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ p.1} = p.2
```

In words:

- **`Descartes.rule`**: when each of four circles touches each other one, (a + b + c + k)² = 2 · (a² + b² + c² + k²) for the bends.
- **`Descartes.rule_places`**: the same rule for each bend times its place. The program uses it to place the circles.
- **`Descartes.other_circle`**: a circle touches three of them exactly when it is the fourth, or the one other circle that the swap gives, with its bend and its place. When the swap gives bend 0, the other one is a straight line and no circle, and then only the fourth is left (`Descartes.other_line`).
- **`Descartes.walk`**: the walk of the programs takes no circle twice, and takes exactly the circles with a positive bend up to `n` that swaps can reach. So its count is the number of these circles. `hred` says that no swap lowers the largest bend of the first four; the programs bring a ring into that form first.
- **`Descartes.whole`**: from any ring with whole bends, one of them negative, whatever swaps are made, the four circles at hand touch each other again, and their bends are whole numbers and not 0. Here the ring need not be reduced.
- **`Descartes.counts`**: for the ring of bend -1 with 2, 2 and 3 in it, swaps reach 8 circles with a positive bend up to 10, 168 up to 100 and 3,328 up to 1,000, as in the README's table.

### 4. What they do not say

- **Whether the circles fill the ring.** The packing is here what swaps can reach from the first four. That this leaves no gap of any size is another theorem.
- **That no two circles overlap**, and that all lie inside the ring. Only the four at hand are shown to touch. That circles from different branches never cross is not stated, though the README's picture suggests it.
- **Straight lines.** A line has bend 0 and is no circle here.
- **How fast the count grows.** That is Kontorovich and Oh's theorem, and the exponent has no formula.
- **The order.** The programs first go breadth-first and then give the branches to all cores. `T` lists the same circles in another order. The count and the bends that occur do not depend on it. The Python program also leaves out the swap that would undo the last one; `T` and the Rust program try it, and the test for a larger bend refuses it.
- **Rounding.** The programs keep bends exactly and places with about 16 digits. The theorems are about exact places. `--solve` and the drawing are not covered.
- **The programs' code** and its running time.

The project README says all seven.

### 5. Hypotheses and their counterexamples

`hc`, `hσ`, `hR` and `hT` say how circles are written and what the walk is, so they are not in the table.

| Hypothesis | Without it | Theorem |
| ---------- | ---------- | ------- |
| `hk` in `Descartes.rule` and in `Descartes.rule_places` | Lean reads 1/0 as 0, and two points between two circles would count as circles | `Descartes.rule_flat` |
| `ht` in the same two | four circles of bend 1 at one place | `Descartes.rule_apart` |
| `hk` in `Descartes.other_circle` | two points again | `Descartes.other_flat` |
| `ht` in `Descartes.other_circle` | four circles of bend 1 at one place | `Descartes.other_apart` |
| `hk` in `Descartes.walk` | two points of bend 0 bring in one circle twice | `Descartes.walk_flat` |
| `ht` in `Descartes.walk` | with all four at one place, two circles of bend 2 are the same | `Descartes.walk_apart` |
| `hred` in `Descartes.walk` | from -1, 6, 2 and 3 the walk never comes to the second circle of bend 3 | `Descartes.walk_unreduced` |
| `hn` in `Descartes.whole` | bends 1, 1, 4 and 12 touch each other, and one swap leads to bend 0 | `Descartes.whole_outside` |

`ht` in `Descartes.whole` is needed already for no swap at all: the theorem says that the first four touch each other.

The programs also ask that exactly one bend is negative. For a reduced ring that follows from the other conditions: `Descartes.neg_one`. So it is not a condition of `Descartes.walk`.

The programs never see a place: they take four whole numbers, and test Descartes' rule and that exactly one is negative. `Descartes.every_ring` says that four such numbers are always the bends of four circles that touch each other. The theorem asks that the other three are positive, where the programs only ask that they are not negative; that is the same, because with one negative bend Descartes' rule has no solution with a 0. So the theorems are about every ring that the programs accept.

`Descartes.ring_exists` gives a real ring with bends -1, 2, 2 and 3 that meets every condition, and `Descartes.run_exists` says that the walk exists for every limit. So the theorems are about something. `Descartes.first_ring` covers the first thing the programs do with a ring that the user gives: swaps always lead to a ring in which no swap lowers the largest bend, and its circles still touch.

The other side theorems are steps of the proof, so that the prover does not have to do it in one leap: `Descartes.product` (touching as one product of the numbers of two circles), `Descartes.two_answers` (the two answers with the square root), `Descartes.back` (a swap undoes itself), `Descartes.grow` and `Descartes.first_swaps` (bends grow along the walk), `Descartes.first_step`, `Descartes.independent` and `Descartes.two_paths` (different ways lead to different circles), `Descartes.words` (every circle has a way without an undone swap), `Descartes.carry` (swaps carry the extra number of section 6 along), and `Descartes.list_all` and `Descartes.list_once` (what the walk takes, and that it takes nothing twice).

One reviewer proved `Descartes.walk` from these steps alone, in 139 lines. So they are enough. Its file, in which the steps themselves are left open, is [walk-from-steps.lean.txt](2027-01-01-descartes/walk-from-steps.lean.txt); the worker is not sent it.

No gate reads these twenty-six names: they are not in the challenge. PR1 compares the whole library with [skeleton.lean.txt](2027-01-01-descartes/skeleton.lean.txt) by a command and shows its output.

### 6. Why nobody is met twice

Write every circle as a sum of the first four, each taken a whole number of times; the numbers may be negative. Say a row of swaps begins with circle `i` and never undoes a swap at once. Then the circle that comes in last has a negative number at `i` and at no other place. So the circle tells with which swap its way began. Take that swap as made, and the same holds for the next one. In the end the circle tells its whole way, and two ways never lead to one circle.

The numbers of a circle in the first four are only fixed when the first four are independent. With the bend and the place alone they are not: that is three numbers for each circle, and there are four circles. They become independent when each circle also carries the bend of the circle turned over in the unit circle. That follows from a table: for each two of four circles that touch, one product of their numbers is always -1, and for a circle with itself it is 1. Swaps carry this extra number along, and the bend and the place fix it. So circles that are equal have equal ways.

That nobody is left out has another reason. In a reduced ring any two bends add up to more than 0, which follows from Descartes' rule. From this every swap that does not undo the last one brings in a larger bend than all before, after the first swap. So a walk that stops at `n` loses nobody below `n`.

### 7. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove descartes <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-descartes/skeleton.lean.txt) (sha256 `11c05011de96c6b05099a6855ee426363472b8d8551abd4f24cc451889114f18`) as `descartes/Descartes/Basic.lean`: the imports, all 32 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. Each gets up to three runs of `opus`, with at most four attempts a run.
3. If one stays open, helper statements go above it, and each helper and then the theorem get up to three runs again. The README names the helpers.
4. What is still open after that stops the work, with a report to the operator.

This is the hardest project so far. The draft needs about 1,000 lines of helpers, and a worker's proof has to fit in one answer. With the steps of section 5, `Descartes.walk` is about 140 lines. In the draft, `Descartes.other_circle` and `Descartes.two_paths` take a little more than 200 lines each with their helpers, and `Descartes.first_ring` about 330; the longest proof that the worker closed for `perfect-numbers` has 327. `Descartes.other_circle` is the first of them in the file, and helpers are most likely there, and the roadmap's postponed step, a live Lean session for the prover, comes back if theorems stay open after step 3.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-descartes/draft.lean.txt) (sha256 `64d2ad0607cd62bdfffb877ba87f268d5c5e222d210c3e6c1a6b55a5c668f8eb`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-descartes/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

### 8. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the README, the workflow. The operator's review of the challenge is the sign-off.
2. **PR2:** the audit family `audits/descartes/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already:

- In exact fractions, with [check.py.txt](2027-01-01-descartes/check.py.txt): 15 rings, and for each of them `n` = 0, 1, 3, 10, 60 and 150. In 40 of these 90 cases there are circles to count. The walk as the statement has it takes no circle twice and takes the same circles as a search that remembers everything and looks at circles up to three times as strongly bent. The Python program's own `pack` gives the same count and the same bends. `Descartes.rule`, `Descartes.rule_places` and `Descartes.whole` were checked on all sets of four that up to five swaps reach, 7,275 of them. `Descartes.first_ring` was checked on 3,000 scrambled rings of the 15 roots, 2,410 of them not reduced, and `Descartes.every_ring` on 2,123 rings that the program's own `validate_root` accepts. Also `Descartes.counts`, and the rings of `Descartes.walk_unreduced` and `Descartes.other_line`. The Rust program was read and not run. All of this is about the `math` repo's `descartes/` as of its commit `dcd8fbcb`.
- In a scratch clone, the draft as the library and the six statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Descartes` with `srcDir = "descartes"` and `globs = ["Descartes.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `DescartesChallenge` with `srcDir = "descartes/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `descartes/challenge/DescartesChallenge.lean` declares exactly the six theorems `Descartes.rule`, `Descartes.rule_places`, `Descartes.other_circle`, `Descartes.walk`, `Descartes.whole` and `Descartes.counts` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-descartes/skeleton.lean.txt`, and `descartes/comparator.json` lists those six in `theorem_names`.
- **R3.** `[PR1]` `descartes/forbidden.json` is `{"forbidden": {}}`.
- **R4.** `[PR1]` The library `Descartes` proves the six theorems of R2 under the same names, with the statements copied verbatim.
- **R5.** `[PR1]` The library `Descartes` proves `Descartes.rule_flat`, `Descartes.rule_apart`, `Descartes.other_flat`, `Descartes.other_apart`, `Descartes.walk_flat`, `Descartes.walk_apart`, `Descartes.walk_unreduced` and `Descartes.whole_outside` with the statements they have in `docs/superpowers/specs/2027-01-01-descartes/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `Descartes` proves `Descartes.neg_one`, `Descartes.every_ring`, `Descartes.other_line`, `Descartes.ring_exists`, `Descartes.run_exists`, `Descartes.first_ring`, `Descartes.product`, `Descartes.two_answers`, `Descartes.back`, `Descartes.grow`, `Descartes.first_swaps`, `Descartes.first_step`, `Descartes.independent`, `Descartes.two_paths`, `Descartes.words`, `Descartes.carry`, `Descartes.list_all` and `Descartes.list_once` with the statements they have in the same file.
- **R7.** `[PR1]` `descartes/README.md` follows the project README standard, links the `math` repo's `descartes` project, credits Descartes, Elisabeth of Bohemia, Soddy, and Lagarias, Mallows and Wilks for the rule, and Graham, Lagarias, Mallows, Wilks and Yan for the tree of swaps, says that the filling of the ring, that circles do not overlap, straight lines, the growth of the count, the order of the walk, rounding and the program code are not covered, says that Mathlib has none of the six, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R8.** `[PR1]` `descartes/CLAUDE.md` says how a proof body gets into the project.
- **R9.** `[PR1]` The root README's `## Proofs` table lists `descartes`, and `.github/workflows/descartes.yml` is the renderer's output, and `tests/test_check_project_readmes.py` expects 6 projects.
- **R10.** `[PR1]` `docs/superpowers/specs/2027-01-01-descartes/` holds for every `prove` run on `descartes` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements.
- **R11.** `[PR1]` `descartes/Descartes/Basic.lean` and the challenge import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and a command in the directory of R10 shows it and that the challenge's six entries equal those of `skeleton.lean.txt`.
- **R12.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `descartes`.
- **R13.** `[PR2]` `audits/descartes/` holds the audit inputs of the family `descartes` and its `site.json`, which says who wrote the proofs and gives the credits of R7, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `descartes` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims that the circles fill the ring or do not overlap, how fast the count grows, or anything about the programs' code.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.

## Multi-Lens Review

Reviewed at commit: `a3bfd1c5` (the first draft, with 26 statements)

### Goal-Fit

Finding: worth proving; no headline is false, and `Descartes.walk` matches the programs. (1) The programs accept four whole numbers and see no place, and nothing said that these are the bends of a real ring. (2) The check of `Descartes.first_ring` skipped 1,390 of its 2,000 rings. (3) "Exactly two circles" is false when the other one is a straight line. (4) Nothing said that overlap is not covered. (5) 50 of the 90 comparisons of the walk had no circle in them.
Assumption: that the worker can close every theorem within its runs. The first long ones settle it.
Changes: (1) `Descartes.every_ring`; (2) counted, on 15 roots; (3) docstring, section 3 and `Descartes.other_line`; (4) section 4; (5) said. Also its proposal to ask for one negative bend in `Descartes.whole` in place of a reduced ring.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)

### Ergonomics

Finding: (1) Two steps were missing between the side theorems and `Descartes.walk`; the reviewer wrote them and proved `Descartes.walk` from the steps alone. (2) Five docstrings left out a condition or said too much. (3) Section 6 gave the wrong reason for independence and only half of the argument.
Assumption: that the worker finds these proofs within one answer of 32,000 tokens.
Changes: (1) `Descartes.words` and `Descartes.carry`; (2) and (3) rewritten.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)

### Risk

Finding: no headline is wrong; wrong pictures of touching circles fail the condition, and eight altered walks are refused or cannot exist. (1) As (3) of Goal-Fit. (2) The condition of `Descartes.whole` had no counterexample. (3) As (2) of Goal-Fit. (4) The two counterexamples of `Descartes.rule` were not stated for `Descartes.rule_places`.
Assumption: none in its own lens; the same as Goal-Fit outside it.
Changes: (2) `Descartes.whole_outside`; (4) both are stated.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)

### Adversarial Spec Review (comparison/judge designs only)

N/A: the spec has no comparison, evaluator or ambiguous acceptance criteria.

## External Review

### Round 1 (reviewed at `3f2e626e6368c6f847af4556cc13af4da60b3656`)

Report: [round1.md](2027-01-01-descartes-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | the Problem section says what is proved and what stays a matter of tests | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.2 | Fixed | section 7 has the measured lengths; `Descartes.product`, the table of products, is a new step above `Descartes.other_circle` | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.3 | Fixed | a sentence in section 5 | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.4 | Fixed | sections 5 and 6 both say "extra number" | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.5 | Fixed | section 4, "The order" | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.6 | Fixed | the Verification section names the commit | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.7 | Fixed | the reviewer's proof is kept as `walk-from-steps.lean.txt` | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |

Stopped: reviewer recommended stopping in round 1
