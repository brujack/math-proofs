# descartes

[![CI](https://github.com/brujack/math-proofs/actions/workflows/descartes.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/descartes.yml)

Circles that touch each other, in Lean 4: Descartes' rule, the other circle that touches three, and a walk through a packing of circles that meets each one once. Back to the [root](../README.md). The programs are in the [`descartes` project of the `math` repo](https://github.com/brujack/math/tree/master/descartes).

## What it proves

Lay circles in a ring so that they touch, and fill every gap with one more circle, without end. The programs, in Rust and in Python, count these circles, more than eleven thousand million of them, and remember none. They know a circle by its bend, which is 1 over its radius; the ring around the others has a negative bend. They always hold four circles that touch each other. A *swap* takes one of the four out and puts in the one other circle that touches the remaining three. A ring of four is *reduced* when no swap makes its largest bend smaller. Six things are proved:

- **Descartes' rule.** When each of four circles touches each other one, `(a + b + c + k)² = 2 · (a² + b² + c² + k²)` for their bends.
- **The same rule for their places**, each multiplied by its bend, as complex numbers.
- **The other circle.** A circle that touches three of them is the fourth, or the one other circle: its bend is twice the sum of the three minus the old one, and its bend times its place follows the same rule. When that gives bend 0, the other one is a straight line and no circle.
- **Nobody is met twice.** From a reduced ring, the walk of the programs takes every circle with a positive bend up to `n` that swaps can reach, each exactly once. So its count is the number of these circles.
- **Whole numbers.** From a ring with whole bends, one of them negative, every circle that swaps reach has a whole bend, and the four at hand always touch.
- **The table.** For the ring of bend -1 with 2, 2 and 3 in it there are 8 circles up to bend 10, 168 up to 100 and 3,328 up to 1,000.

The rule is Descartes', from his letters to Elisabeth of Bohemia. Soddy found it again. Lagarias, Mallows and Wilks gave the same rule for the places. The tree of swaps, and the whole numbers in it, are in the paper of Graham, Lagarias, Mallows, Wilks and Yan.

Seven things are not covered: that the circles fill the ring, that no two of them overlap, straight lines, how fast the count grows, the order in which the programs go, rounding, and the programs' code. The packing is here what swaps can reach from the first four circles.

Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. See [Who proved it](#who-proved-it).

## Quick start

```bash
make build LIB=Descartes
make check-proofs LIB=Descartes
make fidelity LIB=Descartes
```

## The mathematics

- **Touching.** Two circles with bends `k` and `l` touch when the distance of their centres is `|1/k + 1/l|`: the sum of the radii side by side, and the difference when one is a ring around the other.
- **The rule.** Give each circle four numbers: its bend, its bend times each of the two coordinates of its centre, and the bend of the circle turned over in the unit circle. There is a product of two such rows that is 1 for a circle with itself and -1 for two circles that touch. So four circles that touch each other have a fixed table of products. Turning the table round gives Descartes' rule, for the bends and for the places.
- **The other circle.** The same table leaves two answers for a row that has the product -1 with three given ones. They are the fourth circle and twice the sum of the three minus the fourth.
- **Nobody is met twice.** Write every circle as a sum of the first four, each taken a whole number of times; the numbers may be negative. If a row of swaps begins with circle `i` and never undoes a swap at once, the circle that comes in last has a negative number at `i`, and nowhere else. So the circle tells with which swap its way began. Take that swap as made, and the same holds for the next one. In the end the circle tells its whole way, and two ways never lead to one circle.
- **Nobody is left out.** In the ring that the programs start from, any two bends add up to more than 0. So every swap after the first that does not go back brings in a larger bend than all before, and a walk that stops at `n` loses nobody below `n`.
- **Every ring.** The programs take four whole numbers and never see a place. Four whole numbers that fit the rule, one of them negative, are always the bends of four circles that touch.

### What it rests on

Main lemmas:

- `mul_eq_one_comm`: when one square table undoes another from one side, it does so from the other side too. This is what turns the table of products round.
- `sq_eq_sq_iff_abs_eq_abs`: two squares are equal exactly when the numbers are equal up to their sign. It makes touching a statement about one product.
- `List.isChain_cons_cons`: what it means, step by step, that a row of swaps never undoes a swap at once.
- `List.nodup_finRange` and `List.Nodup.append`: no list names a swap twice, and lists without a common entry can be joined, so that the walk takes nothing twice.

Mathlib has neither Descartes' rule nor anything about such packings, so nothing is banned.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | Touching is one product of the numbers of two circles | `Descartes/Basic.lean:Descartes.product` |
| 2 | Descartes' rule for the bends | `Descartes/Basic.lean:Descartes.rule` |
| 3 | The same rule for each bend times its place | `Descartes/Basic.lean:Descartes.rule_places` |
| 4 | With bend 0 read as a radius of 0, both rules fail | `Descartes/Basic.lean:Descartes.rule_flat` |
| 5 | For four circles that do not touch, both rules fail | `Descartes/Basic.lean:Descartes.rule_apart` |
| 6 | The fourth bend is the sum of the others, plus or minus twice a square root | `Descartes/Basic.lean:Descartes.two_answers` |
| 7 | The circles that touch three of the four | `Descartes/Basic.lean:Descartes.other_circle` |
| 8 | With bend 0 read as a radius of 0, this fails | `Descartes/Basic.lean:Descartes.other_flat` |
| 9 | For circles that do not touch, this fails | `Descartes/Basic.lean:Descartes.other_apart` |
| 10 | Bends 1, 1, 4 and 12: the other one is a straight line | `Descartes/Basic.lean:Descartes.other_line` |
| 11 | In a reduced ring exactly one bend is negative | `Descartes/Basic.lean:Descartes.neg_one` |
| 12 | Every four whole numbers that the programs accept are the bends of circles that touch | `Descartes/Basic.lean:Descartes.every_ring` |
| 13 | The same swap twice changes nothing | `Descartes/Basic.lean:Descartes.back` |
| 14 | The circle tells with which swap its way began | `Descartes/Basic.lean:Descartes.first_step` |
| 15 | Two ways never lead to one circle | `Descartes/Basic.lean:Descartes.two_paths` |
| 16 | The four rows of numbers are independent | `Descartes/Basic.lean:Descartes.independent` |
| 17 | Every circle has a way in which no swap is undone at once | `Descartes/Basic.lean:Descartes.words` |
| 18 | Bends grow along the way | `Descartes/Basic.lean:Descartes.grow` |
| 19 | The first swap in a reduced ring starts that growth | `Descartes/Basic.lean:Descartes.first_swaps` |
| 20 | Swaps keep each row the row of a circle | `Descartes/Basic.lean:Descartes.carry` |
| 21 | What the walk from four circles takes | `Descartes/Basic.lean:Descartes.list_all` |
| 22 | It takes nothing twice | `Descartes/Basic.lean:Descartes.list_once` |
| 23 | The whole walk takes each circle up to `n` exactly once | `Descartes/Basic.lean:Descartes.walk` |
| 24 | The walk exists for every limit | `Descartes/Basic.lean:Descartes.run_exists` |
| 25 | A real ring that meets every condition: bends -1, 2, 2 and 3 | `Descartes/Basic.lean:Descartes.ring_exists` |
| 26 | Without touching, the walk takes a circle twice | `Descartes/Basic.lean:Descartes.walk_apart` |
| 27 | With bends 0 allowed, this fails | `Descartes/Basic.lean:Descartes.walk_flat` |
| 28 | From a ring that is not reduced, the walk misses a circle | `Descartes/Basic.lean:Descartes.walk_unreduced` |
| 29 | Swaps turn every ring into a reduced one | `Descartes/Basic.lean:Descartes.first_ring` |
| 30 | Every circle that swaps reach has a whole bend, and the four at hand touch | `Descartes/Basic.lean:Descartes.whole` |
| 31 | Without a negative bend, a swap can lead to a straight line | `Descartes/Basic.lean:Descartes.whole_outside` |
| 32 | 8, 168 and 3,328 circles | `Descartes/Basic.lean:Descartes.counts` |

### Who proved it

Every body arrived through `worker_client.py prove descartes <theorem> --engine opus --apply`; the evidence for each run is in `docs/superpowers/specs/2027-01-01-descartes/`, indexed in its `INDEX.txt`. There are no helper statements beyond those of the approved spec.

| Headline | Help | Closed by | Engine |
|---|---|---|---|
| `Descartes.rule` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Descartes.rule_places` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Descartes.other_circle` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Descartes.walk` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Descartes.whole` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Descartes.counts` | unaided | run 1, attempt 2 | `claude-opus-5-6` |

`claude-opus-5-6`, through the worker's frontier engine, closed all 32 theorems, each in its first run, in 45 attempts. No other engine was used. The 26 side theorems were in the spec from the start, and many of them are steps that lead to a headline: "unaided" means that nothing was added to them.

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. In `Descartes.counts` the kernel does six calculations itself (`decide +kernel`): the counts 8, 168 and 3,328, and three steps towards them. This adds no axiom.

## Statement fidelity

The six headline statements live in `challenge/DescartesChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Descartes` checks that the proofs match them. Mathlib has none of the six; the one Descartes in it is his rule of signs, another theorem.

Each condition has a named counterexample: `Descartes.rule_flat`, `Descartes.rule_apart`, `Descartes.other_flat`, `Descartes.other_apart`, `Descartes.walk_flat`, `Descartes.walk_apart`, `Descartes.walk_unreduced` and `Descartes.whole_outside`. The equations for the swap, the walk and the list have none, because they say what a run of the programs is. The programs also ask that one bend is negative; for a reduced ring that follows, by `Descartes.neg_one`. `Descartes.ring_exists` and `Descartes.run_exists` show that the conditions can hold together, so the theorems are about something, and `Descartes.every_ring` and `Descartes.first_ring` show that they cover every ring that the programs accept.

## Build and test

`make build LIB=Descartes`, then `make check-proofs LIB=Descartes` and `make fidelity LIB=Descartes`.

## References

- L. Shapiro (ed. and tr.), The Correspondence between Princess Elisabeth of Bohemia and René Descartes, University of Chicago Press, 2007, ISBN 978-0-226-20442-0. The letters of November 1643 have the rule, as an answer to Elisabeth's solution of the problem of three circles.
- F. Soddy, The Kiss Precise, Nature 137, 1936 (https://doi.org/10.1038/1371021a0).
- J. C. Lagarias, C. L. Mallows and A. R. Wilks, Beyond the Descartes Circle Theorem, American Mathematical Monthly 109, 2002 (https://doi.org/10.1080/00029890.2002.11920896).
- R. L. Graham, J. C. Lagarias, C. L. Mallows, A. R. Wilks and C. H. Yan, Apollonian circle packings: number theory, Journal of Number Theory 100, 2003 (https://doi.org/10.1016/S0022-314X(03)00015-5).
- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336).
