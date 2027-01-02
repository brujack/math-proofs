# triangle

[![CI](https://github.com/brujack/math-proofs/actions/workflows/triangle.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/triangle.yml)

Why a program that solves triangles finds every triangle that fits three given parts and no other, in Lean 4, as long as nothing is rounded. Back to the [root](../README.md). The program is in the [`triangle` project of the `math` repo](https://github.com/brujack/math/tree/master/triangle).

## What it proves

Give the program three of the six sides and angles of a triangle, at least one of them a side. It finds the others and the area, and draws the triangle. There is only a Python program. Below, `a`, `b` and `c` are the sides and `A`, `B` and `C` the angles opposite them, and the other letters are explained where they come. `atan` is the angle that has a given tangent, and `atan2(y, x)` is the direction of the point `(x, y)`, as an angle. Angles are in radians, so π is 180 degrees. Six things are proved:

- **Three sides** (`Triangle.three_sides`). The program refuses them when `a + b ≤ c`, `a + c ≤ b` or `b + c ≤ a`. Otherwise it takes W. Kahan's formulas. For the angle opposite the side `r`, between `p` and `q` with `p ≥ q`, this is `2 · atan √( ((p - q) + r) · m / ((p + (q + r)) · ((p - r) + q)) )`, where `m` is the smaller of `q` and `r`, minus the difference of `p` and the larger of the two. For the area, with `a ≥ b ≥ c`, it is `¼ √( (a + (b + c)) · (c - (a - b)) · (c + (a - b)) · (a + (b - c)) )`. Numbers are the sides, the angles and the area of a triangle exactly when the sides are not refused and the formulas give the rest.
- **Two sides and the angle between them** (`Triangle.two_sides`), for positive `a` and `b` and an angle `C` between 0 and π. Numbers with these parts belong to a triangle exactly when `c = √( (a - b)² + (2 · √(a · b) · sin(C/2))² )`, `A = atan2(a · sin C, (b - a) + 2 · a · sin²(C/2))`, the same for `B` with `a` and `b` changed over, and the area is `½ · a · b · sin C`.
- **Two angles and a side** (`Triangle.two_angles`), for a positive side opposite any of the three angles, and two positive angles with a sum below π. Numbers with these parts belong to a triangle exactly when the third angle is what is left of π, each other side is the given side divided by the sine of the angle opposite it, times the sine of the angle opposite the other side, and the area is half of two sides times the sine of the angle between them.
- **Two sides and an angle that is not between them** (`Triangle.ambiguous`): `x` opposite the angle `θ`, and `y`, with `y` positive and `θ` between 0 and π. The program makes a list of third sides. With the height `h = y · sin θ` and the root `w = √(x² - h²)` they are `y · cos θ + w` and `y · cos θ - w`, as far as they are sides at all. The program writes some of them in other ways that come to the same. To each belong the angle opposite `y`, which is `atan2(h, w)` for the first and `atan2(h, -w)` for the second, the third angle, which is `atan2(z · sin θ, y · sin²θ - w · cos θ)` with `-w` for `w` in the second, and the area `½ · y · z · sin θ`, where `z` is the third side. The triangles with the given parts are exactly the entries of this list, the longer third side first, none twice.
- **None, one or two** (`Triangle.how_many`). For the same `x`, `y` and `θ` the number of triangles is the one in the table of the program's README. For `θ` of 90 degrees or more there is none when `x ≤ y`, and one otherwise. For a smaller `θ` there is one when `x ≥ y`, none when `x < h`, one when `x = h`, and two when `x` lies between `h` and `y`. It counts different triangles, and not their places in the plane.
- **The line** (`Triangle.line`). The routine that draws an edge goes from dot to dot in whole numbers, by a method known as Bresenham's. It is at the other end after exactly as many passes of its loop as the longer of the distances across and down. After `n` passes the dot is `n` away from the start in the longer direction, lies between the two ends, and is at most half a dot from the true line, measured in the shorter direction.

All but the last are about exact numbers, and that is the largest gap. The program uses Kahan's formulas because they stay accurate when a computer rounds. That they do is [Kahan's result](https://people.eecs.berkeley.edu/~wkahan/Triangle.pdf), and it is not proved here. What is proved is that they are the right formulas when nothing is rounded.

Also not covered:

- **The tolerance.** Take the case where the given angle is not between the two sides, is below 90 degrees, and the side opposite it is the shorter one. When that side is within 4 machine epsilons of the height, the program takes the two as equal. (A machine epsilon is the gap between 1 and the next number that the computer has, about 2 · 10⁻¹⁶. It is taken times the larger of the side and the height.) `Triangle.ambiguous` has no tolerance. A side theorem, `Triangle.near_tangent`, says that the answer is then a true triangle with a side that differs by at most the tolerance.
- **The correction of the angles.** For two sides and an angle that is not between them, the program sets the larger of the two angles found, when it is at least 45 degrees, to what the others leave of 180 degrees. That is not in `Triangle.ambiguous` either. A side theorem, `Triangle.closed_angles`, says that it changes nothing in exact numbers.
- **The list of dots.** `Triangle.line` is about the passes of the loop, one after the other, and not about the list that the routine returns. It does not say which dot is taken when the line passes midway between two.
- **The range of the numbers.** The program also refuses triangles that exist, when their numbers are too large or too small for it or too far apart, such as three sides of 1e200. No theorem speaks of that.
- **The perimeter.** The program prints it as the sum of the three sides, and no theorem names it.
- **Degrees.** The theorems use radians.
- **More than three given parts:** which three the program takes, and what it prints about the others.
- **The program's code,** the characters and labels of the drawing, the SVG file and the messages.

The statements were written from the program at commit `3f301890` of the `math` repo. Up to its commit `57aa9017` the method has not changed. Reading it showed two wrong sentences, found by this work and repaired in math#411: that a part given beyond three is never refused, and that each corner of the drawing has its label, though one label can cover another.

Formal work on the same things exists elsewhere. S. Boldo proved in Coq how accurate the area is that a C program gets from Kahan's formula with rounded numbers, for sides and areas that are not extremely large or small ([2013](https://doi.org/10.1109/ARITH.2013.29)). For the area this is close to the part that is missing here; the program of this project multiplies the same factors in another order. J.-C. Filliâtre proved with Why3 that [Bresenham's line](https://toccata.gitlabpages.inria.fr/toccata/gallery/bresenham.en.html) takes the nearest dot in each column, for lines that go right and up and not steeply. The laws of cosines and sines are in Mathlib and have been proved in other systems, for example [in Isabelle](https://www.isa-afp.org/entries/Triangle.html) by M. Eberl. A web search on 2027-01-02, whose terms are in `search.txt` in the evidence directory, showed no formal proof of the case with two answers, or of how accurate Kahan's formula for the angle is.

Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. See [Who proved it](#who-proved-it).

## Quick start

```bash
make build LIB=Triangle
make check-proofs LIB=Triangle
make fidelity LIB=Triangle
```

## The mathematics

- **What a triangle is here.** Three points in the plane that are not on one line. The sides are their distances, the angles are those between the points, and the area is the area of the filled triangle as Mathlib measures it. So no formula is right by definition.
- **One pattern for the four cases.** First, in every triangle the formulas give its parts. Second, there is a triangle with the given parts. Its other parts are then what the formulas give, so numbers that come from the formulas are the parts of a triangle.
- **Kahan's angle.** The tangent of half an angle, squared, is `(1 - cos) / (1 + cos)`. By the law of cosines this is a fraction of sums and differences of the sides. Kahan's brackets only change the order of the calculation.
- **Two answers.** Drop a perpendicular onto the unknown side `z`; its length is `h = y · sin θ`. Then `(z - y · cos θ)² = x² - h²`. This has no solution, one or two, and only those above 0 are sides. The product of the two solutions is `y² - x²`. For an angle from 90 degrees `y · cos θ` is not above 0, so at most one is left. For a smaller angle and `x ≥ y` the product is not above 0, so again only one is left.
- **The line.** After `n` passes the line has gone `n` dots in its longer direction. A running error, one whole number, says how far the dot is from the true line, and two tests on it in each pass keep that at half a dot or less.

### What it rests on

Main lemmas:

- `EuclideanGeometry.law_cos`: the law of cosines, for three points.
- `EuclideanGeometry.angle_add_angle_add_angle_eq_pi`: the angles sum to π.
- `Affine.Triangle.volume_eq_mul_sin`: the area as half of two sides times the sine of the angle between them. The law of sines follows by writing the area in two ways.
- `Affine.Simplex.volume_eq_volume_real_closedInterior`: this area is the area of the filled triangle as a measure.
- `Real.injOn_cos`: two angles between 0 and π with the same cosine are equal.
- `Complex.arg_mul_cos_add_sin_mul_I`: the direction of a point at the angle `θ` is `θ`, which makes `atan2` right.

The citation ban in `forbidden.json` keeps the proofs from citing Mathlib's forms of Heron's formula, which are close to the area part of `Triangle.three_sides`.

## The proof in Lean

### From math to Lean

In the table `x` is the side opposite the angle `θ`, `y` the other given side and `z` the third side; `h = y · sin θ` is the height and `w = √(x² - h²)`. `p`, `q` and `r` are three sides, with the angle opposite `r`. In `Triangle.with_angles` and `Triangle.direction` `r` is any size above 0.

| Step | Mathematics | Lean |
|---|---|---|
| 1 | For three points not on one line, the area is half of two sides times the sine of the angle between them | `Triangle/Basic.lean:Triangle.area` |
| 2 | In every triangle: positive sides, angles between 0 and π with the sum π, the law of cosines, the law of sines, and the area from two sides and the angle between them | `Triangle/Basic.lean:Triangle.laws` |
| 3 | For two positive sides and an angle between 0 and π there is a triangle with this angle between them | `Triangle/Basic.lean:Triangle.drawn` |
| 4 | Two triangles that agree in two sides and the angle between them agree in all parts | `Triangle/Basic.lean:Triangle.same` |
| 5 | For `r` above 0 and `θ` between 0 and π, the direction of the point `(r · cos θ, r · sin θ)` is `θ` | `Triangle/Basic.lean:Triangle.direction` |
| 6 | The angle opposite a side, from that side, another one and the angle between them, by `atan2` | `Triangle/Basic.lean:Triangle.opposite_angle` |
| 7 | For positive `p` and `q`, `θ` between 0 and π and `r² = p² + q² - 2pq · cos θ`, Kahan's formula gives `θ` | `Triangle/Basic.lean:Triangle.half_angle` |
| 8 | In a triangle each side is shorter than the two others together | `Triangle/Basic.lean:Triangle.inequality` |
| 9 | Three numbers, each less than the two others together, are the sides of a triangle | `Triangle/Basic.lean:Triangle.from_sides` |
| 10 | Kahan's formula gives the area of every triangle | `Triangle/Basic.lean:Triangle.heron` |
| 11 | Numbers are the parts of a triangle exactly when the program's test lets the sides pass and Kahan's formulas give the angles and the area | `Triangle/Basic.lean:Triangle.three_sides` |
| 12 | For two positive sides and an angle between 0 and π between them: numbers are the parts of a triangle exactly when the program's formulas give the rest | `Triangle/Basic.lean:Triangle.two_sides` |
| 13 | For two positive angles with a sum below π and `r` above 0 there is a triangle with these angles whose sides are `r` times the sines | `Triangle/Basic.lean:Triangle.with_angles` |
| 14 | For a positive side and two positive angles with a sum below π: numbers are the parts of a triangle exactly when the program's formulas give the rest | `Triangle/Basic.lean:Triangle.two_angles` |
| 15 | The law of cosines says the same as `(z - y · cos θ)² = x² - h²` | `Triangle/Basic.lean:Triangle.height` |
| 16 | When `h` is from 0 to `x`, and nothing is divided by 0, the program's fractions are `y · cos θ + w` and `y · cos θ - w` | `Triangle/Basic.lean:Triangle.roots` |
| 17 | For `y` above 0 and `θ` from 90 to below 180 degrees, the program's list holds exactly the third sides that fit | `Triangle/Basic.lean:Triangle.third_side_wide` |
| 18 | The same for `θ` above 0 and below 90 degrees | `Triangle/Basic.lean:Triangle.third_side_sharp` |
| 19 | The same for every `θ` between 0 and 180 degrees | `Triangle/Basic.lean:Triangle.third_side` |
| 20 | For `y` above 0 and `θ` between 0 and 180 degrees, the triangles are exactly the entries of the list, the longer third side first, none twice | `Triangle/Basic.lean:Triangle.ambiguous` |
| 21 | For the same `y` and `θ`, the table of none, one and two triangles | `Triangle/Basic.lean:Triangle.how_many` |
| 22 | For positive `p` and `q` and `r` between their difference and their sum, Kahan's formula and the law of cosines give the same angle | `Triangle/Basic.lean:Triangle.school_rule` |
| 23 | A triangle with all sides times `t`, for `t` above 0, has the same angles and `t²` times the area | `Triangle/Basic.lean:Triangle.scale` |
| 24 | For every triangle there is another with the same angles and no side the same, so three angles are not enough | `Triangle/Basic.lean:Triangle.angles_alone` |
| 25 | In a triangle, the program's correction of the angles changes nothing | `Triangle/Basic.lean:Triangle.closed_angles` |
| 26 | For `y` above 0, `θ` between 0 and 90 degrees and `x` within `m` of the height, the right-angled triangle that the program answers with exists, and its side opposite `θ` differs from `x` by at most `m` | `Triangle/Basic.lean:Triangle.near_tangent` |
| 27 | For every triangle, the points `(0, 0)`, `(c, 0)` and `(b · cos A, b · sin A)` have its sides as distances, and the third lies above the line of the first two | `Triangle/Basic.lean:Triangle.frame` |
| 28 | On a canvas of at least 6 by 3 characters, with any rounding to a nearest whole number, each corner leaves one character free on every side | `Triangle/Basic.lean:Triangle.fits` |
| 29 | After `n` passes the line has made `n` steps in the longer direction, and at most half a dot is missing in the other | `Triangle/Basic.lean:Triangle.line_steps` |
| 30 | From this, both directions are complete exactly when `n` is the longer distance, and neither goes too far before | `Triangle/Basic.lean:Triangle.line_end` |
| 31 | The line is at its end exactly after as many passes as the longer distance, and until then each dot lies between the ends and at most half a dot from the true line | `Triangle/Basic.lean:Triangle.line` |
| 32 | The sides 3, 4 and 5 have the angles `2 · atan(1/3)`, `2 · atan(1/2)` and 90 degrees and the area 6 | `Triangle/Basic.lean:Triangle.three_four_five` |
| 33 | With angles of 90 and 60 degrees and 40 between them, the side opposite the 60 degrees is `40 · √3`, about 69.3, and there is such a triangle | `Triangle/Basic.lean:Triangle.river` |
| 34 | With the sides 6 and 8 and 30 degrees opposite the 6, the third side is `4√3 + 2√5` or `4√3 - 2√5`, and both occur | `Triangle/Basic.lean:Triangle.six_eight` |
| 35 | No triangle has the sides 1, 1 and 3, or the sides 1 and 3 with 80 degrees opposite the 1, or the sides 1 and 2 with 90 degrees opposite the 1 | `Triangle/Basic.lean:Triangle.no_triangle` |
| 36 | When a condition of `Triangle.two_sides` fails, the formulas still give numbers, and no triangle has them | `Triangle/Basic.lean:Triangle.two_sides_needed` |
| 37 | The same for `Triangle.two_angles` | `Triangle/Basic.lean:Triangle.two_angles_needed` |
| 38 | For `y = 0`, for `θ = 0` and for `θ = π` there are examples where the list is not empty and the table does not say 0, and there is no triangle | `Triangle/Basic.lean:Triangle.ambiguous_needed` |

### Who proved it

Every body arrived through `worker_client.py prove triangle <theorem> --engine opus --apply`; the evidence for each run is in `docs/superpowers/specs/2027-01-01-triangle/`, indexed in its `INDEX.txt`. There are no helper statements beyond those of the approved spec.

| Headline | Help | Closed by | Engine |
|---|---|---|---|
| `Triangle.three_sides` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Triangle.two_sides` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Triangle.two_angles` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Triangle.ambiguous` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Triangle.how_many` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Triangle.line` | unaided | run 1, attempt 3 | `claude-opus-5-6` |

`claude-opus-5-6`, through the worker's frontier engine, closed all 38 theorems on 2027-01-02, each in its first run, in 55 attempts. No other engine was used. The 32 side theorems were in the spec from the start, and many of them are steps that lead to a headline: "unaided" means that nothing was added to them.

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory `docs/superpowers/specs/2027-01-01-triangle/`. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. No proof uses `decide +kernel` or a raised limit. What Lean works out by `decide` is small, such as that the corners 0, 1 and 2 are different.

## Statement fidelity

The six headline statements live in `challenge/TriangleChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Triangle` checks that the proofs match them. Mathlib has none of the six.

`Triangle.two_sides_needed` shows that `Triangle.two_sides` needs each of its conditions on the sides and the angle, and `Triangle.two_angles_needed` the same for `Triangle.two_angles`. `Triangle.ambiguous_needed` shows that `Triangle.ambiguous` and `Triangle.how_many` need a positive `y` and an angle between 0 and π. `Triangle.three_sides` and `Triangle.line` have no condition beyond the equations that say what the program calculates, and those have no counterexample in any of the theorems. The side theorems have conditions that say which numbers a step is about; whether each of them is needed was not examined.

A theorem whose conditions contradict each other would say nothing. These do not:

- `Triangle.three_four_five` is a triangle for `Triangle.three_sides`, with the sides 3, 4 and 5, and for `Triangle.two_sides`, with the sides 3 and 4 and the right angle between them.
- `Triangle.river` has one for `Triangle.two_angles`, with the angles of 90 and 60 degrees and the side 40.
- `Triangle.six_eight` has two for `Triangle.ambiguous` and `Triangle.how_many`, with the sides 6 and 8 and 30 degrees.
- For `Triangle.line` there is a run of the loop for every two ends, because each pass is fixed by the one before.

The file `runs_exist.lean.txt` in the evidence directory applies each headline to such a triangle or line; `runs_exist.txt` is what Lean says to it. No gate runs that file.

`forbidden.json` bans `EuclideanGeometry.mul_sin_eq_sqrt_mul_sub_mul_sub_mul_sub`, `Affine.Triangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub` and `Affine.Triangle.volume_sq_eq_mul_sub_mul_sub_mul_sub`; the check follows every proof's full dependency closure.

## Build and test

`make build LIB=Triangle`, then `make check-proofs LIB=Triangle` and `make fidelity LIB=Triangle`.

## References

- S. Boldo, How to Compute the Area of a Triangle: a Formal Revisit, 21st IEEE Symposium on Computer Arithmetic, 2013 (https://doi.org/10.1109/ARITH.2013.29).
- J. E. Bresenham, Algorithm for computer control of a digital plotter, IBM Systems Journal 4(1), 1965 (https://doi.org/10.1147/sj.41.0025).
- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336).
