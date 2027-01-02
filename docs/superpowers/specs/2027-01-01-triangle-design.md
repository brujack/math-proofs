# triangle: every triangle that fits three given parts, when nothing is rounded

- **Date:** 2027-01-01
- **Status:** Approved
- **Approved:** 2027-01-01, operator: "Yes", to the question "Do you approve all seven: the sq, triangle and pi specs, the prime, twin-primes and goldbach designs, and scheduling the Chudnovsky audit with the change to our tool?"
- **Requested by:** the operator, 2027-01-01: "Yes, pi is an interesting change", to the question "Do you approve all five: the amicable and collatz specs, the sq, triangle and pi designs, and my preparing an audit of the public Chudnovsky proof?" The design that this approved also proposed the citation ban of section 1.

## Problem

Give the program of the `math` repo's `triangle` project three of the six sides and angles of a triangle, at least one of them a side. It finds the others, the area and the perimeter, and draws the triangle. There is only a Python program.

It does not use the formulas from school. For three sides it uses Kahan's, which are the same in exact numbers but lose fewer digits when a computer rounds. For the other cases it has rearranged formulas of the same kind. When the given angle is not between the two given sides, there can be no triangle, one or two, and a table in the README says which.

That README proves the formulas in words. That the formulas in the code are the same ones, that they give every triangle that fits and no other, and that the table is complete, is left to tests. This project proves these three, and that the routine which draws an edge ends, with every dot at most half a dot from the line.

**What stays unproved is accuracy, and accuracy is the reason why the program uses Kahan's formulas.** The theorems about triangles are about exact real numbers. They say that the formulas are right. They do not say that they are better than those from school, and they would not notice a change that only loses digits. That Kahan's formulas stay accurate is his result, and neither the `math` repo nor this project proves it.

It is one of the projects of the [roadmap](../plans/2026-12-31-better-proofs-roadmap.md).

Checked against the pinned Mathlib, its Archive and its Counterexamples (searched for the words heron, kahan, bresenham, law_cos and ambiguous case): none has a headline. Mathlib has the laws of cosines and sines, the sum of the angles and the area as half a product, which the proofs are meant to use. It also has Heron's formula, which is the area part of `Triangle.three_sides` in another form.

## Design

### 1. The project

A project `triangle`, library `Triangle`, laid out like `perfect-numbers`. Mathlib has `Affine.Triangle` and `CategoryTheory.Pretriangulated.Triangle`, both inside other names, so `Triangle` is free as long as no file of the project opens these. All imports are named modules, settled before the first prove run.

`triangle/forbidden.json` bans Mathlib's three forms of Heron's formula, so that the area from three sides is this project's own proof:

| Constant | Declaring module |
| -------- | ---------------- |
| `EuclideanGeometry.mul_sin_eq_sqrt_mul_sub_mul_sub_mul_sub` | `Mathlib.Geometry.Euclidean.Volume.Triangle` |
| `Affine.Triangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub` | `Mathlib.Geometry.Euclidean.Volume.Triangle` |
| `Affine.Triangle.volume_sq_eq_mul_sub_mul_sub_mul_sub` | `Mathlib.Geometry.Euclidean.Volume.Triangle` |

`Affine.Triangle.volume_eq_mul_sin`, half of two sides times the sine of the angle between them, stands in the same file. It stays allowed, and `Triangle.area` uses it.

### 2. How a triangle and the program are written down

- **A triangle.** The corners are numbered 0, 1 and 2. `s i` is the side opposite corner `i` and `α i` is the angle at it, so the program's a, b, c and A, B, C are `s 0`, `s 1`, `s 2` and `α 0`, `α 1`, `α 2`. `T s α K` says that there are three points in the plane, not on one line, with these distances and angles, and that the filled triangle has the area `K`, as Mathlib measures areas. The condition `hT` spells this out, so the challenge needs no definition.
- **Any naming.** Where a theorem speaks of corners `i`, `j`, `k`, they are the three corners in any order. So one theorem covers all ways of naming the given parts.
- **Kahan's angle.** `F p q r` is what the function `_kahan_angle` returns, with its brackets: the angle opposite the side `r`, between the sides `p` and `q`. `hF` says so.
- **`hypot` and `atan2`.** `hypot(x, y)` is written `√(x ^ 2 + y ^ 2)`, and `atan2(y, x)` is `Complex.arg ⟨x, y⟩`, the direction of the point `(x, y)`.
- **The third sine.** `S` holds the three sines in the case of two angles. The third is taken from the smaller of the sum of the two angles and π minus that sum, as in the program.
- **The list.** `L` is what the function `_ssa_third_sides` returns for the side `x`, the other side `y` and the angle `θ` opposite `x`, without its tolerance. Each entry is a third side and a square root with its sign. `h` is the height `y sin θ` and `r` the square root.
- **The line.** `q n` holds the column, the row and the running error of the function `_bresenham` after `n` passes of its loop. The function returns the dots `q 0`, `q 1` and so on up to the first that is the end.

Three things are particular to Lean. `Set.encard` in `Triangle.how_many` is the number of things in a set, and infinite for a set without end, so 0 says that there is nothing in it. A square root of a negative number is 0, and so is a number divided by 0. In `Triangle.three_sides` the program's test stands beside the formulas, so they are used only for sides that make a triangle. In the other cases the conditions, or the tests in the list, see to it.

### 3. The headline theorems

```lean
theorem Triangle.three_sides (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ p q r, F p q r = 2 * Real.arctan √(((max p q - min p q) + r) *
      (min (min p q) r - (max p q - max (min p q) r)) /
        ((max p q + (min p q + r)) * ((max p q - r) + min p q))))
    (s α : Fin 3 → ℝ) (K : ℝ) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    T s α K ↔
      (∀ a b c, a ≠ b → b ≠ c → c ≠ a → ¬ s a + s b ≤ s c ∧ α c = F (s a) (s b) (s c)) ∧
      K = 1 / 4 * √((s i + (s j + s k)) * (s k - (s i - s j)) * (s k + (s i - s j)) * (s i + (s j - s k)))

theorem Triangle.two_sides (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α : Fin 3 → ℝ) (K : ℝ) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hi : 0 < s i) (hj : 0 < s j) (h0 : 0 < α k) (hπ : α k < Real.pi) :
    T s α K ↔
      s k = √((s i - s j) ^ 2 + (2 * √(s i * s j) * Real.sin (α k / 2)) ^ 2) ∧
      α i = Complex.arg ⟨(s j - s i) + 2 * s i * Real.sin (α k / 2) * Real.sin (α k / 2),
        s i * Real.sin (α k)⟩ ∧
      α j = Complex.arg ⟨(s i - s j) + 2 * s j * Real.sin (α k / 2) * Real.sin (α k / 2),
        s j * Real.sin (α k)⟩ ∧
      K = 1 / 2 * s i * s j * Real.sin (α k)

theorem Triangle.two_angles (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α S : Fin 3 → ℝ) (K : ℝ) (u v t : Fin 3) (huv : u ≠ v) (hvt : v ≠ t) (htu : t ≠ u)
    (hS : ∀ l, S l = if l = t then Real.sin (min (α u + α v) (Real.pi - (α u + α v)))
      else Real.sin (α l))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (hi : 0 < s i)
    (hu : 0 < α u) (hv : 0 < α v) (hπ : α u + α v < Real.pi) :
    T s α K ↔
      α t = Real.pi - (α u + α v) ∧
      (∀ l, l ≠ i → s l = s i / S i * S l) ∧
      K = 1 / 2 * s i * s j * S k

theorem Triangle.ambiguous (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (x y θ h r : ℝ) (L : List (ℝ × ℝ)) (hy : 0 < y) (h0 : 0 < θ) (hπ : θ < Real.pi)
    (hh : h = y * Real.sin θ) (hr : r = √(x - h) * √(x + h))
    (hL : L = if Real.pi / 2 ≤ θ then
        if x ≤ y then [] else [((x - y) * (x + y) / (r - y * Real.cos θ), r)]
      else if y ≤ x then [(y * Real.cos θ + r, r)]
      else if x - h < 0 then []
      else if x - h ≤ 0 then [(y * Real.cos θ, 0)]
      else [(y * Real.cos θ + r, r), ((y - x) * (y + x) / (y * Real.cos θ + r), -r)]) :
    (L.map Prod.fst).Pairwise (· > ·) ∧
      ∀ (s α : Fin 3 → ℝ) (K : ℝ), s i = x → s j = y → α i = θ →
        (T s α K ↔ ∃ p ∈ L, s k = p.1 ∧
          α j = Complex.arg ⟨p.2, y * Real.sin θ⟩ ∧
          α k = Complex.arg ⟨y * Real.sin θ ^ 2 - p.2 * Real.cos θ, p.1 * Real.sin θ⟩ ∧
          K = 1 / 2 * y * p.1 * Real.sin θ)

theorem Triangle.how_many (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (i j : Fin 3) (hij : i ≠ j) (x y θ : ℝ) (hy : 0 < y) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    {q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ |
        T q.1 q.2.1 q.2.2 ∧ q.1 i = x ∧ q.1 j = y ∧ q.2.1 i = θ}.encard =
      if Real.pi / 2 ≤ θ then if x ≤ y then 0 else 1
      else if y ≤ x then 1
      else if x < y * Real.sin θ then 0
      else if x = y * Real.sin θ then 1
      else 2

theorem Triangle.line (x0 y0 x1 y1 : ℤ) (q : ℕ → ℤ × ℤ × ℤ) (h0 : q 0 = (x0, y0, |x1 - x0| + -|y1 - y0|))
    (hq : ∀ n, q (n + 1) =
      (if -|y1 - y0| ≤ 2 * (q n).2.2 then (q n).1 + (if x1 - x0 < 0 then -1 else 1) else (q n).1,
        if 2 * (q n).2.2 ≤ |x1 - x0| then (q n).2.1 + (if y1 - y0 < 0 then -1 else 1) else (q n).2.1,
        (q n).2.2 + (if -|y1 - y0| ≤ 2 * (q n).2.2 then -|y1 - y0| else 0) +
          (if 2 * (q n).2.2 ≤ |x1 - x0| then |x1 - x0| else 0))) (n : ℕ) :
    (((q n).1, (q n).2.1) = (x1, y1) ↔ (n : ℤ) = max |x1 - x0| |y1 - y0|) ∧
      (n ≤ max |x1 - x0| |y1 - y0| →
        max |(q n).1 - x0| |(q n).2.1 - y0| = n ∧
        min x0 x1 ≤ (q n).1 ∧ (q n).1 ≤ max x0 x1 ∧ min y0 y1 ≤ (q n).2.1 ∧ (q n).2.1 ≤ max y0 y1 ∧
        2 * |((q n).1 - x0) * (y1 - y0) - ((q n).2.1 - y0) * (x1 - x0)| ≤ max |x1 - x0| |y1 - y0|)
```

In words:

- **`Triangle.three_sides`**: numbers are the sides, the angles and the area of a triangle exactly when the program's test does not refuse the sides, each angle is what `_kahan_angle` gives, and the area is what `_kahan_area` gives. The program sorts the sides first. In exact numbers every order gives the same area, so the theorem asks for none.
- **`Triangle.two_sides`**: the same for two sides and the angle between them, both sides positive and the angle between 0 and π.
- **`Triangle.two_angles`**: the same for two angles and one side, opposite any of the three angles. The side and the angles are positive, and the two angles sum to less than π.
- **`Triangle.ambiguous`**: for a positive `y` and an angle `θ` between 0 and π, the triangles with the side `x` opposite `θ` and the other side `y` are exactly the entries of the list `L`, each with the angles and the area that the program calculates for it. The longer third side comes first, and none comes twice.
- **`Triangle.how_many`**: for the same `y` and `θ`, the number of these triangles is the one in the README's table, which is shown below. It counts different sides, angles and areas, and not the places that a triangle can have in the plane.
- **`Triangle.line`**: the loop is at the end of the line after exactly as many passes as the longer of the two distances, and at no other time. Up to then the dot after `n` passes is `n` away from the start in the longer direction, lies between the two ends, and is at most half a dot from the true line, measured in the shorter direction.

The README's table, in the letters of the theorem, with `θ` for its A, `x` for its a, `y` for its b and `h` for the height `y sin θ`:

| Condition | Triangles |
| --------- | --------- |
| `θ` at least 90 degrees, `x ≤ y` | none |
| `θ` at least 90 degrees, `x > y` | one |
| `θ` below 90 degrees, `x ≥ y` | one |
| `θ` below 90 degrees, `x < h` | none |
| `θ` below 90 degrees, `x = h` | one, with a right angle opposite `y` |
| `θ` below 90 degrees, `h < x < y` | two |

`Triangle.how_many` has the numbers. The right angle in the fifth row is in `Triangle.ambiguous`, whose list then has the one entry with the square root 0.

"Exactly when" in the first four has two halves. Each triangle with the given parts comes out of the formulas. And what comes out of them is a triangle, so the formulas and their tests leave out a case only where there is no triangle. The program itself refuses more: see "The range of the numbers" in section 4.

**The program does two more things in the case of `Triangle.ambiguous`, and they are side theorems and not part of it.**

1. **The tolerance.** When the angle is below 90 degrees, `x` is shorter than `y`, and `x` is within 4 machine epsilons (times the larger of `x` and the height) of the height, the program takes the two as equal and answers with one triangle that has a right angle. `L` has no tolerance. `Triangle.near_tangent` says what the answer then is: a true triangle for the given `y` and `θ`, with a side opposite `θ` that differs from the given `x` by at most the tolerance. It is not the triangle for `x`. In exact numbers there may be two triangles for `x`, or none. When `x` is not shorter than `y`, or the angle is 90 degrees or more, the program does not use the tolerance, even for an `x` as near to the height.
2. **The correction of the angles.** The function `_close_angles` replaces the larger of the two angles found, when it is at least π / 4, by what the two others leave of π. `Triangle.closed_angles` says that this changes nothing in exact numbers.

### 4. What they do not say

- **Rounding**, for all but `Triangle.line`, which is about whole numbers. This is the largest gap; the Problem section says why. The README's table of right digits, and the height of 26,599 feet that the school rule gives for Mount Everest with four digits, are measurements. An example of what the theorems cannot see: take `mu` in `_kahan_angle` as `max(q, r) - (p - min(q, r))`. In exact numbers it is the same.
- **The tolerance and the correction of the angles** inside `Triangle.ambiguous`, as section 3 says.
- **The range of the numbers.** The program also refuses triangles that exist, when a number does not fit: three sides of 1e200, because the area is too large, three sides of 1e-200, because it is too small, or two sides of 1e300 with one of 1e-20, because they are too far apart. No theorem speaks of these refusals.
- **The perimeter.** The program prints it as `a + b + c`. No theorem names it, because this is what the word means.
- **The scaling.** The program scales the sides by a power of two before it starts and undoes it at the end. `Triangle.scale` says that this is harmless in exact numbers. That no digit is lost is not proved.
- **The order of two given parts.** The program takes them in alphabetical order. The theorems hold for both orders.
- **Degrees.** The theorems use radians.
- **More than three given parts:** which three the program takes, and the `extra` lines.
- **The list of dots.** `Triangle.line` is about the passes of the loop, and the list that the function returns is described in words. A condition on a function that returns the list from every state of the loop would contradict itself, because from some states the loop never ends.
- **Ties.** When the line passes midway between two dots, `Triangle.line` allows either.
- **The decimals of the angles** in the README, such as 36.8699 degrees. `Triangle.three_four_five` has these angles in exact form.
- **The drawing** beyond its corners and its lines: which characters it has, the labels, the SVG file. `Triangle.fits` says that a character is free on each side of each corner. It does not say that the three labels get three different places, and on the smallest canvas they sometimes do not.
- **The programs' code**, the messages and the command line.

The project README will say all of this but the items about the scaling, about the order of two given parts and about the decimals of the angles.

### 5. Conditions and their counterexamples

`hT`, `hF`, `hS`, `hh`, `hr`, `hL`, `h0` and `hq` of `Triangle.line`, and that `i`, `j`, `k` (and `u`, `v`, `t`) are three different corners, say what the numbers are, so they are not in the table. `Triangle.three_sides` and `Triangle.line` have no other condition.

| Condition | Without it | Theorem |
| --------- | ---------- | ------- |
| `hi`, `hj`, `h0` and `hπ` in `Triangle.two_sides` | for every choice of two sides and an angle that breaks one of them, the formulas give numbers, and no triangle has them | `Triangle.two_sides_needed` |
| `hi`, `hu`, `hv` and `hπ` in `Triangle.two_angles` | the same | `Triangle.two_angles_needed` |
| `hy` in `Triangle.ambiguous` and `Triangle.how_many` | for `x = 1`, `y = 0` and the angle π / 3, the list has an entry and the table says 1, and there is no triangle | `Triangle.ambiguous_needed` |
| `h0` in both | for `x = 1`, `y = 2` and the angle 0, the list has two entries and the table says 2, and there is no triangle | `Triangle.ambiguous_needed` |
| `hπ` in both | for `x = 2`, `y = 1` and the angle π, the list has an entry and the table says 1, and there is no triangle | `Triangle.ambiguous_needed` |

`Triangle.ambiguous` and `Triangle.how_many` do not ask for a positive `x`. The program refuses an `x` that is not positive before it comes here.

The side theorems have conditions too, such as `0 < r` in `Triangle.direction`, the two bounds on `r` in `Triangle.school_rule`, or `h ≤ x` in `Triangle.roots`. They say which numbers a step is about. They have no counterexample, and whether each is needed was not examined.

The conditions can hold together: `Triangle.three_four_five`, `Triangle.river` and `Triangle.six_eight` are triangles that exist, for three sides, two angles and a side, and two sides with an angle not between them. `Triangle.drawn` gives one for every two positive sides and every angle between 0 and π.

### 6. Why it works

All four cases follow one pattern. First, in every triangle the laws of sines and cosines give the program's formulas. Second, there is a triangle with the given parts. By the first step its other parts are what the formulas give. So numbers that come from the formulas are the parts of a triangle.

Kahan's formula: the tangent of half an angle, squared, is `(1 - cos) / (1 + cos)`. With the law of cosines this becomes a fraction of sums and differences of the sides, and Kahan's brackets only change the order of the calculation.

The case with two answers: drop a perpendicular onto the unknown side `z`. Its length is `h = y sin θ`, and the law of cosines becomes `(z - y cos θ)² = x² - h²`. Below the height there is no solution, at the height one, and above it two. Only solutions above 0 are sides. The product of the two solutions is `y² - x²`. For an angle from π / 2 `y cos θ` is not above 0, so at most the larger solution is left. For an angle below π / 2 and `x ≥ y` the product is not above 0, so the smaller solution is not above 0 either, and the larger one is the only side. For `h < x < y` the product is above 0 and so are both solutions. The program writes the smaller one as `y² - x²` divided by the larger one.

The line: after `n` passes the loop has made `n` steps in the longer direction, and the running error is a fixed expression in the two numbers of steps. The two tests keep the distance from the true line at half a dot or less. At the end of the longer direction this leaves only the end itself.

### 7. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove triangle <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-triangle/skeleton.lean.txt) (sha256 `9b51c238dc84e63c602badc677fb580d6f26167ba52c0e4661d71eedcf3e572b`) as `triangle/Triangle/Basic.lean`: the imports, all 38 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. Each gets up to three runs of `opus`, with at most four attempts a run.
3. A theorem that is still open after three runs stops the campaign, with a report to the operator. Then helper statements go in above it, and each helper and the theorem get up to three runs again. The README names the helpers.

The draft has 1,384 lines and no helper statements. These are its longest proofs, in lines of the body:

| Theorem | Body |
| ------- | ---- |
| `Triangle.two_angles` | 56 |
| `Triangle.third_side_sharp` | 54 |
| `Triangle.ambiguous` | 53 |
| `Triangle.drawn` | 49 |
| `Triangle.how_many` | 48 |
| `Triangle.fits` | 42 |
| `Triangle.two_sides` | 41 |
| `Triangle.third_side_wide` | 33 |
| `Triangle.line_end` | 31 |
| `Triangle.laws` | 30 |
| `Triangle.six_eight` | 30 |

All others take 29 lines or less. The longest proof that the worker closed for `perfect-numbers` has 327 lines.

A reviewer proved eleven theorems from the skeleton alone, without a helper, among them the six that were thought to be the hardest. In lines: `Triangle.area` 8, `Triangle.half_angle` 22, `Triangle.with_angles` 29, `Triangle.laws` 32, `Triangle.line_steps` 32, `Triangle.third_side_sharp` 51, `Triangle.fits` 52, `Triangle.how_many` 53, `Triangle.two_angles` 63, `Triangle.drawn` 69 and `Triangle.ambiguous` 75.

`Triangle.third_side_sharp` has four cases, with a list of none, one or two entries. In the design it was one theorem with the case of the wide angles, 83 lines and six cases. Now `Triangle.third_side_wide` and `Triangle.third_side_sharp` stand above `Triangle.third_side`, which joins them in 4 lines. `Triangle.area` is short, but it needs lemmas that are rarely used: `Affine.Simplex.volume_eq_volume_real_closedInterior` with `Complex.finrank_real_complex`, and `Affine.Simplex.convexHull_eq_closedInterior`. With `Affine.Triangle.volume_eq_mul_sin` they give it in 8 lines. Its docstring names all four.

No proof has a heavy calculation in the kernel. The worker checks the whole file in each attempt, with a limit of 300 seconds. On `claude`, `make build` took 7 seconds for the library's two modules, and `make check-proofs` 96 seconds with everything it does.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-triangle/draft.lean.txt) (sha256 `3f2f95ad41050bf7c2106f7449a66d4192c55eaadc25c1d8e9eb9daf66298912`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-triangle/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

### 8. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the citation ban, the README, the workflow. The operator's review of the challenge and of the ban is the sign-off.
2. **PR2:** the audit family `audits/triangle/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already, about the `math` repo's `triangle/` as of its commit `3f301890`, the last one that changes `triangle/` on `origin/master` at `e51070c3`:

- [check.py.txt](2027-01-01-triangle/check.py.txt) compares the formulas of the statements with the real program. `python3 check.py.txt <math checkout>` takes about 4 seconds, and [check-output.txt](2027-01-01-triangle/check-output.txt) is its output, with `failures: 0`. It counts each comparison where it is made and fails when a count is not the expected one. All comparisons are asserts, so it refuses to run under `python3 -O`.
  - **Triangles.** 1,500 random triangles are measured from their three points, without the formulas. The program, given three parts in every naming, gives the same triangle: 1,500 times from three sides, 9,000 times from two sides and the angle between them, 27,000 times from two angles and a side, and 8,889 times with the angle not between the sides (of 9,000: the check leaves out cases within 0.001 of a right angle, of `x = h` or of `x = y`, where rounding decides; separate runs cover most of them), where it found two triangles in 4,391 of them. Each of the 13,280 entries of the lists is compared with the third side, the angles and the area that the program gives.
  - **Refusals and the table.** For 20,000 random triples of sides the program refuses exactly where the test of `Triangle.three_sides` does, 9,900 times. For 20,000 random pairs of sides with an angle the program, the list and the table give the same number of triangles, and every row of the table with a free choice occurs.
  - **The height.** In 399 cases with 30 degrees and `x = y / 2` the program gives the one triangle with a right angle. Without the tolerance, rounded numbers miss it each time.
  - **The side theorems on the program.** 2,000 cases each of `Triangle.near_tangent` and `Triangle.closed_angles`, 500 of `Triangle.scale`, 3,000 drawings for `Triangle.frame` and `Triangle.fits`. The README's examples and the three refusals of the reference page come out as stated.
  - **Lines.** For all 841 lines to an end at most 14 away in each direction, `_bresenham` returns the dots of the sequence in `Triangle.line`, and they have every property that the theorem names.
  - **Wrong formulas.** Seven wrong variants are caught, among them a lost second answer, a wrong first error of the line, and the area with the sine of the wrong angle.
  - **Changes to the program.** By hand, eight changes were made to `triangle.py`. The check failed for six, among them a lost second answer, `<` for `<=` in two tests, and no tolerance. With a wrong first error the line never ended, and the run was killed. One change passed, and rightly: `mu` written as in section 4, which is the same in exact numbers. With each of twelve loops of the check emptied, one at a time, it failed too.
- A separate run on 300,000 extreme inputs never reached the program's own error for "a bug in the solver". It is not part of `check.py.txt`.
- In a scratch clone, the draft as the library and the six statements as the challenge pass `make fidelity` (141 seconds), `make build` and `make check-proofs`, with the three banned constants in `forbidden.json`. `make check-proofs` follows every proof to everything it rests on, so no proof of the draft reaches a banned constant. To see that the check works here, `Affine.Triangle.volume_eq_mul_sin` was banned too for one run. The check then failed and named the theorems that reach it. No proof uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
- Three other checkers of proofs, which the audit uses, accept the compiled draft. lean4lean (revision `23fd0341`, the audit's check C10) took 14 seconds for the library's 116 declarations. nanoda took 10 seconds and con-ron 18 seconds for the six headlines with everything that they rest on. The audit's limit is 3,600 seconds for a module.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models. An agent runs `make fidelity` outside `agent-box`, with the guard's stated reason, because its `bwrap` cannot run inside another one.

Two findings in `math` came out of this work and are with the session that works there: `triangle/REFERENCE.md` says that a part given beyond three is never rejected, and `-a 3 -b 4 -c 5 -A 200` is; and on the smallest canvas one label can be written over another.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Triangle` with `srcDir = "triangle"` and `globs = ["Triangle.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `TriangleChallenge` with `srcDir = "triangle/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `triangle/challenge/TriangleChallenge.lean` declares exactly the six theorems `Triangle.three_sides`, `Triangle.two_sides`, `Triangle.two_angles`, `Triangle.ambiguous`, `Triangle.how_many` and `Triangle.line` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-triangle/skeleton.lean.txt`, and `triangle/comparator.json` lists those six in `theorem_names`.
- **R3.** `[PR1]` `triangle/forbidden.json` bans exactly `EuclideanGeometry.mul_sin_eq_sqrt_mul_sub_mul_sub_mul_sub`, `Affine.Triangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub` and `Affine.Triangle.volume_sq_eq_mul_sub_mul_sub_mul_sub`, each with the declaring module `Mathlib.Geometry.Euclidean.Volume.Triangle`.
- **R4.** `[PR1]` The library `Triangle` proves the six theorems `Triangle.three_sides`, `Triangle.two_sides`, `Triangle.two_angles`, `Triangle.ambiguous`, `Triangle.how_many` and `Triangle.line`, with the statements copied verbatim from the challenge.
- **R5.** `[PR1]` The library `Triangle` proves the three counterexamples `Triangle.two_sides_needed`, `Triangle.two_angles_needed` and `Triangle.ambiguous_needed` with the statements they have in `docs/superpowers/specs/2027-01-01-triangle/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `Triangle` proves the 29 side theorems `Triangle.area`, `Triangle.laws`, `Triangle.drawn`, `Triangle.same`, `Triangle.direction`, `Triangle.opposite_angle`, `Triangle.half_angle`, `Triangle.inequality`, `Triangle.from_sides`, `Triangle.heron`, `Triangle.with_angles`, `Triangle.height`, `Triangle.roots`, `Triangle.third_side_wide`, `Triangle.third_side_sharp`, `Triangle.third_side`, `Triangle.school_rule`, `Triangle.scale`, `Triangle.angles_alone`, `Triangle.closed_angles`, `Triangle.near_tangent`, `Triangle.frame`, `Triangle.fits`, `Triangle.line_steps`, `Triangle.line_end`, `Triangle.three_four_five`, `Triangle.river`, `Triangle.six_eight` and `Triangle.no_triangle` with the statements they have in `docs/superpowers/specs/2027-01-01-triangle/skeleton.lean.txt`.
- **R7.** `[PR1]` `triangle/README.md` follows the project README standard, links the `math` repo's `triangle` project, says before its list of what is not covered that the theorems about triangles are about exact numbers and that the accuracy for which the program uses Kahan's formulas is Kahan's result and not proved here, says that the program's tolerance and its correction of the angles are not in `Triangle.ambiguous` but in the side theorems `Triangle.near_tangent` and `Triangle.closed_angles`, says that the list of dots and ties on the line, degrees, more than three given parts, the refusals of numbers that are too large, too small or too far apart, the perimeter, the characters and labels of the drawing, the SVG file, the messages and the program's code are not covered, names the three banned constants, says that Mathlib has none of the six, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R8.** `[PR1]` `triangle/CLAUDE.md` says that a proof body gets into the project only through `worker_client.py prove triangle <theorem> --engine opus --apply`, and names what is banned.
- **R9.** `[PR1]` The root README's `## Proofs` table lists `triangle`, `.github/workflows/triangle.yml` is the output of `scripts/render_project_files.py --write`, and the number of projects that `tests/test_check_project_readmes.py` expects for this repo is one higher than before PR1.
- **R10.** `[PR1]` `docs/superpowers/specs/2027-01-01-triangle/` holds for every `prove` run on `triangle` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements.
- **R11.** `[PR1]` `triangle/Triangle/Basic.lean` and the challenge import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and a command in `docs/superpowers/specs/2027-01-01-triangle/` shows it and that the challenge's six entries equal those of `skeleton.lean.txt`.
- **R12.** `[PR1]` `docs/superpowers/specs/2027-01-01-triangle/` holds the check of the statements against the real program: `check.py.txt`, which reads the program at commit `3f301890` of the `math` repo, and `check-output.txt`, the output of `python3 check.py.txt <math checkout>`, which ends with `failures: 0`.
- **R13.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `triangle`.
- **R14.** `[PR2]` `audits/triangle/` holds the audit inputs of the family `triangle` and its `site.json`, which says who wrote the proofs, that the theorems about triangles are about exact numbers, and that the accuracy of the formulas is not proved, and the root README's `## Audits` table lists it.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `triangle` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem claims that the program's rounded numbers are accurate, that Kahan's formulas are more accurate than others, that the tolerance finds the triangle for the given side, that the program accepts every triangle whatever the size of its numbers, what the perimeter is, which dot the line takes at a tie, or anything about the program's code.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.

## Multi-Lens Review

Reviewed at commit: `db28d273` (the first draft, with 38 statements)

### Goal-Fit

Finding: no headline is false, and all six match the program. (1) `Triangle.how_many` counted with `Set.ncard`, which is 0 for an infinite set too, so "= 0" did not say "none". (2) The docstring of `Triangle.near_tangent` and section 3 left out conditions: the program gives its one answer with a right angle only for an angle below 90 degrees and an `x` shorter than `y`. And "the program refuses only where there is none" was false, because it also refuses sides that are too large, too small or too far apart. (3) The perimeter, which the program prints, was covered by no theorem and not named as a gap.
Assumption: none that is uncertain in the statements.
Changes: (1) the theorem counts with `Set.encard`, which is infinite for an infinite set, and section 2 says so; (2) both conditions are in the docstring and in section 3, section 3 speaks of the formulas and their tests, and section 4, R7, N1 and the project README name the refusals; (3) section 4, R7, N1 and the project README name the perimeter.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Ergonomics

Finding: the reviewer proved eleven theorems from the skeleton alone, without a helper, in 8 to 75 lines: `Triangle.area`, `Triangle.third_side_sharp`, `Triangle.ambiguous`, `Triangle.two_angles`, `Triangle.drawn`, `Triangle.how_many`, `Triangle.half_angle`, `Triangle.fits`, `Triangle.line_steps`, `Triangle.with_angles` and `Triangle.laws`. (1) The docstring of `Triangle.area` and section 7 named a lemma that is not the best one. (2) Section 6 did not say why there is one answer for an angle below 90 degrees and `x ≥ y`. Section 3 spoke of the README's table without showing it, and did not say that places in the plane are not counted. Section 2 did not say that `r` in `F p q r` is the side opposite the angle.
Assumption: a proof of 50 to 75 lines fits into one reply of 32,000 tokens, reasoning included. The worker has since closed proofs of up to 327 lines within that limit (`PerfectNumbers.game`).
Changes: (1) the docstring and section 7 name `Affine.Simplex.volume_eq_volume_real_closedInterior`, `Complex.finrank_real_complex`, `Affine.Triangle.volume_eq_mul_sin` and `Affine.Simplex.convexHull_eq_closedInterior`, and the draft has the reviewer's proof; (2) sections 2, 3 and 6 say all of this, and so do the docstrings of `Triangle.how_many` and `Triangle.half_angle` for their part.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Risk

Finding: no headline is false. (1) As (1) of Goal-Fit, with a compiled repair. (2) As the docstring in (2) of Goal-Fit. (3) Two inner loops of `check.py.txt` had no count, and it passed with either of them emptied: the only comparison of the entries of `Triangle.ambiguous`, and that of the calculated sides in `Triangle.two_angles`. Under `python3 -O` it would compare nothing.
Assumption: that the worker can close all statements. The Ergonomics reviewer then proved the six hardest and five more.
Changes: (1) and (2) as above; (3) both loops and the README's examples are counted, the check was run with twelve loops emptied, one at a time, and failed each time, and it refuses to run under `-O`.
Disposition: Addressed (operator, 2027-01-01: "Yes", approving the spec as revised)
### Adversarial Spec Review (comparison/judge designs only)

N/A: the spec has no comparison, evaluator or ambiguous acceptance criteria.

## External Review

### Round 1 (reviewed at `a1af18cfa0f90a276a113a1bdeaf8356bbb15874`)

Report: [round1.md](2027-01-01-triangle-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | the docstring of `Triangle.three_sides` speaks of the test and the formulas and names the refusals; only comments changed in skeleton and draft | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.2 | Fixed | the Problem section says "at most half a dot from the line" | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.3 | Fixed | section 1 names the words searched for | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |
| F1.4 | Fixed | Verification says which cases the check leaves out | unjudged | accepted (2027-01-01: "Yes", approving the spec as revised) |

Stopped: reviewer recommended stopping in round 1
