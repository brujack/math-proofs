import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-- Three sides given. The numbers `s`, `α` and `K` are the sides, the angles and the area of a triangle exactly
when the program's test does not refuse the sides, each angle is what the function `_kahan_angle` gives (here
`F`), and `K` is what `_kahan_area` gives. So the test and the formulas give a triangle
whenever there is one, and the right one. The program also refuses sides that are too large, too small or too
far apart for its numbers; that is not part of this statement. -/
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
      K = 1 / 4 * √((s i + (s j + s k)) * (s k - (s i - s j)) * (s k + (s i - s j)) * (s i + (s j - s k))) := sorry

/-- Two sides and the angle between them given. Let `s i` and `s j` be positive and `α k` between 0 and π. Then
`s`, `α` and `K` belong to a triangle exactly when the third side, the two other angles and the area are what
the program calculates: the side with `hypot` (written out here as a square root), the angles with `atan2` and
the area as half a product. -/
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
      K = 1 / 2 * s i * s j * Real.sin (α k) := sorry

/-- Two angles `α u` and `α v` and one side `s i` given, where the side may lie opposite any of the three
angles. The side and the two angles are positive, and the two angles sum to less than π. The program takes the
sine of the third angle from the smaller of `α u + α v` and `π - (α u + α v)`; `S` holds the three sines. The
numbers belong to a triangle exactly when the third angle, the two other sides and the area are what the program
calculates. In the area `j` and `k` may be the two other corners in either order. -/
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
      K = 1 / 2 * s i * s j * S k := sorry

/-- Two sides and an angle that is not between them: `x` opposite the angle `θ`, and `y`. Here `y` is positive
and `θ` lies between 0 and π. `L` is the list of the function `_ssa_third_sides` without its tolerance for
rounding. Its third sides come with the longer one first, never the same one twice. Numbers with these three
parts belong to a triangle exactly when one entry of the list gives the third side, the two other angles and the
area in the way the program calculates them, before its function `_close_angles`. -/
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
          K = 1 / 2 * y * p.1 * Real.sin θ) := sorry

/-- The table of Theorem 8 in the README: how many triangles have the side `x` opposite the angle `θ`, and the
other side `y`, for a positive `y` and a `θ` between 0 and π. Each triangle is counted once, by its sides,
angles and area, and not by its place in the plane. A set without end would count as infinite, so 0 means that
there is none. An angle of π / 2 or more allows none when `x ≤ y` and one otherwise. A smaller angle allows one
when `y ≤ x`; when `x` is shorter than `y` it allows none below the height `y sin θ`, one at the height and two
above it. -/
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
      else 2 := sorry

/-- The function `_bresenham`, which draws each edge with whole numbers only. `q n` holds the column, the row
and the running error after `n` passes of its loop, and the function returns the dots `q 0`, `q 1` and so on up
to the first that is the end `(x1, y1)`. That happens after exactly as many passes as the longer of the two
distances, so the loop ends. Up to then the dot after `n` passes is `n` away from the start in the longer
direction, lies between the two ends across and down, and is at most half a dot away from the true line,
measured in the shorter direction. (When the line passes midway between two dots, the theorem allows either.) -/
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
        2 * |((q n).1 - x0) * (y1 - y0) - ((q n).2.1 - y0) * (x1 - x0)| ≤ max |x1 - x0| |y1 - y0|) := sorry
