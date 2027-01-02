module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solving a triangle

What the program `triangle.py` calculates from three parts of a triangle, and that it is right when nothing is
rounded.

The corners are numbered 0, 1 and 2. `s i` is the side opposite corner `i`, and `α i` is the angle at it, so the
program's a, b, c and A, B, C are `s 0`, `s 1`, `s 2` and `α 0`, `α 1`, `α 2`. `T s α K` says that there are three
points in the plane, not on one line, with these sides, these angles and the area `K`. Where a theorem speaks of
corners `i`, `j`, `k`, they are the three corners in any order.
-/

public section

/-- For three corners that are not on one line, the area of the filled triangle in the plane is half of two
sides times the sine of the angle between them. Here `i`, `j`, `k` are the three corners in any order, and the
angle is the one at `k`. A hint for the proof: `Affine.Triangle.volume_eq_mul_sin` has this formula for
Mathlib's own area of a triangle, and `Affine.Simplex.volume_eq_volume_real_closedInterior` with
`Complex.finrank_real_complex` says that this is the area as a measure.
`Affine.Simplex.convexHull_eq_closedInterior` joins the two ways to write the filled triangle. -/
theorem Triangle.area (P : Fin 3 → ℂ) (hP : AffineIndependent ℝ P) (i j k : Fin 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    MeasureTheory.volume.real (convexHull ℝ (Set.range P)) =
      1 / 2 * dist (P k) (P i) * dist (P j) (P k) * Real.sin (EuclideanGeometry.angle (P i) (P k) (P j)) := by
  have hc := Affine.Simplex.convexHull_eq_closedInterior (⟨P, hP⟩ : Affine.Triangle ℝ ℂ)
  have hv := Affine.Simplex.volume_eq_volume_real_closedInterior
    Complex.finrank_real_complex (⟨P, hP⟩ : Affine.Triangle ℝ ℂ)
  have he := Affine.Triangle.volume_eq_mul_sin (⟨P, hP⟩ : Affine.Triangle ℝ ℂ)
    hki.symm hij hjk.symm
  rw [dist_comm (P k) (P i), dist_comm (P j) (P k), one_div]
  exact (congrArg (fun S : Set ℂ => MeasureTheory.volume.real S) hc).trans (hv.symm.trans he)

/-- What the school says about every triangle: the sides are positive, the angles lie between 0 and π and sum to
π, the law of cosines, the law of sines, and the area from two sides and the angle between them. The sum is the
last check of the program, which therefore never fails in exact arithmetic. -/
theorem Triangle.laws (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α : Fin 3 → ℝ) (K : ℝ) (h : T s α K) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    0 < s i ∧ 0 < α i ∧ α i < Real.pi ∧ α i + α j + α k = Real.pi ∧
      s i ^ 2 = s j ^ 2 + s k ^ 2 - 2 * s j * s k * Real.cos (α i) ∧
      s i * Real.sin (α j) = s j * Real.sin (α i) ∧
      K = 1 / 2 * s i * s j * Real.sin (α k) := by
  obtain ⟨P, hP, hs, hK⟩ := (hT s α K).1 h
  obtain ⟨si, ai⟩ := hs i j k hij hjk hki
  obtain ⟨sj, aj⟩ := hs j k i hjk hki hij
  obtain ⟨sk, ak⟩ := hs k i j hki hij hjk
  have nij : P i ≠ P j := hP.injective.ne hij
  have njk : P j ≠ P k := hP.injective.ne hjk
  have pi0 : 0 < s i := by
    rw [si]
    exact dist_pos.2 njk
  have pk0 : 0 < s k := by
    rw [sk]
    exact dist_pos.2 nij
  have A1 := Triangle.area P hP i j k hij hjk hki
  rw [← hK, ← ak, ← sj, ← si] at A1
  have A2 := Triangle.area P hP j k i hjk hki hij
  rw [← hK, ← ai, ← sk, ← sj] at A2
  have A3 := Triangle.area P hP k i j hki hij hjk
  rw [← hK, ← aj, ← si, ← sk] at A3
  have hnc : ¬ Collinear ℝ ({P j, P i, P k} : Set ℂ) := by
    intro hc
    refine (affineIndependent_iff_not_collinear.1 hP) (hc.subset ?_)
    rintro _ ⟨l, rfl⟩
    have h1 : (i : ℕ) ≠ (j : ℕ) := fun e => hij (Fin.ext e)
    have h2 : (j : ℕ) ≠ (k : ℕ) := fun e => hjk (Fin.ext e)
    have h3 : (k : ℕ) ≠ (i : ℕ) := fun e => hki (Fin.ext e)
    have hl : (l : ℕ) = (j : ℕ) ∨ (l : ℕ) = (i : ℕ) ∨ (l : ℕ) = (k : ℕ) := by
      have b1 := i.isLt
      have b2 := j.isLt
      have b3 := k.isLt
      have b4 := l.isLt
      omega
    rcases hl with e | e | e
    · have e' : l = j := Fin.ext e
      rw [e']
      simp
    · have e' : l = i := Fin.ext e
      rw [e']
      simp
    · have e' : l = k := Fin.ext e
      rw [e']
      simp
  have a0 : 0 < α i := by
    rw [ai]
    exact lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _)
      (fun e => hnc (EuclideanGeometry.collinear_of_angle_eq_zero e.symm))
  have aπ : α i < Real.pi := by
    rw [ai]
    exact lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _)
      (fun e => hnc (EuclideanGeometry.collinear_of_angle_eq_pi e))
  have hsum : EuclideanGeometry.angle (P j) (P i) (P k) + EuclideanGeometry.angle (P i) (P k) (P j)
      + EuclideanGeometry.angle (P k) (P j) (P i) = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (P k) nij
  rw [← ai, ← aj, ← ak] at hsum
  have hcos : dist (P j) (P k) * dist (P j) (P k) =
      dist (P j) (P i) * dist (P j) (P i) + dist (P k) (P i) * dist (P k) (P i)
        - 2 * dist (P j) (P i) * dist (P k) (P i) *
          Real.cos (EuclideanGeometry.angle (P j) (P i) (P k)) :=
    EuclideanGeometry.law_cos (P j) (P i) (P k)
  rw [dist_comm (P j) (P i), ← si, ← sj, ← sk, ← ai] at hcos
  refine ⟨pi0, a0, aπ, by linarith, by linear_combination hcos, ?_, by linear_combination A1⟩
  exact mul_left_cancel₀ pk0.ne' (by linear_combination 2 * A2 - 2 * A3)

/-- For two lengths and an angle between 0 and π there is a triangle with these two sides and this angle between
them. -/
theorem Triangle.drawn (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (x y θ : ℝ) (hx : 0 < x) (hy : 0 < y) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    ∃ s α K, T s α K ∧ s i = x ∧ s j = y ∧ α k = θ := by
  have key : ∀ a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
      (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by
    decide
  obtain ⟨P, hPi, hPj, hPk⟩ : ∃ P : Fin 3 → ℂ, P i = (y : ℂ) ∧
      P j = (⟨x * Real.cos θ, x * Real.sin θ⟩ : ℂ) ∧ P k = 0 :=
    ⟨fun l => if l = k then 0 else if l = i then (y : ℂ)
      else (⟨x * Real.cos θ, x * Real.sin θ⟩ : ℂ),
      by simp [hki.symm], by simp [hjk, hij.symm], by simp⟩
  have ri : (P i).re = y := by
    rw [hPi]
    exact Complex.ofReal_re y
  have ii : (P i).im = 0 := by
    rw [hPi]
    exact Complex.ofReal_im y
  have rj : (P j).re = x * Real.cos θ := by rw [hPj]
  have ij : (P j).im = x * Real.sin θ := by rw [hPj]
  have rk : (P k).re = 0 := by
    rw [hPk]
    exact Complex.zero_re
  have ik : (P k).im = 0 := by
    rw [hPk]
    exact Complex.zero_im
  have hdi : dist (P j) (P k) = x := by
    rw [Complex.dist_eq_re_im, rj, ij, rk, ik,
      show (x * Real.cos θ - 0) ^ 2 + (x * Real.sin θ - 0) ^ 2 = x ^ 2 by
        linear_combination x ^ 2 * Real.sin_sq_add_cos_sq θ,
      Real.sqrt_sq hx.le]
  have hdj : dist (P i) (P k) = y := by
    rw [Complex.dist_eq_re_im, ri, ii, rk, ik,
      show (y - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 = y ^ 2 by ring,
      Real.sqrt_sq hy.le]
  have hdij : dist (P i) (P j) * dist (P i) (P j) =
      (y - x * Real.cos θ) ^ 2 + (x * Real.sin θ) ^ 2 := by
    rw [Complex.dist_eq_re_im,
      Real.mul_self_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), ri, ii, rj, ij]
    ring
  have hl : dist (P i) (P j) * dist (P i) (P j) =
      dist (P i) (P k) * dist (P i) (P k) + dist (P j) (P k) * dist (P j) (P k)
        - 2 * dist (P i) (P k) * dist (P j) (P k) *
          Real.cos (EuclideanGeometry.angle (P i) (P k) (P j)) :=
    EuclideanGeometry.law_cos (P i) (P k) (P j)
  rw [hdij, hdj, hdi] at hl
  have hne : 2 * y * x ≠ 0 := by positivity
  have hcos : Real.cos (EuclideanGeometry.angle (P i) (P k) (P j)) = Real.cos θ :=
    mul_left_cancel₀ hne
      (by linear_combination hl - x ^ 2 * Real.sin_sq_add_cos_sq θ)
  have hA : EuclideanGeometry.angle (P i) (P k) (P j) = θ :=
    Real.injOn_cos
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨h0.le, hπ.le⟩ hcos
  have hP : AffineIndependent ℝ P := by
    rw [affineIndependent_iff_not_collinear]
    intro hc
    have hc' : Collinear ℝ ({P i, P k, P j} : Set ℂ) := by
      refine hc.subset ?_
      rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    rcases EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.1 hc'
      with e | e | e | e
    · rw [e, dist_self] at hdj
      linarith
    · rw [e, dist_self] at hdi
      linarith
    · rw [hA] at e
      linarith
    · rw [hA] at e
      linarith
  have H : ∀ a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
      dist (P (a + 1)) (P (a + 2)) = dist (P b) (P c) ∧
      EuclideanGeometry.angle (P (a + 1)) (P a) (P (a + 2)) =
        EuclideanGeometry.angle (P b) (P a) (P c) := by
    intro a b c h1 h2 h3
    rcases key a b c h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨dist_comm _ _, EuclideanGeometry.angle_comm _ _ _⟩
  refine ⟨fun l => dist (P (l + 1)) (P (l + 2)),
    fun l => EuclideanGeometry.angle (P (l + 1)) (P l) (P (l + 2)),
    MeasureTheory.volume.real (convexHull ℝ (Set.range P)),
    (hT _ _ _).2 ⟨P, hP, H, rfl⟩, ?_, ?_, ?_⟩
  · exact (H i j k hij hjk hki).1.trans hdi
  · exact (H j k i hjk hki hij).1.trans ((dist_comm _ _).trans hdj)
  · exact (H k i j hki hij hjk).2.trans hA

/-- There is only one: two triangles that agree in two sides and the angle between them agree in every side,
every angle and the area. -/
theorem Triangle.same (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α s' α' : Fin 3 → ℝ) (K K' : ℝ) (h : T s α K) (h' : T s' α' K') (i j k : Fin 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (h1 : s i = s' i) (h2 : s j = s' j) (h3 : α k = α' k) :
    s = s' ∧ α = α' ∧ K = K' := by
  have key : ∀ a b c l : Fin 3, a ≠ b → b ≠ c → c ≠ a → l = a ∨ l = b ∨ l = c := by
    decide
  obtain ⟨pi0, ai0, aiπ, -, ci, -, hK⟩ := Triangle.laws T hT s α K h i j k hij hjk hki
  obtain ⟨pj0, aj0, ajπ, -, cj, -, -⟩ := Triangle.laws T hT s α K h j k i hjk hki hij
  obtain ⟨pk0, -, -, -, ck, -, -⟩ := Triangle.laws T hT s α K h k i j hki hij hjk
  obtain ⟨pi0', ai0', aiπ', -, ci', -, hK'⟩ :=
    Triangle.laws T hT s' α' K' h' i j k hij hjk hki
  obtain ⟨pj0', aj0', ajπ', -, cj', -, -⟩ :=
    Triangle.laws T hT s' α' K' h' j k i hjk hki hij
  obtain ⟨pk0', -, -, -, ck', -, -⟩ :=
    Triangle.laws T hT s' α' K' h' k i j hki hij hjk
  rw [← h1, ← h2, ← h3] at ck'
  rw [← h1, ← h2, ← h3] at hK'
  have hsq : s k ^ 2 = s' k ^ 2 := ck.trans ck'.symm
  have hk : s k = s' k :=
    mul_left_cancel₀ (add_pos pk0 pk0').ne' (by linear_combination hsq)
  rw [← h1, ← h2, ← hk] at ci'
  rw [← h1, ← h2, ← hk] at cj'
  have ni : 2 * s j * s k ≠ 0 := by positivity
  have nj : 2 * s k * s i ≠ 0 := by positivity
  have ei : Real.cos (α i) = Real.cos (α' i) :=
    mul_left_cancel₀ ni (by linear_combination ci - ci')
  have ej : Real.cos (α j) = Real.cos (α' j) :=
    mul_left_cancel₀ nj (by linear_combination cj - cj')
  have hi : α i = α' i :=
    Real.injOn_cos ⟨ai0.le, aiπ.le⟩ ⟨ai0'.le, aiπ'.le⟩ ei
  have hj : α j = α' j :=
    Real.injOn_cos ⟨aj0.le, ajπ.le⟩ ⟨aj0'.le, ajπ'.le⟩ ej
  refine ⟨funext fun l => ?_, funext fun l => ?_, hK.trans hK'.symm⟩
  · rcases key i j k l hij hjk hki with e | e | e
    · rw [e]
      exact h1
    · rw [e]
      exact h2
    · rw [e]
      exact hk
  · rcases key i j k l hij hjk hki with e | e | e
    · rw [e]
      exact hi
    · rw [e]
      exact hj
    · rw [e]
      exact h3

/-- For a positive `r` and an angle `θ` between 0 and π, the direction of the point `(r cos θ, r sin θ)` is `θ`.
`Complex.arg ⟨x, y⟩` is what the program calls `atan2(y, x)`. -/
theorem Triangle.direction (r θ : ℝ) (hr : 0 < r) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    Complex.arg ⟨r * Real.cos θ, r * Real.sin θ⟩ = θ := by
  have e : (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) =
      (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    rw [Complex.mk_eq_add_mul_I]
    push_cast
    ring
  have hm : -Real.pi < θ := by linarith [Real.pi_pos]
  rw [e]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hm, hπ.le⟩

/-- Theorem 6 of the README: the angle opposite the side `s i`, from `s i`, `s j` and the angle between them. -/
theorem Triangle.opposite_angle (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α : Fin 3 → ℝ) (K : ℝ) (h : T s α K) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    α i = Complex.arg ⟨s j - s i * Real.cos (α k), s i * Real.sin (α k)⟩ := by
  obtain ⟨-, ai0, aiπ, -, ci, -, -⟩ := Triangle.laws T hT s α K h i j k hij hjk hki
  obtain ⟨pj0, -, -, -, -, -, -⟩ := Triangle.laws T hT s α K h j k i hjk hki hij
  obtain ⟨pk0, -, -, -, ck, hsin, -⟩ := Triangle.laws T hT s α K h k i j hki hij hjk
  have e1 : s k * Real.cos (α i) = s j - s i * Real.cos (α k) :=
    mul_left_cancel₀ pj0.ne' (by linear_combination (1 / 2) * ci + (1 / 2) * ck)
  rw [← e1, ← hsin]
  exact (Triangle.direction (s k) (α i) pk0 ai0 aiπ).symm

/-- Kahan's form of the half-angle formula gives the angle `θ` opposite the side `r`, between the sides `p` and
`q`. Here `p` and `q` are positive, `θ` lies between 0 and π, and `r` fits the law of cosines. This is Theorem 4
of the README, with the brackets of the function `_kahan_angle`. -/
theorem Triangle.half_angle (p q r θ : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h0 : 0 < θ) (hπ : θ < Real.pi) (h : r ^ 2 = p ^ 2 + q ^ 2 - 2 * p * q * Real.cos θ) :
    2 * Real.arctan √(((max p q - min p q) + r) * (min (min p q) r - (max p q - max (min p q) r)) /
      ((max p q + (min p q + r)) * ((max p q - r) + min p q))) = θ := by
  have hsum := min_add_max (min p q) r
  have hpq := min_add_max p q
  have hmul := min_mul_max p q
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  have h2 := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h2
  have hpi := Real.pi_pos
  have hl : -(Real.pi / 2) < θ / 2 := by linarith
  have hu : θ / 2 < Real.pi / 2 := by linarith
  have hpos : 0 < θ / 2 := by linarith
  have htan : 0 < Real.tan (θ / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two hpos hu
  have hN : ((max p q - min p q) + r) * (min (min p q) r - (max p q - max (min p q) r)) =
      4 * p * q * Real.sin (θ / 2) ^ 2 := by
    linear_combination (max p q - min p q + r) * hsum + h
      - (max p q + min p q + p + q) * hpq + 4 * hmul - 2 * p * q * h2 - 4 * p * q * hsc
  have hD : (max p q + (min p q + r)) * ((max p q - r) + min p q) =
      4 * p * q * Real.cos (θ / 2) ^ 2 := by
    linear_combination (max p q + min p q + p + q) * hpq - h + 2 * p * q * h2
  have hne : 4 * p * q ≠ 0 := by positivity
  have hQ : 4 * p * q * Real.sin (θ / 2) ^ 2 / (4 * p * q * Real.cos (θ / 2) ^ 2) =
      Real.tan (θ / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    exact mul_div_mul_left _ _ hne
  rw [hN, hD, hQ, Real.sqrt_sq htan.le, Real.arctan_tan hl hu]
  ring

/-- In a triangle each side is shorter than the two others together. -/
theorem Triangle.inequality (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α : Fin 3 → ℝ) (K : ℝ) (h : T s α K) (i j k : Fin 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) : s i < s j + s k := by
  obtain ⟨-, a0, aπ, -, ci, -, -⟩ := Triangle.laws T hT s α K h i j k hij hjk hki
  have pj : 0 < s j := (Triangle.laws T hT s α K h j k i hjk hki hij).1
  have pk : 0 < s k := (Triangle.laws T hT s α K h k i j hki hij hjk).1
  have hc : -1 < Real.cos (α i) := by
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi a0.le (le_refl Real.pi) aπ
    rwa [Real.cos_pi] at h1
  have hc' : 0 < Real.cos (α i) + 1 := by linarith
  have m : 0 < s j * s k * (Real.cos (α i) + 1) := mul_pos (mul_pos pj pk) hc'
  by_contra hn
  have hle : s j + s k ≤ s i := not_lt.1 hn
  have h2 : (s j + s k) * (s j + s k) ≤ s i * s i :=
    mul_self_le_mul_self (add_pos pj pk).le hle
  nlinarith [m, h2, ci]

/-- Three numbers, each less than the sum of the two others, are the sides of a triangle. -/
theorem Triangle.from_sides (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s : Fin 3 → ℝ) (h : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → s i < s j + s k) :
    ∃ α K, T s α K := by
  have key : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have a := h 0 1 2 h01 h12 h20
  have b := h 1 2 0 h12 h20 h01
  have c := h 2 0 1 h20 h01 h12
  have p0 : 0 < s 0 := by linarith
  have p1 : 0 < s 1 := by linarith
  have p2 : 0 < s 2 := by linarith
  have hd : 0 < 2 * s 0 * s 1 := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (s 0 ^ 2 + s 1 ^ 2 - s 2 ^ 2) / (2 * s 0 * s 1) := ⟨_, rfl⟩
  have m : x * (2 * s 0 * s 1) = s 0 ^ 2 + s 1 ^ 2 - s 2 ^ 2 := (eq_div_iff hd.ne').1 hx
  have l1 : -1 < x := by
    rw [hx, lt_div_iff₀ hd]
    nlinarith [mul_pos (sub_pos.2 c) (add_pos (add_pos p0 p1) p2)]
  have l2 : x < 1 := by
    rw [hx, div_lt_iff₀ hd]
    nlinarith [mul_pos (sub_pos.2 a) (sub_pos.2 b)]
  have t0 : 0 < Real.arccos x := Real.arccos_pos.2 l2
  have tπ : Real.arccos x < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi x) (fun e => ?_)
    have h3 := Real.arccos_eq_pi.1 e
    linarith
  obtain ⟨s', α, K, hT', e0, e1, e2⟩ :=
    Triangle.drawn T hT 0 1 2 h01 h12 h20 (s 0) (s 1) (Real.arccos x) p0 p1 t0 tπ
  obtain ⟨q, -, -, -, l, -, -⟩ := Triangle.laws T hT s' α K hT' 2 0 1 h20 h01 h12
  rw [e0, e1, e2, Real.cos_arccos l1.le l2.le] at l
  have hsq : s' 2 ^ 2 = s 2 ^ 2 := by linear_combination l - m
  have e3 : s' 2 = s 2 :=
    mul_left_cancel₀ (add_pos q p2).ne' (by linear_combination hsq)
  have hs : s' = s := by
    funext n
    rcases key n with e | e | e
    · rw [e]
      exact e0
    · rw [e]
      exact e1
    · rw [e]
      exact e3
  rw [hs] at hT'
  exact ⟨α, K, hT'⟩

/-- The area from three sides in Kahan's form, as in the function `_kahan_area`. The program first sorts the
sides, the longest first. Without rounding every order gives the same number, so the theorem asks for none. -/
theorem Triangle.heron (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α : Fin 3 → ℝ) (K : ℝ) (h : T s α K) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    K = 1 / 4 * √((s i + (s j + s k)) * (s k - (s i - s j)) * (s k + (s i - s j)) * (s i + (s j - s k))) := by
  obtain ⟨pi0, -, -, -, -, -, hK⟩ := Triangle.laws T hT s α K h i j k hij hjk hki
  obtain ⟨pj0, -, -, -, -, -, -⟩ := Triangle.laws T hT s α K h j k i hjk hki hij
  obtain ⟨-, ak0, akπ, -, ck, -, -⟩ := Triangle.laws T hT s α K h k i j hki hij hjk
  have hs : 0 < Real.sin (α k) := Real.sin_pos_of_pos_of_lt_pi ak0 akπ
  have hm : 0 < s i * s j * Real.sin (α k) := mul_pos (mul_pos pi0 pj0) hs
  have hK0 : 0 ≤ 4 * K := by
    rw [hK]
    linarith
  have hsc := Real.sin_sq_add_cos_sq (α k)
  have e : (s i + (s j + s k)) * (s k - (s i - s j)) * (s k + (s i - s j)) *
      (s i + (s j - s k)) = (4 * K) ^ 2 := by
    rw [hK]
    linear_combination (2 * s i * s j * Real.cos (α k) + s i ^ 2 + s j ^ 2 - s k ^ 2) * ck
      - 4 * s i ^ 2 * s j ^ 2 * hsc
  rw [e, Real.sqrt_sq hK0]
  ring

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
      K = 1 / 4 * √((s i + (s j + s k)) * (s k - (s i - s j)) * (s k + (s i - s j)) * (s i + (s j - s k))) := by
  have key : ∀ c : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ b ≠ c ∧ c ≠ a := by decide
  have fwd : ∀ (α' : Fin 3 → ℝ) (K' : ℝ), T s α' K' → ∀ a b c : Fin 3,
      a ≠ b → b ≠ c → c ≠ a → α' c = F (s a) (s b) (s c) := by
    intro α' K' h a b c hab hbc hca
    obtain ⟨-, c0, cπ, -, lc, -, -⟩ := Triangle.laws T hT s α' K' h c a b hca hab hbc
    have pa := (Triangle.laws T hT s α' K' h a b c hab hbc hca).1
    have pb := (Triangle.laws T hT s α' K' h b c a hbc hca hab).1
    rw [hF]
    exact (Triangle.half_angle (s a) (s b) (s c) (α' c) pa pb c0 cπ lc).symm
  constructor
  · intro h
    exact ⟨fun a b c hab hbc hca =>
      ⟨not_le.2 (Triangle.inequality T hT s α K h c a b hca hab hbc),
        fwd α K h a b c hab hbc hca⟩,
      Triangle.heron T hT s α K h i j k hij hjk hki⟩
  · rintro ⟨h, hK⟩
    obtain ⟨α', K', h'⟩ := Triangle.from_sides T hT s
      (fun a b c hab hbc hca => not_le.1 (h b c a hbc hca hab).1)
    have hα : α' = α := by
      funext c
      obtain ⟨a, b, hab, hbc, hca⟩ := key c
      exact (fwd α' K' h' a b c hab hbc hca).trans (h a b c hab hbc hca).2.symm
    have hKK : K' = K :=
      (Triangle.heron T hT s α' K' h' i j k hij hjk hki).trans hK.symm
    rw [hα, hKK] at h'
    exact h'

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
      K = 1 / 2 * s i * s j * Real.sin (α k) := by
  have key : ∀ a b c l : Fin 3, a ≠ b → b ≠ c → c ≠ a → l = a ∨ l = b ∨ l = c := by
    decide
  have fwd : ∀ (t β : Fin 3 → ℝ) (M : ℝ), T t β M →
      t k = √((t i - t j) ^ 2 + (2 * √(t i * t j) * Real.sin (β k / 2)) ^ 2) ∧
      β i = Complex.arg ⟨(t j - t i) + 2 * t i * Real.sin (β k / 2) * Real.sin (β k / 2),
        t i * Real.sin (β k)⟩ ∧
      β j = Complex.arg ⟨(t i - t j) + 2 * t j * Real.sin (β k / 2) * Real.sin (β k / 2),
        t j * Real.sin (β k)⟩ ∧
      M = 1 / 2 * t i * t j * Real.sin (β k) := by
    intro t β M h
    obtain ⟨pi0, -, -, -, -, -, hM⟩ := Triangle.laws T hT t β M h i j k hij hjk hki
    obtain ⟨pj0, -, -, -, -, -, -⟩ := Triangle.laws T hT t β M h j k i hjk hki hij
    obtain ⟨pk0, -, -, -, ck, -, -⟩ := Triangle.laws T hT t β M h k i j hki hij hjk
    have hsc := Real.sin_sq_add_cos_sq (β k / 2)
    have h2 := Real.cos_two_mul (β k / 2)
    rw [show 2 * (β k / 2) = β k by ring] at h2
    have hh : Real.cos (β k) = 1 - 2 * Real.sin (β k / 2) ^ 2 := by
      linear_combination h2 + 2 * hsc
    have hq : √(t i * t j) ^ 2 = t i * t j := Real.sq_sqrt (mul_pos pi0 pj0).le
    have e : (t i - t j) ^ 2 + (2 * √(t i * t j) * Real.sin (β k / 2)) ^ 2 = t k ^ 2 := by
      linear_combination 4 * Real.sin (β k / 2) ^ 2 * hq - ck + 2 * t i * t j * hh
    have a1 : (t j - t i) + 2 * t i * Real.sin (β k / 2) * Real.sin (β k / 2) =
        t j - t i * Real.cos (β k) := by
      linear_combination t i * hh
    have a2 : (t i - t j) + 2 * t j * Real.sin (β k / 2) * Real.sin (β k / 2) =
        t i - t j * Real.cos (β k) := by
      linear_combination t j * hh
    refine ⟨?_, ?_, ?_, hM⟩
    · rw [e]
      exact (Real.sqrt_sq pk0.le).symm
    · rw [a1]
      exact Triangle.opposite_angle T hT t β M h i j k hij hjk hki
    · rw [a2]
      exact Triangle.opposite_angle T hT t β M h j i k hij.symm hki.symm hjk.symm
  constructor
  · intro h
    exact fwd s α K h
  · rintro ⟨hk, hai, haj, hK⟩
    obtain ⟨s', α', K', h', e1, e2, e3⟩ :=
      Triangle.drawn T hT i j k hij hjk hki (s i) (s j) (α k) hi hj h0 hπ
    obtain ⟨f1, f2, f3, f4⟩ := fwd s' α' K' h'
    rw [e1, e2, e3] at f1
    rw [e1, e2, e3] at f2
    rw [e1, e2, e3] at f3
    rw [e1, e2, e3] at f4
    have hs : s' = s := by
      funext l
      rcases key i j k l hij hjk hki with e | e | e
      · rw [e]
        exact e1
      · rw [e]
        exact e2
      · rw [e]
        exact f1.trans hk.symm
    have hα : α' = α := by
      funext l
      rcases key i j k l hij hjk hki with e | e | e
      · rw [e]
        exact f2.trans hai.symm
      · rw [e]
        exact f3.trans haj.symm
      · rw [e]
        exact e3
    have hKK : K' = K := f4.trans hK.symm
    rw [hs, hα, hKK] at h'
    exact h'

/-- For two positive angles with a sum below π and a positive number `r` there is a triangle with these angles
in which each side is `r` times the sine of the angle opposite it. -/
theorem Triangle.with_angles (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (u v t : Fin 3) (huv : u ≠ v) (hvt : v ≠ t) (htu : t ≠ u) (a b r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < Real.pi) (hr : 0 < r) :
    ∃ s α K, T s α K ∧ α u = a ∧ α v = b ∧ α t = Real.pi - (a + b) ∧
      ∀ l, s l = r * Real.sin (α l) := by
  have key : ∀ a b c l : Fin 3, a ≠ b → b ≠ c → c ≠ a → l = a ∨ l = b ∨ l = c := by
    decide
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hsab : 0 < Real.sin (a + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hab
  obtain ⟨s, α, K, h, e1, e2, e3⟩ :=
    Triangle.drawn T hT u v t huv hvt htu (r * Real.sin a) (r * Real.sin b)
      (Real.pi - (a + b)) (mul_pos hr hsa) (mul_pos hr hsb) (by linarith) (by linarith)
  have hb' : Real.sin b =
      Real.sin (a + b) * Real.cos a - Real.cos (a + b) * Real.sin a := by
    rw [← Real.sin_sub]
    congr 1
    ring
  have o := Triangle.opposite_angle T hT s α K h u v t huv hvt htu
  rw [e1, e2, e3, Real.sin_pi_sub, Real.cos_pi_sub] at o
  have q1 : r * Real.sin b - r * Real.sin a * -Real.cos (a + b) =
      r * Real.sin (a + b) * Real.cos a := by
    linear_combination r * hb'
  have q2 : r * Real.sin a * Real.sin (a + b) = r * Real.sin (a + b) * Real.sin a := by
    ring
  rw [q1, q2, Triangle.direction (r * Real.sin (a + b)) a (mul_pos hr hsab) ha
    (by linarith)] at o
  obtain ⟨-, -, -, hsum, -, hsin, -⟩ := Triangle.laws T hT s α K h t u v htu huv hvt
  have hv : α v = b := by linarith [hsum, o, e3]
  rw [o, e1] at hsin
  have ht : s t = r * Real.sin (α t) :=
    mul_left_cancel₀ hsa.ne' (by linear_combination hsin)
  refine ⟨s, α, K, h, o, hv, e3, fun l => ?_⟩
  rcases key u v t l huv hvt htu with e | e | e
  · rw [e, o]
    exact e1
  · rw [e, hv]
    exact e2
  · rw [e]
    exact ht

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
      K = 1 / 2 * s i * s j * S k := by
  have key : ∀ a b c l : Fin 3, a ≠ b → b ≠ c → c ≠ a → l = a ∨ l = b ∨ l = c := by
    decide
  have hm : Real.sin (min (α u + α v) (Real.pi - (α u + α v))) = Real.sin (α u + α v) := by
    rcases min_choice (α u + α v) (Real.pi - (α u + α v)) with e | e
    · rw [e]
    · rw [e, Real.sin_pi_sub]
  have hSS : α t = Real.pi - (α u + α v) → ∀ l, S l = Real.sin (α l) := by
    intro ht l
    rw [hS l]
    split
    · next e => rw [hm, e, ht, Real.sin_pi_sub]
    · rfl
  have hp : α t = Real.pi - (α u + α v) → ∀ l, 0 < Real.sin (α l) := by
    intro ht l
    rcases key u v t l huv hvt htu with e | e | e
    · rw [e]
      exact Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
    · rw [e]
      exact Real.sin_pos_of_pos_of_lt_pi hv (by linarith)
    · rw [e, ht, Real.sin_pi_sub]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) hπ
  constructor
  · intro h
    obtain ⟨-, -, -, hsum, -, -, -⟩ := Triangle.laws T hT s α K h u v t huv hvt htu
    have ht : α t = Real.pi - (α u + α v) := by linarith
    have hSl := hSS ht
    have hpos := hp ht
    obtain ⟨-, -, -, -, -, hsj, hK⟩ := Triangle.laws T hT s α K h i j k hij hjk hki
    obtain ⟨-, -, -, -, -, hsk, -⟩ := Triangle.laws T hT s α K h k i j hki hij hjk
    refine ⟨ht, fun l hl => ?_, ?_⟩
    · have hsin : s i * Real.sin (α l) = s l * Real.sin (α i) := by
        rcases key i j k l hij hjk hki with e | e | e
        · exact absurd e hl
        · rw [e]
          exact hsj
        · rw [e]
          exact hsk.symm
      rw [hSl i, hSl l, div_mul_eq_mul_div, eq_div_iff (hpos i).ne']
      exact hsin.symm
    · rw [hSl k]
      exact hK
  · rintro ⟨ht, hs, hK⟩
    have hSl := hSS ht
    have hpos := hp ht
    have hr : 0 < s i / Real.sin (α i) := div_pos hi (hpos i)
    obtain ⟨s', α', K', h', e1, e2, e3, e4⟩ :=
      Triangle.with_angles T hT u v t huv hvt htu (α u) (α v) (s i / Real.sin (α i))
        hu hv hπ hr
    have hα : α' = α := by
      funext l
      rcases key u v t l huv hvt htu with e | e | e
      · rw [e]
        exact e1
      · rw [e]
        exact e2
      · rw [e]
        exact e3.trans ht.symm
    have hss : s' = s := by
      funext l
      rw [e4 l, hα]
      by_cases e : l = i
      · rw [e, div_mul_eq_mul_div, mul_div_assoc, div_self (hpos i).ne', mul_one]
      · rw [hs l e, hSl i, hSl l]
    rw [hss, hα] at h'
    obtain ⟨-, -, -, -, -, -, hK'⟩ := Triangle.laws T hT s α K' h' i j k hij hjk hki
    have hKK : K' = K := by
      rw [hK', hK, hSl k]
    rw [hKK] at h'
    exact h'

/-- Theorem 8 of the README, as algebra. Drop a perpendicular onto the third side: it has the length `y sin θ`.
The law of cosines, read as an equation for the third side `z`, says that `z - y cos θ` squared is the square of
`x` minus the square of this height. -/
theorem Triangle.height (x y z θ : ℝ) :
    (x ^ 2 = y ^ 2 + z ^ 2 - 2 * y * z * Real.cos θ ↔
      (z - y * Real.cos θ) ^ 2 = x ^ 2 - (y * Real.sin θ) ^ 2) ∧
    (y * Real.cos θ) ^ 2 = y ^ 2 - (y * Real.sin θ) ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq θ
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · linear_combination y ^ 2 * hsc - h
  · linear_combination y ^ 2 * hsc - h
  · linear_combination y ^ 2 * hsc

/-- The two roots as the program writes them. `r` is its square root, each factor rooted alone, `h` the height,
which is at most `x`, and `m` stands for `y cos θ`. The two fractions that the program uses in place of `m + r`
and `m - r` have these values, when what they divide by is not 0. -/
theorem Triangle.roots (x y m h r : ℝ) (h0 : 0 ≤ h) (hx : h ≤ x) (hr : r = √(x - h) * √(x + h))
    (hm : m ^ 2 = y ^ 2 - h ^ 2) :
    r ^ 2 = x ^ 2 - h ^ 2 ∧ (r - m ≠ 0 → (x - y) * (x + y) / (r - m) = m + r) ∧
      (m + r ≠ 0 → (y - x) * (y + x) / (m + r) = m - r) := by
  have h1 : 0 ≤ x - h := by linarith
  have h2 : 0 ≤ x + h := by linarith
  have e : r ^ 2 = x ^ 2 - h ^ 2 := by
    rw [hr, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring
  refine ⟨e, fun hne => ?_, fun hne => ?_⟩
  · rw [div_eq_iff hne]
    linear_combination hm - e
  · rw [div_eq_iff hne]
    linear_combination e - hm

/-- `Triangle.third_side` for an angle of π / 2 or more, where the list is empty or has one entry. -/
theorem Triangle.third_side_wide (x y θ h r z w : ℝ) (hy : 0 < y) (h0 : Real.pi / 2 ≤ θ) (hπ : θ < Real.pi)
    (hh : h = y * Real.sin θ) (hr : r = √(x - h) * √(x + h)) :
    (z, w) ∈ (if x ≤ y then [] else [((x - y) * (x + y) / (r - y * Real.cos θ), r)]) ↔
      0 < x ∧ 0 < z ∧ w = z - y * Real.cos θ ∧ x ^ 2 = y ^ 2 + z ^ 2 - 2 * y * z * Real.cos θ := by
  have hpi := Real.pi_pos
  have hc : Real.cos θ ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le h0 (by linarith)
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hπ
  have hs1 := Real.sin_le_one θ
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = y * Real.cos θ := ⟨_, rfl⟩
  have hm0 : m ≤ 0 := by
    rw [hm]
    exact mul_nonpos_iff.2 (Or.inl ⟨hy.le, hc⟩)
  have h0h : 0 < h := by
    rw [hh]
    exact mul_pos hy hs
  have hhy : h ≤ y := by
    rw [hh]
    nlinarith [mul_nonneg hy.le (sub_nonneg.2 hs1)]
  obtain ⟨hl, hq⟩ := Triangle.height x y z θ
  rw [← hh, ← hm] at hl
  rw [← hh, ← hm] at hq
  rw [← hm, hl]
  split_ifs with hxy
  · constructor
    · intro hmem
      simp at hmem
    · rintro ⟨hx, hz, -, e⟩
      exfalso
      have a1 : 0 < z * z := mul_pos hz hz
      have a2 : 0 ≤ z * (-m) := mul_nonneg hz.le (by linarith)
      have a3 : x * x ≤ y * y := mul_self_le_mul_self hx.le hxy
      nlinarith [a1, a2, a3, e, hq]
  · have hxy' : y < x := not_le.1 hxy
    obtain ⟨e, e1, -⟩ := Triangle.roots x y m h r h0h.le (by linarith) hr hq
    have hr0 : 0 < r := by
      rw [hr]
      exact mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
    have hd : 0 < r - m := by linarith
    have e2 := e1 hd.ne'
    have hz0 : 0 < m + r := by
      rw [← e2]
      exact div_pos (mul_pos (by linarith) (by linarith)) hd
    rw [e2, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hz, hw⟩
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [hz]
      linear_combination e
    · rintro ⟨hx, hz, hw, e3⟩
      have hw0 : 0 < w := by linarith
      have e4 : w ^ 2 = r ^ 2 := by
        rw [hw]
        linear_combination e3 - e
      have h5 : w = r :=
        mul_left_cancel₀ (add_pos hw0 hr0).ne' (by linear_combination e4)
      exact ⟨by linarith, h5⟩

/-- `Triangle.third_side` for an angle below π / 2, where the list has one entry, none, one or two, in the order
of the tests of the function `_ssa_third_sides`. -/
theorem Triangle.third_side_sharp (x y θ h r z w : ℝ) (hy : 0 < y) (h0 : 0 < θ) (hπ : θ < Real.pi / 2)
    (hh : h = y * Real.sin θ) (hr : r = √(x - h) * √(x + h)) :
    (z, w) ∈ (if y ≤ x then [(y * Real.cos θ + r, r)]
      else if x - h < 0 then []
      else if x - h ≤ 0 then [(y * Real.cos θ, 0)]
      else [(y * Real.cos θ + r, r), ((y - x) * (y + x) / (y * Real.cos θ + r), -r)]) ↔
      0 < x ∧ 0 < z ∧ w = z - y * Real.cos θ ∧ x ^ 2 = y ^ 2 + z ^ 2 - 2 * y * z * Real.cos θ := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = y * Real.cos θ := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact mul_pos hy hc
  have h0h : 0 < h := by
    rw [hh]
    exact mul_pos hy hs
  obtain ⟨hl, hq⟩ := Triangle.height x y z θ
  rw [← hh, ← hm] at hl
  rw [← hh, ← hm] at hq
  have hhy : h < y := by
    by_contra hn
    have hn' : y ≤ h := not_lt.1 hn
    nlinarith [mul_pos hm0 hm0, mul_self_le_mul_self hy.le hn']
  rw [← hm, hl]
  split_ifs with c1 c2 c3
  · rw [List.mem_singleton, Prod.mk.injEq]
    obtain ⟨e, -, -⟩ := Triangle.roots x y m h r h0h.le (by linarith) hr hq
    have hr0 : 0 < r := by
      rw [hr]
      exact mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
    have hmr : m ≤ r := by
      by_contra hn
      have hn' : r < m := not_le.1 hn
      nlinarith [mul_pos (sub_pos.2 hn') (add_pos hm0 hr0), mul_self_le_mul_self hy.le c1]
    constructor
    · rintro ⟨hz, hw⟩
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [hz]
      linear_combination e
    · rintro ⟨hx, hz, hw, e3⟩
      have hf : (w - r) * (w + r) = 0 := by
        rw [hw]
        linear_combination e3 - e
      rcases mul_eq_zero.1 hf with e4 | e4
      · exact ⟨by linarith, by linarith⟩
      · exfalso
        linarith
  · constructor
    · intro hmem
      simp at hmem
    · rintro ⟨hx, hz, -, e⟩
      exfalso
      have a1 : 0 < h - x := by linarith
      have a2 : 0 < h + x := by linarith
      nlinarith [sq_nonneg (z - m), mul_pos a1 a2]
  · have c2' : 0 ≤ x - h := not_lt.1 c2
    have hxh : x = h := by linarith
    rw [List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hz, hw⟩
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      linear_combination (z - m) * hz - (x + h) * hxh
    · rintro ⟨hx, hz, hw, e3⟩
      have e4 : (z - m) ^ 2 = 0 := by
        linear_combination e3 + (x + h) * hxh
      have e5 : z - m = 0 := (pow_eq_zero_iff two_ne_zero).1 e4
      exact ⟨by linarith, by linarith⟩
  · have hxy : x < y := not_le.1 c1
    have c3' : 0 < x - h := not_le.1 c3
    obtain ⟨e, -, e1⟩ := Triangle.roots x y m h r h0h.le (by linarith) hr hq
    have hr0 : 0 < r := by
      rw [hr]
      exact mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
    have a1 : 0 < y - x := by linarith
    have a2 : 0 < y + x := by linarith
    have hrm : r < m := by
      by_contra hn
      have hn' : m ≤ r := not_lt.1 hn
      nlinarith [mul_self_le_mul_self hm0.le hn', mul_pos a1 a2]
    have e2 := e1 (add_pos hm0 hr0).ne'
    rw [e2, List.mem_cons, List.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro (⟨hz, hw⟩ | ⟨hz, hw⟩)
      · refine ⟨by linarith, by linarith, by linarith, ?_⟩
        rw [hz]
        linear_combination e
      · refine ⟨by linarith, by linarith, by linarith, ?_⟩
        rw [hz]
        linear_combination e
    · rintro ⟨hx, hz, hw, e3⟩
      have hf : (w - r) * (w + r) = 0 := by
        rw [hw]
        linear_combination e3 - e
      rcases mul_eq_zero.1 hf with e4 | e4
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩

/-- The list of the function `_ssa_third_sides`, without its tolerance for rounding. Given are the side `x`, the
side `y` and the angle `θ` opposite `x`; `y` is positive and `θ` lies between 0 and π. A pair `(z, w)` is in the
list exactly when `x` and `z` are positive, `z` solves the law of cosines, and `w` is `z - y cos θ`. -/
theorem Triangle.third_side (x y θ h r z w : ℝ) (L : List (ℝ × ℝ)) (hy : 0 < y) (h0 : 0 < θ)
    (hπ : θ < Real.pi) (hh : h = y * Real.sin θ) (hr : r = √(x - h) * √(x + h))
    (hL : L = if Real.pi / 2 ≤ θ then
        if x ≤ y then [] else [((x - y) * (x + y) / (r - y * Real.cos θ), r)]
      else if y ≤ x then [(y * Real.cos θ + r, r)]
      else if x - h < 0 then []
      else if x - h ≤ 0 then [(y * Real.cos θ, 0)]
      else [(y * Real.cos θ + r, r), ((y - x) * (y + x) / (y * Real.cos θ + r), -r)]) :
    (z, w) ∈ L ↔
      0 < x ∧ 0 < z ∧ w = z - y * Real.cos θ ∧ x ^ 2 = y ^ 2 + z ^ 2 - 2 * y * z * Real.cos θ := by
  rw [hL]
  by_cases c : Real.pi / 2 ≤ θ
  · simp only [c, ↓reduceIte]
    exact Triangle.third_side_wide x y θ h r z w hy c hπ hh hr
  · simp only [c, ↓reduceIte]
    exact Triangle.third_side_sharp x y θ h r z w hy h0 (not_le.1 c) hh hr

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
          K = 1 / 2 * y * p.1 * Real.sin θ) := by
  have key : ∀ a b c l : Fin 3, a ≠ b → b ≠ c → c ≠ a → l = a ∨ l = b ∨ l = c := by
    decide
  have ts : ∀ z w : ℝ, (z, w) ∈ L ↔
      0 < x ∧ 0 < z ∧ w = z - y * Real.cos θ ∧
        x ^ 2 = y ^ 2 + z ^ 2 - 2 * y * z * Real.cos θ :=
    fun z w => Triangle.third_side x y θ h r z w L hy h0 hπ hh hr hL
  have fwd : ∀ (t β : Fin 3 → ℝ) (M : ℝ), T t β M → t j = y → β i = θ →
      β j = Complex.arg ⟨t k - y * Real.cos θ, y * Real.sin θ⟩ ∧
      β k = Complex.arg ⟨y * Real.sin θ ^ 2 - (t k - y * Real.cos θ) * Real.cos θ,
        t k * Real.sin θ⟩ ∧
      M = 1 / 2 * y * t k * Real.sin θ := by
    intro t β M ht e1 e2
    have o1 := Triangle.opposite_angle T hT t β M ht j k i hjk hki hij
    have o2 := Triangle.opposite_angle T hT t β M ht k j i hjk.symm hij.symm hki.symm
    obtain ⟨-, -, -, -, -, -, hM⟩ := Triangle.laws T hT t β M ht j k i hjk hki hij
    rw [e1, e2] at o1
    rw [e1, e2] at o2
    rw [e1, e2] at hM
    have e3 : y * Real.sin θ ^ 2 - (t k - y * Real.cos θ) * Real.cos θ =
        y - t k * Real.cos θ := by
      linear_combination y * Real.sin_sq_add_cos_sq θ
    refine ⟨o1, ?_, hM⟩
    rw [e3]
    exact o2
  refine ⟨?_, ?_⟩
  · rw [hL]
    by_cases c0 : Real.pi / 2 ≤ θ
    · by_cases c1 : x ≤ y
      · simp only [c0, c1, ↓reduceIte]
        simp
      · simp only [c0, c1, ↓reduceIte]
        simp
    · by_cases c1 : y ≤ x
      · simp only [c0, c1, ↓reduceIte]
        simp
      · by_cases c2 : x - h < 0
        · simp only [c0, c1, c2, ↓reduceIte]
          simp
        · by_cases c3 : x - h ≤ 0
          · simp only [c0, c1, c2, c3, ↓reduceIte]
            simp
          · have hpi := Real.pi_pos
            have c0' : θ < Real.pi / 2 := not_le.1 c0
            have c3' : 0 < x - h := not_le.1 c3
            have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, c0'⟩
            have hsn : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
            have hm0 : 0 < y * Real.cos θ := mul_pos hy hc
            have h0h : 0 < h := by
              rw [hh]
              exact mul_pos hy hsn
            have hr0 : 0 < r := by
              rw [hr]
              exact mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
            have hq := (Triangle.height x y 0 θ).2
            rw [← hh] at hq
            obtain ⟨-, -, e1⟩ :=
              Triangle.roots x y (y * Real.cos θ) h r h0h.le (by linarith) hr hq
            simp only [c0, c1, c2, c3, ↓reduceIte]
            rw [e1 (add_pos hm0 hr0).ne']
            simp only [List.map_cons, List.map_nil]
            refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
            intro a ha
            have ha' := List.mem_singleton.1 ha
            rw [ha']
            show y * Real.cos θ + r > y * Real.cos θ - r
            linarith
  · intro s α K si sj ai
    constructor
    · intro ht
      obtain ⟨f1, f2, f3⟩ := fwd s α K ht sj ai
      obtain ⟨pi0, -, -, -, ci, -, -⟩ := Triangle.laws T hT s α K ht i j k hij hjk hki
      have pk0 := (Triangle.laws T hT s α K ht k i j hki hij hjk).1
      rw [si] at pi0
      rw [si, sj, ai] at ci
      exact ⟨(s k, s k - y * Real.cos θ), (ts _ _).2 ⟨pi0, pk0, rfl, ci⟩, rfl, f1, f2, f3⟩
    · rintro ⟨⟨z, w⟩, hp, e1, e2, e3, e4⟩
      have e1' : s k = z := e1
      have e2' : α j = Complex.arg ⟨w, y * Real.sin θ⟩ := e2
      have e3' : α k = Complex.arg ⟨y * Real.sin θ ^ 2 - w * Real.cos θ, z * Real.sin θ⟩ := e3
      have e4' : K = 1 / 2 * y * z * Real.sin θ := e4
      obtain ⟨hx, hz, hw, hc⟩ := (ts z w).1 hp
      obtain ⟨s', α', K', h', g1, g2, g3⟩ :=
        Triangle.drawn T hT j k i hjk hki hij y z θ hy hz h0 hπ
      obtain ⟨f1, f2, f3⟩ := fwd s' α' K' h' g1 g3
      rw [g2, ← hw] at f1
      rw [g2, ← hw] at f2
      rw [g2] at f3
      obtain ⟨pi0', -, -, -, ci', -, -⟩ :=
        Triangle.laws T hT s' α' K' h' i j k hij hjk hki
      rw [g1, g2, g3] at ci'
      have hi : s' i = x :=
        mul_left_cancel₀ (add_pos pi0' hx).ne' (by linear_combination ci' - hc)
      have hs : s' = s := by
        funext l
        rcases key i j k l hij hjk hki with e | e | e
        · rw [e]
          exact hi.trans si.symm
        · rw [e]
          exact g1.trans sj.symm
        · rw [e]
          exact g2.trans e1'.symm
      have hα : α' = α := by
        funext l
        rcases key i j k l hij hjk hki with e | e | e
        · rw [e]
          exact g3.trans ai.symm
        · rw [e]
          exact f1.trans e2'.symm
        · rw [e]
          exact f2.trans e3'.symm
      have hKK : K' = K := f3.trans e4'.symm
      rw [hs, hα, hKK] at h'
      exact h'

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
      else 2 := by
  have hk : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, j ≠ k ∧ k ≠ i := by decide
  obtain ⟨k, hjk, hki⟩ := hk i j hij
  have gen : ∀ l : List (ℝ × ℝ), (∀ z w : ℝ, (z, w) ∈ l ↔
      0 < x ∧ 0 < z ∧ w = z - y * Real.cos θ ∧
        x ^ 2 = y ^ 2 + z ^ 2 - 2 * y * z * Real.cos θ) →
      {q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ |
        T q.1 q.2.1 q.2.2 ∧ q.1 i = x ∧ q.1 j = y ∧ q.2.1 i = θ}.encard =
      {z : ℝ | ∃ w : ℝ, (z, w) ∈ l}.encard := by
    intro l hl
    have inj : Set.InjOn (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ => q.1 k)
        {q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ |
          T q.1 q.2.1 q.2.2 ∧ q.1 i = x ∧ q.1 j = y ∧ q.2.1 i = θ} := by
      rintro ⟨s, α, K⟩ ⟨h, h1, h2, h3⟩ ⟨s', α', K'⟩ ⟨h', h1', h2', h3'⟩ e
      have e' : s k = s' k := e
      obtain ⟨a, b, c⟩ := Triangle.same T hT s α s' α' K K' h h' j k i hjk hki hij
        (h2.trans h2'.symm) e' (h3.trans h3'.symm)
      rw [a, b, c]
    refine inj.encard_image.symm.trans (congrArg Set.encard ?_)
    ext z
    constructor
    · rintro ⟨⟨s, α, K⟩, ⟨h, h1, h2, h3⟩, e⟩
      have e' : s k = z := e
      have h' : T s α K := h
      have h1' : s i = x := h1
      have h2' : s j = y := h2
      have h3' : α i = θ := h3
      obtain ⟨pi0, -, -, -, ci, -, -⟩ := Triangle.laws T hT s α K h' i j k hij hjk hki
      have pk0 := (Triangle.laws T hT s α K h' k i j hki hij hjk).1
      rw [h1'] at pi0
      rw [e'] at pk0
      rw [h1', h2', h3', e'] at ci
      exact ⟨z - y * Real.cos θ, (hl _ _).2 ⟨pi0, pk0, rfl, ci⟩⟩
    · rintro ⟨w, hw⟩
      obtain ⟨hx, hz, -, hc⟩ := (hl z w).1 hw
      obtain ⟨s, α, K, h, g1, g2, g3⟩ :=
        Triangle.drawn T hT j k i hjk hki hij y z θ hy hz h0 hπ
      obtain ⟨pi0, -, -, -, ci, -, -⟩ := Triangle.laws T hT s α K h i j k hij hjk hki
      rw [g1, g2, g3] at ci
      have hi : s i = x :=
        mul_left_cancel₀ (add_pos pi0 hx).ne' (by linear_combination ci - hc)
      exact ⟨(s, α, K), ⟨h, hi, g1, g3⟩, g2⟩
  have nil : {z : ℝ | ∃ w : ℝ, (z, w) ∈ ([] : List (ℝ × ℝ))} = ∅ := by
    simp
  have one : ∀ a b : ℝ, {z : ℝ | ∃ w : ℝ, (z, w) ∈ [(a, b)]} = {a} := by
    intro a b
    ext z
    constructor
    · rintro ⟨w, hw⟩
      have hw' : (z, w) ∈ [(a, b)] := hw
      rw [List.mem_singleton, Prod.mk.injEq] at hw'
      exact Set.mem_singleton_iff.2 hw'.1
    · intro h1
      have e : z = a := Set.mem_singleton_iff.1 h1
      rw [e]
      exact ⟨b, List.mem_singleton.2 rfl⟩
  have two : ∀ a b c d : ℝ,
      {z : ℝ | ∃ w : ℝ, (z, w) ∈ [(a, b), (c, d)]} = {a, c} := by
    intro a b c d
    ext z
    constructor
    · rintro ⟨w, hw⟩
      have hw' : (z, w) ∈ [(a, b), (c, d)] := hw
      rw [List.mem_cons, List.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hw'
      rcases hw' with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Set.mem_insert_iff.2 (Or.inl h1)
      · exact Set.mem_insert_iff.2 (Or.inr (Set.mem_singleton_iff.2 h1))
    · intro h1
      rcases Set.mem_insert_iff.1 h1 with e | e
      · rw [e]
        exact ⟨b, List.mem_cons.2 (Or.inl rfl)⟩
      · have e' : z = c := Set.mem_singleton_iff.1 e
        rw [e']
        exact ⟨d, List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl))⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = y * Real.sin θ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(x - h) * √(x + h) := ⟨_, rfl⟩
  by_cases c0 : Real.pi / 2 ≤ θ
  · simp only [c0, ↓reduceIte]
    by_cases c1 : x ≤ y
    · simp only [c1, ↓reduceIte]
      refine (gen [] (fun z w => ?_)).trans ?_
      · have t := Triangle.third_side_wide x y θ h r z w hy c0 hπ hh hr
        simp only [c1, ↓reduceIte] at t
        exact t
      · rw [nil, Set.encard_empty]
    · simp only [c1, ↓reduceIte]
      refine (gen [((x - y) * (x + y) / (r - y * Real.cos θ), r)] (fun z w => ?_)).trans ?_
      · have t := Triangle.third_side_wide x y θ h r z w hy c0 hπ hh hr
        simp only [c1, ↓reduceIte] at t
        exact t
      · rw [one, Set.encard_singleton]
  · simp only [c0, ↓reduceIte]
    have c0' : θ < Real.pi / 2 := not_le.1 c0
    by_cases c1 : y ≤ x
    · simp only [c1, ↓reduceIte]
      refine (gen [(y * Real.cos θ + r, r)] (fun z w => ?_)).trans ?_
      · have t := Triangle.third_side_sharp x y θ h r z w hy h0 c0' hh hr
        simp only [c1, ↓reduceIte] at t
        exact t
      · rw [one, Set.encard_singleton]
    · simp only [c1, ↓reduceIte]
      by_cases c2 : x - h < 0
      · have d2 : x < y * Real.sin θ := by
          rw [← hh]
          linarith
        simp only [d2, ↓reduceIte]
        refine (gen [] (fun z w => ?_)).trans ?_
        · have t := Triangle.third_side_sharp x y θ h r z w hy h0 c0' hh hr
          simp only [c1, c2, ↓reduceIte] at t
          exact t
        · rw [nil, Set.encard_empty]
      · have c2' : 0 ≤ x - h := not_lt.1 c2
        have d2 : ¬ x < y * Real.sin θ := by
          rw [← hh]
          exact not_lt.2 (by linarith)
        simp only [d2, ↓reduceIte]
        by_cases c3 : x - h ≤ 0
        · have d3 : x = y * Real.sin θ := by
            rw [← hh]
            linarith
          refine (gen [(y * Real.cos θ, 0)] (fun z w => ?_)).trans ?_
          · have t := Triangle.third_side_sharp x y θ h r z w hy h0 c0' hh hr
            simp only [c1, c2, c3, ↓reduceIte] at t
            exact t
          · rw [one, Set.encard_singleton]
            simp only [d3, ↓reduceIte]
        · have c3' : 0 < x - h := not_le.1 c3
          have d3 : ¬ x = y * Real.sin θ := by
            rw [← hh]
            intro e
            linarith
          simp only [d3, ↓reduceIte]
          refine (gen [(y * Real.cos θ + r, r),
            ((y - x) * (y + x) / (y * Real.cos θ + r), -r)] (fun z w => ?_)).trans ?_
          · have t := Triangle.third_side_sharp x y θ h r z w hy h0 c0' hh hr
            simp only [c1, c2, c3, ↓reduceIte] at t
            exact t
          · have hpi := Real.pi_pos
            have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, c0'⟩
            have hsn : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
            have hm0 : 0 < y * Real.cos θ := mul_pos hy hc
            have h0h : 0 < h := by
              rw [hh]
              exact mul_pos hy hsn
            have hr0 : 0 < r := by
              rw [hr]
              exact mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
            have hq := (Triangle.height x y 0 θ).2
            rw [← hh] at hq
            obtain ⟨-, -, e1⟩ :=
              Triangle.roots x y (y * Real.cos θ) h r h0h.le (by linarith) hr hq
            have hne : y * Real.cos θ + r ≠
                (y - x) * (y + x) / (y * Real.cos θ + r) := by
              rw [e1 (add_pos hm0 hr0).ne']
              intro e
              linarith
            rw [two]
            exact Set.encard_pair hne

/-- Kahan's form and the law of cosines give the same angle when nothing is rounded, for positive `p` and `q`
and a side `r` between their difference and their sum. -/
theorem Triangle.school_rule (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ p q r, F p q r = 2 * Real.arctan √(((max p q - min p q) + r) *
      (min (min p q) r - (max p q - max (min p q) r)) /
        ((max p q + (min p q + r)) * ((max p q - r) + min p q))))
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (h1 : |p - q| < r) (h2 : r < p + q) :
    F p q r = Real.arccos ((p ^ 2 + q ^ 2 - r ^ 2) / (2 * p * q)) := by
  obtain ⟨h3, h4⟩ := abs_lt.1 h1
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) h1
  have hd : 0 < 2 * p * q := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (p ^ 2 + q ^ 2 - r ^ 2) / (2 * p * q) := ⟨_, rfl⟩
  have m : x * (2 * p * q) = p ^ 2 + q ^ 2 - r ^ 2 := (eq_div_iff hd.ne').1 hx
  have a1 : 0 < r - (p - q) := by linarith
  have a2 : 0 < r + (p - q) := by linarith
  have l1 : -1 < x := by
    rw [hx, lt_div_iff₀ hd]
    nlinarith [mul_pos (sub_pos.2 h2) (add_pos (add_pos hp hq) hr)]
  have l2 : x < 1 := by
    rw [hx, div_lt_iff₀ hd]
    nlinarith [mul_pos a1 a2]
  have t0 : 0 < Real.arccos x := Real.arccos_pos.2 l2
  have tπ : Real.arccos x < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi x) (fun e => ?_)
    have h5 := Real.arccos_eq_pi.1 e
    linarith
  have hlaw : r ^ 2 = p ^ 2 + q ^ 2 - 2 * p * q * Real.cos (Real.arccos x) := by
    rw [Real.cos_arccos l1.le l2.le]
    linear_combination m
  rw [hF, ← hx]
  exact Triangle.half_angle p q r (Real.arccos x) hp hq t0 tπ hlaw

/-- Multiply every side by the same positive number: the angles stay and the area grows by its square. The
program does this with a power of two before it starts, and undoes it at the end. -/
theorem Triangle.scale (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α : Fin 3 → ℝ) (K c : ℝ) (hc : 0 < c) (h : T s α K) :
    T (fun l => c * s l) α (c ^ 2 * K) := by
  have key : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  obtain ⟨p0, a0, a0π, -, c0, -, hK⟩ := Triangle.laws T hT s α K h 0 1 2 h01 h12 h20
  obtain ⟨p1, a1, a1π, -, c1, -, -⟩ := Triangle.laws T hT s α K h 1 2 0 h12 h20 h01
  obtain ⟨p2, a2, a2π, -, c2, -, -⟩ := Triangle.laws T hT s α K h 2 0 1 h20 h01 h12
  obtain ⟨s', α', K', h', e0, e1, e2⟩ :=
    Triangle.drawn T hT 0 1 2 h01 h12 h20 (c * s 0) (c * s 1) (α 2)
      (mul_pos hc p0) (mul_pos hc p1) a2 a2π
  obtain ⟨-, b0, b0π, -, d0, -, hK'⟩ := Triangle.laws T hT s' α' K' h' 0 1 2 h01 h12 h20
  obtain ⟨-, b1, b1π, -, d1, -, -⟩ := Triangle.laws T hT s' α' K' h' 1 2 0 h12 h20 h01
  obtain ⟨q2, -, -, -, d2, -, -⟩ := Triangle.laws T hT s' α' K' h' 2 0 1 h20 h01 h12
  rw [e0, e1, e2] at d2
  rw [e0, e1, e2] at hK'
  have e3 : s' 2 = c * s 2 :=
    mul_left_cancel₀ (add_pos q2 (mul_pos hc p2)).ne'
      (by linear_combination d2 - c ^ 2 * c2)
  rw [e0, e1, e3] at d0
  rw [e0, e1, e3] at d1
  have n0 : c ^ 2 * (2 * s 1 * s 2) ≠ 0 := by positivity
  have n1 : c ^ 2 * (2 * s 2 * s 0) ≠ 0 := by positivity
  have f0 : Real.cos (α' 0) = Real.cos (α 0) :=
    mul_left_cancel₀ n0 (by linear_combination d0 - c ^ 2 * c0)
  have f1 : Real.cos (α' 1) = Real.cos (α 1) :=
    mul_left_cancel₀ n1 (by linear_combination d1 - c ^ 2 * c1)
  have g0 : α' 0 = α 0 :=
    Real.injOn_cos ⟨b0.le, b0π.le⟩ ⟨a0.le, a0π.le⟩ f0
  have g1 : α' 1 = α 1 :=
    Real.injOn_cos ⟨b1.le, b1π.le⟩ ⟨a1.le, a1π.le⟩ f1
  have hs : s' = fun l => c * s l := by
    funext l
    rcases key l with e | e | e
    · rw [e]
      exact e0
    · rw [e]
      exact e1
    · rw [e]
      exact e3
  have hα : α' = α := by
    funext l
    rcases key l with e | e | e
    · rw [e]
      exact g0
    · rw [e]
      exact g1
    · rw [e]
      exact e2
  have hKK : K' = c ^ 2 * K := by
    linear_combination hK' - c ^ 2 * hK
  rw [hs, hα, hKK] at h'
  exact h'

/-- Why one side at least must be given: with the same three angles there is always another triangle, with every
side different. -/
theorem Triangle.angles_alone (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α : Fin 3 → ℝ) (K : ℝ) (h : T s α K) : ∃ s' K', T s' α K' ∧ ∀ i, s' i ≠ s i := by
  have key : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ k ≠ i := by decide
  refine ⟨fun l => 2 * s l, 2 ^ 2 * K, Triangle.scale T hT s α K 2 two_pos h, fun i => ?_⟩
  obtain ⟨j, k, hij, hjk, hki⟩ := key i
  have p : 0 < s i := (Triangle.laws T hT s α K h i j k hij hjk hki).1
  show 2 * s i ≠ s i
  intro e
  linarith

/-- The function `_close_angles` replaces the larger of two angles by π minus the two others. In a triangle this
changes nothing; it only acts on rounded numbers. -/
theorem Triangle.closed_angles (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α : Fin 3 → ℝ) (K : ℝ) (h : T s α K) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    (if max (α j) (α k) < Real.pi / 4 then (α j, α k)
      else if α k ≤ α j then ((Real.pi - α i) - α k, α k)
      else (α j, (Real.pi - α i) - α j)) = (α j, α k) := by
  obtain ⟨-, -, -, hsum, -, -, -⟩ := Triangle.laws T hT s α K h i j k hij hjk hki
  have e1 : (Real.pi - α i) - α k = α j := by linarith
  have e2 : (Real.pi - α i) - α j = α k := by linarith
  rw [e1, e2]
  split_ifs <;> rfl

/-- What the program's tolerance does, for a positive `y`, an angle `θ` below π / 2 and a side `x` that is
shorter than `y`. When `x` differs from the height `y sin θ` by at most the tolerance `m`, the program answers
with the third side `y cos θ`, a right angle opposite `y`, and the area of these. The theorem says that there is
such a triangle for the given `y` and `θ`. Its side opposite `θ` differs from `x` by at most `m`. (The theorem
itself does not need that `x` is shorter than `y`. Where it is not, the program calculates the third side in
another way.) -/
theorem Triangle.near_tangent (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (x y θ m : ℝ) (hy : 0 < y) (h0 : 0 < θ) (hπ : θ < Real.pi / 2)
    (hm : |x - y * Real.sin θ| ≤ m) :
    ∃ s α K, T s α K ∧ |x - s i| ≤ m ∧ s j = y ∧ s k = y * Real.cos θ ∧ α i = θ ∧ α j = Real.pi / 2 ∧
      K = 1 / 2 * y * (y * Real.cos θ) * Real.sin θ := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hsn : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsc := Real.sin_sq_add_cos_sq θ
  obtain ⟨s, α, K, h, e1, e2, e3⟩ :=
    Triangle.drawn T hT j k i hjk hki hij y (y * Real.cos θ) θ hy (mul_pos hy hc) h0
      (by linarith)
  obtain ⟨pi0, -, -, -, ci, -, -⟩ := Triangle.laws T hT s α K h i j k hij hjk hki
  obtain ⟨-, aj0, ajπ, -, cj, -, hK⟩ := Triangle.laws T hT s α K h j k i hjk hki hij
  rw [e1, e2, e3] at ci
  rw [e1, e2, e3] at hK
  have hi : s i = y * Real.sin θ :=
    mul_left_cancel₀ (add_pos pi0 (mul_pos hy hsn)).ne'
      (by linear_combination ci - y ^ 2 * hsc)
  rw [e1, e2, hi] at cj
  have hX : 0 < 2 * (y * Real.cos θ) * (y * Real.sin θ) :=
    mul_pos (mul_pos two_pos (mul_pos hy hc)) (mul_pos hy hsn)
  have hcj : Real.cos (α j) = 0 :=
    mul_left_cancel₀ hX.ne' (by linear_combination cj + y ^ 2 * hsc)
  have hj : α j = Real.pi / 2 :=
    Real.injOn_cos ⟨aj0.le, ajπ.le⟩ ⟨by linarith, by linarith⟩
      (hcj.trans Real.cos_pi_div_two.symm)
  refine ⟨s, α, K, h, ?_, e1, e2, e3, hj, hK⟩
  rw [hi]
  exact hm

/-- The corners that both drawings use: A at the origin, B at `(c, 0)`, C at `(b cos A, b sin A)`, which lies
above the line AB. Their distances are the three sides. -/
theorem Triangle.frame (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α : Fin 3 → ℝ) (K : ℝ) (h : T s α K) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    0 < s j * Real.sin (α i) ∧
      dist (⟨0, 0⟩ : ℂ) ⟨s k, 0⟩ = s k ∧
      dist (⟨0, 0⟩ : ℂ) ⟨s j * Real.cos (α i), s j * Real.sin (α i)⟩ = s j ∧
      dist (⟨s k, 0⟩ : ℂ) ⟨s j * Real.cos (α i), s j * Real.sin (α i)⟩ = s i := by
  obtain ⟨pi0, a0, aπ, -, ci, -, -⟩ := Triangle.laws T hT s α K h i j k hij hjk hki
  have pj0 : 0 < s j := (Triangle.laws T hT s α K h j k i hjk hki hij).1
  have pk0 : 0 < s k := (Triangle.laws T hT s α K h k i j hki hij hjk).1
  have hsc := Real.sin_sq_add_cos_sq (α i)
  have e1 : ((0 : ℝ) - s k) ^ 2 + ((0 : ℝ) - 0) ^ 2 = s k ^ 2 := by ring
  have e2 : ((0 : ℝ) - s j * Real.cos (α i)) ^ 2 + ((0 : ℝ) - s j * Real.sin (α i)) ^ 2 =
      s j ^ 2 := by
    linear_combination s j ^ 2 * hsc
  have e3 : (s k - s j * Real.cos (α i)) ^ 2 + ((0 : ℝ) - s j * Real.sin (α i)) ^ 2 =
      s i ^ 2 := by
    linear_combination s j ^ 2 * hsc - ci
  refine ⟨mul_pos pj0 (Real.sin_pos_of_pos_of_lt_pi a0 aπ), ?_, ?_, ?_⟩
  · rw [Complex.dist_eq_re_im]
    exact (congrArg Real.sqrt e1).trans (Real.sqrt_sq pk0.le)
  · rw [Complex.dist_eq_re_im]
    exact (congrArg Real.sqrt e2).trans (Real.sqrt_sq pj0.le)
  · rw [Complex.dist_eq_re_im]
    exact (congrArg Real.sqrt e3).trans (Real.sqrt_sq pi0.le)

/-- The braille drawing stays inside. The canvas has `w` by `h` characters, at least 6 by 3, and each holds 2 by
4 dots. The corners are `(0, 0)`, `(c, 0)` and `(u, v)` with positive `c` and `v`, scaled and centred as in the
function `_project`; `R` is any rounding to a nearest whole number. Then each corner has a dot column from 2 to
`2 w - 3` and a dot row from 4 to `4 h - 5`. So one character is free on each side for a label. -/
theorem Triangle.fits (c u v z l t x0 X : ℝ) (w h : ℤ) (R : ℝ → ℤ) (hc : 0 < c) (hv : 0 < v)
    (hw : 6 ≤ w) (hh : 3 ≤ h) (hR : ∀ x, |(R x : ℝ) - x| ≤ 1 / 2)
    (hx : x0 = min 0 (min c u)) (hX : X = max 0 (max c u) - x0)
    (hz : z = min ((2 * w - 5) / X) ((4 * h - 9) / v))
    (hl : l = 2 + ((2 * w - 5) - X * z) / 2) (ht : t = 4 + ((4 * h - 9) - v * z) / 2) :
    ∀ p ∈ [((0 : ℝ), (0 : ℝ)), (c, 0), (u, v)],
      2 ≤ R (l + (p.1 - x0) * z) ∧ R (l + (p.1 - x0) * z) ≤ 2 * w - 3 ∧
        4 ≤ R (t + (v - p.2) * z) ∧ R (t + (v - p.2) * z) ≤ 4 * h - 5 := by
  have hw' : (6 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hh' : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have x1 : x0 ≤ 0 := hx.le.trans (min_le_left _ _)
  have x2 : x0 ≤ c := hx.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have x3 : x0 ≤ u := hx.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have m1 : (0 : ℝ) ≤ max 0 (max c u) := le_max_left _ _
  have m2 : c ≤ max 0 (max c u) := (le_max_left c u).trans (le_max_right _ _)
  have m3 : u ≤ max 0 (max c u) := (le_max_right c u).trans (le_max_right _ _)
  have y1 : 0 ≤ x0 + X := by linarith
  have y2 : c ≤ x0 + X := by linarith
  have y3 : u ≤ x0 + X := by linarith
  have hXp : 0 < X := by linarith
  have hz0 : 0 < z := by
    rw [hz]
    exact lt_min (div_pos (by linarith) hXp) (div_pos (by linarith) hv)
  have z1 : z * X ≤ 2 * (w : ℝ) - 5 :=
    (le_div_iff₀ hXp).1 (hz.le.trans (min_le_left _ _))
  have z2 : z * v ≤ 4 * (h : ℝ) - 9 :=
    (le_div_iff₀ hv).1 (hz.le.trans (min_le_right _ _))
  have key : ∀ (a b : ℤ) (y : ℝ), (a : ℝ) ≤ y → y ≤ (b : ℝ) → a ≤ R y ∧ R y ≤ b := by
    intro a b y h1 h2
    obtain ⟨h3, h4⟩ := abs_le.1 (hR y)
    constructor
    · have h5 : (a : ℝ) - 1 < (R y : ℝ) := by linarith
      have h6 : a - 1 < R y := by exact_mod_cast h5
      omega
    · have h5 : (R y : ℝ) < (b : ℝ) + 1 := by linarith
      have h6 : R y < b + 1 := by exact_mod_cast h5
      omega
  have gen : ∀ p1 p2 : ℝ, x0 ≤ p1 → p1 ≤ x0 + X → 0 ≤ p2 → p2 ≤ v →
      2 ≤ R (l + (p1 - x0) * z) ∧ R (l + (p1 - x0) * z) ≤ 2 * w - 3 ∧
        4 ≤ R (t + (v - p2) * z) ∧ R (t + (v - p2) * z) ≤ 4 * h - 5 := by
    intro p1 p2 h1 h2 h3 h4
    have a1 : 0 ≤ (p1 - x0) * z := mul_nonneg (by linarith) hz0.le
    have a2 : (p1 - x0) * z ≤ X * z :=
      mul_le_mul_of_nonneg_right (by linarith) hz0.le
    have b1 : 0 ≤ (v - p2) * z := mul_nonneg (by linarith) hz0.le
    have b2 : (v - p2) * z ≤ v * z :=
      mul_le_mul_of_nonneg_right (by linarith) hz0.le
    have z1' : X * z ≤ 2 * (w : ℝ) - 5 := by linarith [mul_comm z X]
    have z2' : v * z ≤ 4 * (h : ℝ) - 9 := by linarith [mul_comm z v]
    have A := key 2 (2 * w - 3) (l + (p1 - x0) * z)
      (by push_cast; linarith) (by push_cast; linarith)
    have B := key 4 (4 * h - 5) (t + (v - p2) * z)
      (by push_cast; linarith) (by push_cast; linarith)
    exact ⟨A.1, A.2, B.1, B.2⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with e | e | e
  · rw [e]
    exact gen 0 0 x1 y1 le_rfl hv.le
  · rw [e]
    exact gen c 0 x2 y2 le_rfl hv.le
  · rw [e]
    exact gen u v x3 y3 hv.le le_rfl

/-- How the function `_bresenham` moves. `q n` holds the column, the row and the running error after `n` passes
of its loop. After `n` passes it has made `i` steps across and `j` steps down or up, `n` of them in the longer
direction, and the running error is given by `i` and `j`. -/
theorem Triangle.line_steps (x0 y0 x1 y1 : ℤ) (q : ℕ → ℤ × ℤ × ℤ) (h0 : q 0 = (x0, y0, |x1 - x0| + -|y1 - y0|))
    (hq : ∀ n, q (n + 1) =
      (if -|y1 - y0| ≤ 2 * (q n).2.2 then (q n).1 + (if x1 - x0 < 0 then -1 else 1) else (q n).1,
        if 2 * (q n).2.2 ≤ |x1 - x0| then (q n).2.1 + (if y1 - y0 < 0 then -1 else 1) else (q n).2.1,
        (q n).2.2 + (if -|y1 - y0| ≤ 2 * (q n).2.2 then -|y1 - y0| else 0) +
          (if 2 * (q n).2.2 ≤ |x1 - x0| then |x1 - x0| else 0))) (n : ℕ) :
    ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ max i j = n ∧
      (q n).1 = x0 + i * (if x1 - x0 < 0 then -1 else 1) ∧
      (q n).2.1 = y0 + j * (if y1 - y0 < 0 then -1 else 1) ∧
      (q n).2.2 = (j + 1) * |x1 - x0| - (i + 1) * |y1 - y0| ∧
      (|y1 - y0| ≤ |x1 - x0| → i = n) ∧ (|x1 - x0| ≤ |y1 - y0| → j = n) ∧
      2 * |i * (|y1 - y0|) - j * (|x1 - x0|)| ≤ max |x1 - x0| |y1 - y0| := by
  have gen : ∀ (a b sx sy : ℤ), 0 ≤ a → 0 ≤ b → q 0 = (x0, y0, a + -b) →
      (∀ n, q (n + 1) =
        (if -b ≤ 2 * (q n).2.2 then (q n).1 + sx else (q n).1,
          if 2 * (q n).2.2 ≤ a then (q n).2.1 + sy else (q n).2.1,
          (q n).2.2 + (if -b ≤ 2 * (q n).2.2 then -b else 0) +
            (if 2 * (q n).2.2 ≤ a then a else 0))) → ∀ m : ℕ,
      ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ max i j = (m : ℤ) ∧
        (q m).1 = x0 + i * sx ∧
        (q m).2.1 = y0 + j * sy ∧
        (q m).2.2 = (j + 1) * a - (i + 1) * b ∧
        (b ≤ a → i = (m : ℤ)) ∧ (a ≤ b → j = (m : ℤ)) ∧
        2 * |i * b - j * a| ≤ max a b := by
    intro a b sx sy ha hb h0' hq' m
    induction m with
    | zero =>
      refine ⟨0, 0, le_rfl, le_rfl, by simp, ?_, ?_, ?_, fun _ => by simp,
        fun _ => by simp, ?_⟩
      · rw [h0']
        show x0 = x0 + 0 * sx
        ring
      · rw [h0']
        show y0 = y0 + 0 * sy
        ring
      · rw [h0']
        show a + -b = (0 + 1) * a - (0 + 1) * b
        ring
      · rw [zero_mul, zero_mul, sub_zero, abs_zero, mul_zero]
        exact le_max_of_le_left ha
    | succ m ih =>
      obtain ⟨i, j, hi, hj, hm, e1, e2, e3, c1, c2, hd⟩ := ih
      have hqn := hq' m
      have hab : a = b → i * b = j * a := by
        intro h
        rw [c1 h.ge, c2 h.le, h]
      have him : i ≤ (m : ℤ) := by
        rw [← hm]
        exact le_max_left _ _
      have hjm : j ≤ (m : ℤ) := by
        rw [← hm]
        exact le_max_right _ _
      have d1 : 2 * (i * b - j * a) ≤ max a b := by
        linarith [le_abs_self (i * b - j * a)]
      have d2 : -(2 * (i * b - j * a)) ≤ max a b := by
        linarith [neg_abs_le (i * b - j * a)]
      clear hd
      obtain ⟨e, he⟩ : ∃ e : ℤ, e = (q m).2.2 := ⟨_, rfl⟩
      rw [← he] at hqn e3
      have e3' : e = j * a + a - i * b - b := by linear_combination e3
      obtain ⟨P, hP⟩ : ∃ P : ℤ, P = i * b := ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = j * a := ⟨_, rfl⟩
      rw [← hP, ← hQ] at e3' d1 d2 hab
      rcases le_total b a with h | h
      · have him' : i = (m : ℤ) := c1 h
        rw [max_eq_left h] at d1 d2
        have s1 : -b ≤ 2 * e := by linarith
        by_cases s2 : 2 * e ≤ a
        · simp only [s1, s2, ↓reduceIte] at hqn
          refine ⟨i + 1, j + 1, by linarith, by linarith,
            (max_eq_left (by linarith : j + 1 ≤ i + 1)).trans (by push_cast; linarith),
            ?_, ?_, ?_, fun _ => by push_cast; linarith,
            fun h' => by have := c2 h'; push_cast; linarith, ?_⟩
          · rw [hqn]
            show (q m).1 + sx = x0 + (i + 1) * sx
            linear_combination e1
          · rw [hqn]
            show (q m).2.1 + sy = y0 + (j + 1) * sy
            linear_combination e2
          · rw [hqn]
            show e + -b + a = (j + 1 + 1) * a - (i + 1 + 1) * b
            linear_combination e3
          · have f : (i + 1) * b - (j + 1) * a = P + b - (Q + a) := by
              linear_combination -hP + hQ
            rw [f, max_eq_left h]
            rcases abs_choice (P + b - (Q + a)) with k | k
            · rw [k]
              linarith
            · rw [k]
              linarith
        · simp only [s1, s2, ↓reduceIte] at hqn
          have s2' : a < 2 * e := not_le.1 s2
          refine ⟨i + 1, j, by linarith, hj,
            (max_eq_left (by linarith : j ≤ i + 1)).trans (by push_cast; linarith),
            ?_, ?_, ?_, fun _ => by push_cast; linarith, fun h' => ?_, ?_⟩
          · rw [hqn]
            show (q m).1 + sx = x0 + (i + 1) * sx
            linear_combination e1
          · rw [hqn]
            show (q m).2.1 = y0 + j * sy
            exact e2
          · rw [hqn]
            show e + -b + 0 = (j + 1) * a - (i + 1 + 1) * b
            linear_combination e3
          · exfalso
            have h5 := hab (le_antisymm h' h)
            linarith
          · have f : (i + 1) * b - j * a = P + b - Q := by
              linear_combination -hP + hQ
            rw [f, max_eq_left h]
            rcases abs_choice (P + b - Q) with k | k
            · rw [k]
              linarith
            · rw [k]
              linarith
      · have hjm' : j = (m : ℤ) := c2 h
        rw [max_eq_right h] at d1 d2
        have s2 : 2 * e ≤ a := by linarith
        by_cases s1 : -b ≤ 2 * e
        · simp only [s1, s2, ↓reduceIte] at hqn
          refine ⟨i + 1, j + 1, by linarith, by linarith,
            (max_eq_right (by linarith : i + 1 ≤ j + 1)).trans (by push_cast; linarith),
            ?_, ?_, ?_, fun h' => by have := c1 h'; push_cast; linarith,
            fun _ => by push_cast; linarith, ?_⟩
          · rw [hqn]
            show (q m).1 + sx = x0 + (i + 1) * sx
            linear_combination e1
          · rw [hqn]
            show (q m).2.1 + sy = y0 + (j + 1) * sy
            linear_combination e2
          · rw [hqn]
            show e + -b + a = (j + 1 + 1) * a - (i + 1 + 1) * b
            linear_combination e3
          · have f : (i + 1) * b - (j + 1) * a = P + b - (Q + a) := by
              linear_combination -hP + hQ
            rw [f, max_eq_right h]
            rcases abs_choice (P + b - (Q + a)) with k | k
            · rw [k]
              linarith
            · rw [k]
              linarith
        · simp only [s1, s2, ↓reduceIte] at hqn
          have s1' : 2 * e < -b := not_le.1 s1
          refine ⟨i, j + 1, hi, by linarith,
            (max_eq_right (by linarith : i ≤ j + 1)).trans (by push_cast; linarith),
            ?_, ?_, ?_, fun h' => ?_, fun _ => by push_cast; linarith, ?_⟩
          · rw [hqn]
            show (q m).1 = x0 + i * sx
            exact e1
          · rw [hqn]
            show (q m).2.1 + sy = y0 + (j + 1) * sy
            linear_combination e2
          · rw [hqn]
            show e + 0 + a = (j + 1 + 1) * a - (i + 1) * b
            linear_combination e3
          · exfalso
            have h5 := hab (le_antisymm h h')
            linarith
          · have f : i * b - (j + 1) * a = P - (Q + a) := by
              linear_combination -hP + hQ
            rw [f, max_eq_right h]
            rcases abs_choice (P - (Q + a)) with k | k
            · rw [k]
              linarith
            · rw [k]
              linarith
  exact gen (|x1 - x0|) (|y1 - y0|) (if x1 - x0 < 0 then -1 else 1)
    (if y1 - y0 < 0 then -1 else 1) (abs_nonneg _) (abs_nonneg _) h0 hq n

/-- The arithmetic behind the end of the line. A line goes `a` across and `b` down. After `n` passes with `i`
and `j` steps, close to the line, neither has gone too far, and both are complete exactly after as many passes
as the longer of `a` and `b`. -/
theorem Triangle.line_end (a b i j n : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hm : max i j = n) (c1 : b ≤ a → i = n) (c2 : a ≤ b → j = n) (h : 2 * |i * b - j * a| ≤ max a b) :
    (n ≤ max a b → i ≤ a ∧ j ≤ b) ∧ (i = a ∧ j = b ↔ n = max a b) := by
  have gen : ∀ a b i j n : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ j → b ≤ a → i = n → j ≤ n →
      2 * (i * b - j * a) ≤ a → 2 * (j * a - i * b) ≤ a →
      (n ≤ a → j ≤ b) ∧ (n = a → j = b) := by
    intro a b i j n ha hb hj hab hin hjn h1 h2
    have A : n ≤ a → j ≤ b := by
      intro hn
      by_contra hc
      have hc' : b + 1 ≤ j := by omega
      have k1 : (b + 1) * a ≤ j * a := mul_le_mul_of_nonneg_right hc' ha
      have hia : i ≤ a := hin.le.trans hn
      have k2 : i * b ≤ a * b := mul_le_mul_of_nonneg_right hia hb
      have k3 : a ≤ 0 := by nlinarith [k1, k2, h1, h2]
      clear k1 k2 h1 h2
      omega
    refine ⟨A, ?_⟩
    intro hn
    have h3 := A hn.le
    by_contra hc
    have hc' : j + 1 ≤ b := by omega
    have k1 : (j + 1) * a ≤ b * a := mul_le_mul_of_nonneg_right hc' ha
    have k2 : i * b = a * b := by rw [hin, hn]
    have k3 : a ≤ 0 := by nlinarith [k1, k2, h1, h2]
    clear k1 k2 h1 h2
    omega
  have h1 := le_abs_self (i * b - j * a)
  have h2 := neg_abs_le (i * b - j * a)
  have hin' : i ≤ n := by
    rw [← hm]
    exact le_max_left _ _
  have hjn' : j ≤ n := by
    rw [← hm]
    exact le_max_right _ _
  rcases le_total b a with hab | hab
  · have hin := c1 hab
    rw [max_eq_left hab] at h ⊢
    obtain ⟨A, B⟩ := gen a b i j n ha hb hj hab hin hjn' (by linarith) (by linarith)
    exact ⟨fun hn => ⟨hin.le.trans hn, A hn⟩,
      ⟨fun e => hin.symm.trans e.1, fun hn => ⟨hin.trans hn, B hn⟩⟩⟩
  · have hjn := c2 hab
    rw [max_eq_right hab] at h ⊢
    obtain ⟨A, B⟩ := gen b a j i n hb ha hi hab hjn hin' (by linarith) (by linarith)
    exact ⟨fun hn => ⟨A hn, hjn.le.trans hn⟩,
      ⟨fun e => hjn.symm.trans e.2, fun hn => ⟨B hn, hjn.trans hn⟩⟩⟩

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
        2 * |((q n).1 - x0) * (y1 - y0) - ((q n).2.1 - y0) * (x1 - x0)| ≤ max |x1 - x0| |y1 - y0|) := by
  have ax : ∀ u0 u1 k S : ℤ, S = (if u1 - u0 < 0 then -1 else 1) → 0 ≤ k →
      (u0 + k * S = u1 ↔ k = |u1 - u0|) ∧ |u0 + k * S - u0| = k ∧
      (k ≤ |u1 - u0| → min u0 u1 ≤ u0 + k * S ∧ u0 + k * S ≤ max u0 u1) ∧
      S * |u1 - u0| = u1 - u0 ∧ |S| = 1 := by
    intro u0 u1 k S hS hk0
    by_cases h : u1 - u0 < 0
    · simp only [h, ↓reduceIte] at hS
      subst hS
      rw [abs_of_neg h]
      refine ⟨by omega, ?_, fun hk => ⟨by omega, by omega⟩, by ring, by simp⟩
      rw [show u0 + k * -1 - u0 = -k by ring, abs_neg, abs_of_nonneg hk0]
    · simp only [h, ↓reduceIte] at hS
      subst hS
      rw [abs_of_nonneg (not_lt.1 h)]
      refine ⟨by omega, ?_, fun hk => ⟨by omega, by omega⟩, by ring, by simp⟩
      rw [show u0 + k * 1 - u0 = k by ring, abs_of_nonneg hk0]
  obtain ⟨i, j, hi, hj, hm, e1, e2, -, c1, c2, hd⟩ :=
    Triangle.line_steps x0 y0 x1 y1 q h0 hq n
  obtain ⟨A, B⟩ := Triangle.line_end (|x1 - x0|) (|y1 - y0|) i j (n : ℤ)
    (abs_nonneg _) (abs_nonneg _) hi hj hm c1 c2 hd
  obtain ⟨sx, hsx⟩ : ∃ sx : ℤ, sx = (if x1 - x0 < 0 then -1 else 1) := ⟨_, rfl⟩
  obtain ⟨sy, hsy⟩ : ∃ sy : ℤ, sy = (if y1 - y0 < 0 then -1 else 1) := ⟨_, rfl⟩
  rw [← hsx] at e1
  rw [← hsy] at e2
  obtain ⟨X1, X2, X3, X4, X5⟩ := ax x0 x1 i sx hsx hi
  obtain ⟨Y1, Y2, Y3, Y4, Y5⟩ := ax y0 y1 j sy hsy hj
  refine ⟨Iff.trans ?_ B, fun hn => ?_⟩
  · rw [Prod.mk.injEq, e1, e2]
    exact and_congr X1 Y1
  · obtain ⟨hia, hjb⟩ := A hn
    rw [e1, e2]
    refine ⟨?_, (X3 hia).1, (X3 hia).2, (Y3 hjb).1, (Y3 hjb).2, ?_⟩
    · rw [X2, Y2]
      exact hm
    · have f : (x0 + i * sx - x0) * (y1 - y0) - (y0 + j * sy - y0) * (x1 - x0) =
          sx * sy * (i * (|y1 - y0|) - j * (|x1 - x0|)) := by
        linear_combination (-(i * sx)) * Y4 + (j * sy) * X4
      have g : |sx * sy * (i * (|y1 - y0|) - j * (|x1 - x0|))| =
          |i * (|y1 - y0|) - j * (|x1 - x0|)| := by
        simp only [abs_mul, X5, Y5, one_mul]
      rw [f, g]
      exact hd

/-- The program's first example: the sides 3, 4 and 5 have the area 6, a right angle opposite 5, and the angles
2 atan(1/3) and 2 atan(1/2). -/
theorem Triangle.three_four_five (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P))) :
    T ![3, 4, 5] ![2 * Real.arctan (1 / 3), 2 * Real.arctan (1 / 2), Real.pi / 2] 6 := by
  have key : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hpi := Real.pi_pos
  have arc : ∀ x : ℝ, 0 < x → 0 < 2 * Real.arctan x ∧ 2 * Real.arctan x < Real.pi ∧
      Real.cos (2 * Real.arctan x) = 2 * (1 / (1 + x ^ 2)) - 1 := by
    intro x hx
    have h := Real.arctan_strictMono hx
    rw [Real.arctan_zero] at h
    have h' := Real.arctan_lt_pi_div_two x
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
  obtain ⟨s, α, K, h, e0, e1, e2⟩ :=
    Triangle.drawn T hT 0 1 2 h01 h12 h20 3 4 (Real.pi / 2)
      (by norm_num) (by norm_num) (by linarith) (by linarith)
  obtain ⟨-, a0, a0π, -, c0, -, hK⟩ := Triangle.laws T hT s α K h 0 1 2 h01 h12 h20
  obtain ⟨-, a1, a1π, -, c1, -, -⟩ := Triangle.laws T hT s α K h 1 2 0 h12 h20 h01
  obtain ⟨p2, -, -, -, c2, -, -⟩ := Triangle.laws T hT s α K h 2 0 1 h20 h01 h12
  rw [e0, e1, e2, Real.cos_pi_div_two] at c2
  rw [e0, e1, e2, Real.sin_pi_div_two] at hK
  have e3 : s 2 = 5 :=
    mul_left_cancel₀ (add_pos p2 (by norm_num : (0 : ℝ) < 5)).ne'
      (by linear_combination c2)
  rw [e0, e1, e3] at c0
  rw [e0, e1, e3] at c1
  have f0 : Real.cos (α 0) = 4 / 5 := by linarith
  have f1 : Real.cos (α 1) = 3 / 5 := by linarith
  obtain ⟨b0, b0π, q0⟩ := arc (1 / 3) (by norm_num)
  obtain ⟨b1, b1π, q1⟩ := arc (1 / 2) (by norm_num)
  have r0 : Real.cos (α 0) = Real.cos (2 * Real.arctan (1 / 3)) := by
    rw [f0, q0]
    norm_num
  have r1 : Real.cos (α 1) = Real.cos (2 * Real.arctan (1 / 2)) := by
    rw [f1, q1]
    norm_num
  have g0 : α 0 = 2 * Real.arctan (1 / 3) :=
    Real.injOn_cos ⟨a0.le, a0π.le⟩ ⟨b0.le, b0π.le⟩ r0
  have g1 : α 1 = 2 * Real.arctan (1 / 2) :=
    Real.injOn_cos ⟨a1.le, a1π.le⟩ ⟨b1.le, b1π.le⟩ r1
  have hK6 : K = 6 := by linarith
  have hs : s = ![3, 4, 5] := by
    funext l
    rcases key l with e | e | e
    · rw [e]
      exact e0
    · rw [e]
      exact e1
    · rw [e]
      exact e3
  have hα : α = ![2 * Real.arctan (1 / 3), 2 * Real.arctan (1 / 2), Real.pi / 2] := by
    funext l
    rcases key l with e | e | e
    · rw [e]
      exact g0
    · rw [e]
      exact g1
    · rw [e]
      exact e2
  rw [hs, hα, hK6] at h
  exact h

/-- The tree across the river in the README: with a right angle, an angle of 60 degrees and 40 metres between
them, the distance is 40 √3, which is 69.3 to one decimal. -/
theorem Triangle.river (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P))) :
    (∃ s α K, T s α K ∧ α 0 = Real.pi / 2 ∧ α 1 = Real.pi / 3 ∧ s 2 = 40) ∧
      (∀ s α K, T s α K → α 0 = Real.pi / 2 → α 1 = Real.pi / 3 → s 2 = 40 → s 1 = 40 * √3) ∧
      |40 * √3 - 69.3| < 0.05 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, α, K, h, e0, e1, e2, e3⟩ :=
      Triangle.with_angles T hT 0 1 2 h01 h12 h20 (Real.pi / 2) (Real.pi / 3) 80
        (by linarith) (by linarith) (by linarith) (by norm_num)
    have e4 : α 2 = Real.pi / 6 := by
      rw [e2]
      ring
    refine ⟨s, α, K, h, e0, e1, ?_⟩
    rw [e3 2, e4, Real.sin_pi_div_six]
    norm_num
  · intro s α K h a0 a1 s2
    obtain ⟨-, -, -, hsum, -, hsin, -⟩ := Triangle.laws T hT s α K h 1 2 0 h12 h20 h01
    have e4 : α 2 = Real.pi / 6 := by linarith
    rw [e4, a1, s2, Real.sin_pi_div_six, Real.sin_pi_div_three] at hsin
    linarith
  · have h1 : (277 / 160 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2 : √3 < (1387 / 800 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have d1 : (69.3 : ℝ) = 693 / 10 := by norm_num
    have d2 : (0.05 : ℝ) = 1 / 20 := by norm_num
    rw [d1, d2, abs_lt]
    constructor <;> linarith

/-- The README's example with two answers: the sides 6 and 8 and an angle of 30 degrees opposite the 6. The
third side is 4√3 + 2√5 or 4√3 - 2√5, each belongs to a triangle with twice that number as its area, these are
11.4003 and 2.4561 to four decimals, and their product is 28. -/
theorem Triangle.six_eight (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P))) :
    (∀ z, (∃ s α K, T s α K ∧ s 0 = 6 ∧ s 1 = 8 ∧ α 0 = Real.pi / 6 ∧ s 2 = z ∧ K = 2 * z) ↔
      z = 4 * √3 + 2 * √5 ∨ z = 4 * √3 - 2 * √5) ∧
      |4 * √3 + 2 * √5 - 11.4003| < 0.00005 ∧ |4 * √3 - 2 * √5 - 2.4561| < 0.00005 ∧
      (4 * √3 + 2 * √5) * (4 * √3 - 2 * √5) = 28 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hpi := Real.pi_pos
  have q3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have q5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have l3 : (1732050 / 1000000 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u3 : √3 < (1732051 / 1000000 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have l5 : (2236067 / 1000000 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u5 : √5 < (2236068 / 1000000 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have d1 : (11.4003 : ℝ) = 114003 / 10000 := by norm_num
  have d2 : (2.4561 : ℝ) = 24561 / 10000 := by norm_num
  have d3 : (0.00005 : ℝ) = 1 / 20000 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨s, α, K, h, e0, e1, e2, e3, -⟩
      obtain ⟨-, -, -, -, c0, -, -⟩ := Triangle.laws T hT s α K h 0 1 2 h01 h12 h20
      rw [e0, e1, e2, e3, Real.cos_pi_div_six] at c0
      have f : (z - 4 * √3 - 2 * √5) * (z - 4 * √3 + 2 * √5) = 0 := by
        linear_combination -c0 + 16 * q3 - 4 * q5
      rcases mul_eq_zero.1 f with g | g
      · left
        linarith
      · right
        linarith
    · intro hz
      have hz0 : 0 < z := by
        rcases hz with g | g
        · rw [g]
          linarith
        · rw [g]
          linarith
      have f : z ^ 2 - 8 * √3 * z + 28 = 0 := by
        rcases hz with g | g
        · rw [g]
          linear_combination (-16) * q3 + 4 * q5
        · rw [g]
          linear_combination (-16) * q3 + 4 * q5
      obtain ⟨s, α, K, h, e1, e2, e3⟩ :=
        Triangle.drawn T hT 1 2 0 h12 h20 h01 8 z (Real.pi / 6)
          (by norm_num) hz0 (by linarith) (by linarith)
      obtain ⟨p0, -, -, -, c0, -, -⟩ := Triangle.laws T hT s α K h 0 1 2 h01 h12 h20
      obtain ⟨-, -, -, -, -, -, hK⟩ := Triangle.laws T hT s α K h 1 2 0 h12 h20 h01
      rw [e1, e2, e3, Real.cos_pi_div_six] at c0
      rw [e1, e2, e3, Real.sin_pi_div_six] at hK
      have e0 : s 0 = 6 :=
        mul_left_cancel₀ (add_pos p0 (by norm_num : (0 : ℝ) < 6)).ne'
          (by linear_combination c0 + f)
      exact ⟨s, α, K, h, e0, e1, e3, e2, by linarith⟩
  · rw [d1, d3, abs_lt]
    constructor <;> linarith
  · rw [d2, d3, abs_lt]
    constructor <;> linarith
  · linear_combination 16 * q3 - 4 * q5

/-- The three refusals quoted on the reference page: the sides 1, 1 and 3; the sides 1 and 3 with 80 degrees
opposite the 1; the sides 1 and 2 with a right angle opposite the 1. -/
theorem Triangle.no_triangle (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (s α : Fin 3 → ℝ) (K : ℝ) (h : T s α K) :
    ¬ (s 0 = 1 ∧ s 1 = 1 ∧ s 2 = 3) ∧
      ¬ (s 0 = 1 ∧ s 1 = 3 ∧ α 0 = 80 * (Real.pi / 180)) ∧
      ¬ (s 0 = 1 ∧ s 1 = 2 ∧ α 0 = Real.pi / 2) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hpi := Real.pi_pos
  have hlt := Triangle.inequality T hT s α K h 2 0 1 h20 h01 h12
  obtain ⟨-, -, -, -, -, hsin, -⟩ := Triangle.laws T hT s α K h 0 1 2 h01 h12 h20
  have hle := Real.sin_le_one (α 1)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e0, e1, e2⟩
    rw [e0, e1, e2] at hlt
    norm_num at hlt
  · rintro ⟨e0, e1, e2⟩
    have h1 : Real.sin (Real.pi / 6) < Real.sin (80 * (Real.pi / 180)) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_six] at h1
    rw [e0, e1, e2] at hsin
    linarith
  · rintro ⟨e0, e1, e2⟩
    rw [e0, e1, e2, Real.sin_pi_div_two] at hsin
    linarith

/-- Why `Triangle.two_sides` has its conditions. If a side is not positive, or the angle is not between 0 and π,
the formulas still give numbers, but no triangle has them. -/
theorem Triangle.two_sides_needed (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (x y θ : ℝ)
    (hn : ¬ (0 < x ∧ 0 < y ∧ 0 < θ ∧ θ < Real.pi)) :
    ∃ s α K, s i = x ∧ s j = y ∧ α k = θ ∧
      s k = √((s i - s j) ^ 2 + (2 * √(s i * s j) * Real.sin (α k / 2)) ^ 2) ∧
      α i = Complex.arg ⟨(s j - s i) + 2 * s i * Real.sin (α k / 2) * Real.sin (α k / 2),
        s i * Real.sin (α k)⟩ ∧
      α j = Complex.arg ⟨(s i - s j) + 2 * s j * Real.sin (α k / 2) * Real.sin (α k / 2),
        s j * Real.sin (α k)⟩ ∧
      K = 1 / 2 * s i * s j * Real.sin (α k) ∧ ¬ T s α K := by
  have pick : ∀ a b c : ℝ, ∃ f : Fin 3 → ℝ, f i = a ∧ f j = b ∧ f k = c := by
    intro a b c
    exact ⟨fun l => if l = i then a else if l = j then b else c,
      by simp, by simp [hij.symm], by simp [hki, hjk.symm]⟩
  obtain ⟨s, s1, s2, s3⟩ :=
    pick x y (√((x - y) ^ 2 + (2 * √(x * y) * Real.sin (θ / 2)) ^ 2))
  obtain ⟨α, a1, a2, a3⟩ :=
    pick (Complex.arg ⟨(y - x) + 2 * x * Real.sin (θ / 2) * Real.sin (θ / 2),
        x * Real.sin θ⟩)
      (Complex.arg ⟨(x - y) + 2 * y * Real.sin (θ / 2) * Real.sin (θ / 2),
        y * Real.sin θ⟩) θ
  refine ⟨s, α, 1 / 2 * x * y * Real.sin θ, s1, s2, a3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s1, s2, a3]
    exact s3
  · rw [s1, s2, a3]
    exact a1
  · rw [s1, s2, a3]
    exact a2
  · rw [s1, s2, a3]
  · intro h
    have pi0 := (Triangle.laws T hT s α _ h i j k hij hjk hki).1
    have pj0 := (Triangle.laws T hT s α _ h j k i hjk hki hij).1
    obtain ⟨-, ak0, akπ, -, -, -, -⟩ := Triangle.laws T hT s α _ h k i j hki hij hjk
    rw [s1] at pi0
    rw [s2] at pj0
    rw [a3] at ak0
    rw [a3] at akπ
    exact hn ⟨pi0, pj0, ak0, akπ⟩

/-- Why `Triangle.two_angles` has its conditions. If one of them fails, the formulas still give numbers, but no
triangle has them. -/
theorem Triangle.two_angles_needed (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (u v t : Fin 3) (huv : u ≠ v) (hvt : v ≠ t) (htu : t ≠ u)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (x a b : ℝ)
    (hn : ¬ (0 < x ∧ 0 < a ∧ 0 < b ∧ a + b < Real.pi)) :
    ∃ s α S : Fin 3 → ℝ, ∃ K, s i = x ∧ α u = a ∧ α v = b ∧
      (∀ l, S l = if l = t then Real.sin (min (α u + α v) (Real.pi - (α u + α v)))
        else Real.sin (α l)) ∧
      α t = Real.pi - (α u + α v) ∧ (∀ l, l ≠ i → s l = s i / S i * S l) ∧
      K = 1 / 2 * s i * s j * S k ∧ ¬ T s α K := by
  obtain ⟨α, a1, a2, a3⟩ : ∃ f : Fin 3 → ℝ, f u = a ∧ f v = b ∧ f t = Real.pi - (a + b) :=
    ⟨fun l => if l = u then a else if l = v then b else Real.pi - (a + b),
      by simp, by simp [huv.symm], by simp [htu, hvt.symm]⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin 3 → ℝ, ∀ l, S l =
      if l = t then Real.sin (min (α u + α v) (Real.pi - (α u + α v)))
        else Real.sin (α l) :=
    ⟨fun l => if l = t then Real.sin (min (α u + α v) (Real.pi - (α u + α v)))
        else Real.sin (α l), fun _ => rfl⟩
  obtain ⟨s, s1, s2⟩ : ∃ s : Fin 3 → ℝ, s i = x ∧ ∀ l, l ≠ i → s l = x / S i * S l :=
    ⟨fun l => if l = i then x else x / S i * S l, by simp, fun l hl => by simp [hl]⟩
  refine ⟨s, α, S, 1 / 2 * s i * s j * S k, s1, a1, a2, hS, ?_, ?_, rfl, ?_⟩
  · rw [a1, a2]
    exact a3
  · intro l hl
    rw [s1]
    exact s2 l hl
  · intro h
    have pi0 := (Triangle.laws T hT s α _ h i j k hij hjk hki).1
    have pu := (Triangle.laws T hT s α _ h u v t huv hvt htu).2.1
    have pv := (Triangle.laws T hT s α _ h v t u hvt htu huv).2.1
    have pt := (Triangle.laws T hT s α _ h t u v htu huv hvt).2.1
    rw [s1] at pi0
    rw [a1] at pu
    rw [a2] at pv
    rw [a3] at pt
    exact hn ⟨pi0, pu, pv, by linarith⟩

/-- Why `Triangle.ambiguous` and `Triangle.how_many` have their conditions. For `y = 0`, for the angle 0 and for
the angle π there is an example in which the list is not empty and the table does not say 0, though there is no
such triangle. -/
theorem Triangle.ambiguous_needed (T : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → Prop)
    (hT : ∀ s α K, T s α K ↔ ∃ P : Fin 3 → ℂ, AffineIndependent ℝ P ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        s i = dist (P j) (P k) ∧ α i = EuclideanGeometry.angle (P j) (P i) (P k)) ∧
      K = MeasureTheory.volume.real (convexHull ℝ (Set.range P)))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (x y θ h r : ℝ) (L : List (ℝ × ℝ))
    (hp : (x, y, θ) = (1, 0, Real.pi / 3) ∨ (x, y, θ) = (1, 2, 0) ∨ (x, y, θ) = (2, 1, Real.pi))
    (hh : h = y * Real.sin θ) (hr : r = √(x - h) * √(x + h))
    (hL : L = if Real.pi / 2 ≤ θ then
        if x ≤ y then [] else [((x - y) * (x + y) / (r - y * Real.cos θ), r)]
      else if y ≤ x then [(y * Real.cos θ + r, r)]
      else if x - h < 0 then []
      else if x - h ≤ 0 then [(y * Real.cos θ, 0)]
      else [(y * Real.cos θ + r, r), ((y - x) * (y + x) / (y * Real.cos θ + r), -r)]) :
    L ≠ [] ∧
      (if Real.pi / 2 ≤ θ then if x ≤ y then 0 else 1
        else if y ≤ x then 1
        else if x < y * Real.sin θ then 0
        else if x = y * Real.sin θ then 1
        else 2 : ℕ∞) ≠ 0 ∧
      ∀ s α K, T s α K → ¬ (s i = x ∧ s j = y ∧ α i = θ) := by
  subst hr
  have hpi := Real.pi_pos
  have pos : ∀ s α K, T s α K → 0 < s j ∧ 0 < α i ∧ α i < Real.pi := by
    intro s α K ht
    obtain ⟨-, a0, aπ, -, -, -, -⟩ := Triangle.laws T hT s α K ht i j k hij hjk hki
    exact ⟨(Triangle.laws T hT s α K ht j k i hjk hki hij).1, a0, aπ⟩
  rcases hp with e | e | e
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    have c0 : ¬ Real.pi / 2 ≤ θ := by
      intro c
      linarith
    have c1 : y ≤ x := by linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [c0, c1, ↓reduceIte] at hL
      rw [hL]
      exact List.cons_ne_nil _ _
    · simp only [c0, c1, ↓reduceIte]
      exact one_ne_zero
    · rintro s α K ht ⟨-, g, -⟩
      have p := (pos s α K ht).1
      linarith
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    have hs : y * Real.sin θ = 0 := by
      rw [e3, Real.sin_zero, mul_zero]
    have hh0 : h = 0 := hh.trans hs
    have c0 : ¬ Real.pi / 2 ≤ θ := by
      intro c
      linarith
    have c1 : ¬ y ≤ x := by
      intro c
      linarith
    have c2 : ¬ x - h < 0 := by
      intro c
      linarith
    have c3 : ¬ x - h ≤ 0 := by
      intro c
      linarith
    have d2 : ¬ x < y * Real.sin θ := by
      intro c
      linarith
    have d3 : ¬ x = y * Real.sin θ := by
      intro c
      linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [c0, c1, c2, c3, ↓reduceIte] at hL
      rw [hL]
      exact List.cons_ne_nil _ _
    · simp only [c0, c1, d2, d3, ↓reduceIte]
      exact two_ne_zero
    · rintro s α K ht ⟨-, -, g⟩
      have p := (pos s α K ht).2.1
      linarith
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    have c0 : Real.pi / 2 ≤ θ := by linarith
    have c1 : ¬ x ≤ y := by
      intro c
      linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [c0, c1, ↓reduceIte] at hL
      rw [hL]
      exact List.cons_ne_nil _ _
    · simp only [c0, c1, ↓reduceIte]
      exact one_ne_zero
    · rintro s α K ht ⟨-, -, g⟩
      have p := (pos s α K ht).2.2
      linarith
