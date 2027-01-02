module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Lattice
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Circles that touch

Descartes' rule for four circles that touch each other, the other circle that touches three of them, and the walk of
the two programs, which meets every circle of a packing once. Small checks show that the statements mean what they claim
and that their conditions are needed.
-/

public section

/-- Touching as one product. Give each circle three things: its bend, its bend times its place, and the bend
of the circle turned over in the unit circle, `k * ‖z‖ ^ 2 - 1 / k`. Two circles touch exactly when this
product of their numbers is -1. For a circle with itself it is 1. -/
theorem Descartes.product (k l : ℝ) (z w : ℂ) (hk : k ≠ 0) (hl : l ≠ 0) :
    (‖z - w‖ = |1 / k + 1 / l| ↔
      (k * z.re) * (l * w.re) + (k * z.im) * (l * w.im) -
        (k * (l * ‖w‖ ^ 2 - 1 / l) + l * (k * ‖z‖ ^ 2 - 1 / k)) / 2 = -1) ∧
    (k * z.re) ^ 2 + (k * z.im) ^ 2 - k * (k * ‖z‖ ^ 2 - 1 / k) = 1 := by
  have hn : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    intro u
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have key : ∀ a b : ℝ, k * a = 1 → l * b = 1 →
      (k * z.re) * (l * w.re) + (k * z.im) * (l * w.im) -
        (k * (l * ‖w‖ ^ 2 - b) + l * (k * ‖z‖ ^ 2 - a)) / 2 + 1 =
      -(k * l / 2) * (‖z - w‖ ^ 2 - (a + b) ^ 2) := by
    intro a b ha hb
    simp only [hn, Complex.sub_re, Complex.sub_im]
    linear_combination (-(l * a / 2) - 1) * ha + (-(k * b / 2) - k * a) * hb
  have hka : k * (1 / k) = 1 := mul_one_div_cancel hk
  have hlb : l * (1 / l) = 1 := mul_one_div_cancel hl
  have key2 := key (1 / k) (1 / l) hka hlb
  constructor
  · have h1 : ‖z - w‖ = |1 / k + 1 / l| ↔ ‖z - w‖ ^ 2 = (1 / k + 1 / l) ^ 2 := by
      constructor
      · intro h
        rw [h, sq_abs]
      · intro h
        have h5 : |‖z - w‖| = |1 / k + 1 / l| :=
          (sq_eq_sq_iff_abs_eq_abs _ _).mp h
        rwa [abs_of_nonneg (norm_nonneg (z - w))] at h5
    constructor
    · intro h
      have h2 := h1.mp h
      rw [h2, sub_self, mul_zero] at key2
      linarith
    · intro h
      apply h1.mpr
      have h3 : -(k * l / 2) * (‖z - w‖ ^ 2 - (1 / k + 1 / l) ^ 2) = 0 := by
        rw [← key2, h]
        norm_num
      have h4 : -(k * l / 2) ≠ 0 :=
        neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hk hl) two_ne_zero)
      have h6 := (mul_eq_zero.mp h3).resolve_left h4
      exact sub_eq_zero.mp h6
  · rw [hn z]
    generalize 1 / k = a at hka
    linear_combination hka

/-- Descartes' rule. Four circles have the places `z`, which are their centres, and the bends `k`. A bend is
1 over the radius; a ring around the others has a negative one. No bend is 0, so there is no straight
line among them. Two circles touch when the distance of their places is `|1 / k i + 1 / k j|`: the sum of
the radii for two circles side by side, and the difference when one is a ring around the other. When each
of the four touches each other one, the square of the sum of the bends is twice the sum of their squares. -/
theorem Descartes.rule (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) :
    (∑ i, k i) ^ 2 = 2 * ∑ i, k i ^ 2 := by
  have main : ∀ (k x y b : Fin 4 → ℝ),
      (∀ i j, x i * x j + y i * y j - (k i * b j + k j * b i) / 2 =
        if i = j then (1 : ℝ) else -1) →
      (∑ i, k i) ^ 2 = 2 * ∑ i, k i ^ 2 := by
    intro k x y b h
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i => ![x i, y i, k i, b i]
    let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![fun i => (2 * x i - ∑ l, x l) / 4, fun i => (2 * y i - ∑ l, y l) / 4,
        fun i => -(2 * b i - ∑ l, b l) / 8, fun i => -(2 * k i - ∑ l, k l) / 8]
    have e : ∀ i j, (A * B) i j =
        (2 * (x i * x j + y i * y j - (k i * b j + k j * b i) / 2) -
          ((x i * x 0 + y i * y 0 - (k i * b 0 + k 0 * b i) / 2) +
           (x i * x 1 + y i * y 1 - (k i * b 1 + k 1 * b i) / 2) +
           (x i * x 2 + y i * y 2 - (k i * b 2 + k 2 * b i) / 2) +
           (x i * x 3 + y i * y 3 - (k i * b 3 + k 3 * b i) / 2))) / 4 := by
      intro i j
      have e1 : (A * B) i j =
          x i * ((2 * x j - ∑ l, x l) / 4) + y i * ((2 * y j - ∑ l, y l) / 4) +
          k i * (-(2 * b j - ∑ l, b l) / 8) + b i * (-(2 * k j - ∑ l, k l) / 8) := by
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        rfl
      rw [e1]
      simp only [Fin.sum_univ_four]
      ring
    have s : ∀ i : Fin 4, (if i = 0 then (1 : ℝ) else -1) + (if i = 1 then (1 : ℝ) else -1) +
        (if i = 2 then (1 : ℝ) else -1) + (if i = 3 then (1 : ℝ) else -1) = -2 := by
      intro i
      fin_cases i <;> norm_num
    have hAB : A * B = 1 := by
      ext i j
      rw [e i j, h i j, h i 0, h i 1, h i 2, h i 3, s i, Matrix.one_apply]
      split_ifs <;> norm_num
    have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
    have h32 : (B * A) 3 2 = 0 := by
      rw [hBA]
      exact Matrix.one_apply_ne (by decide)
    have e2 : (B * A) 3 2 =
        (-(2 * k 0 - ∑ l, k l) / 8) * k 0 + (-(2 * k 1 - ∑ l, k l) / 8) * k 1 +
        (-(2 * k 2 - ∑ l, k l) / 8) * k 2 + (-(2 * k 3 - ∑ l, k l) / 8) * k 3 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      rfl
    rw [e2] at h32
    simp only [Fin.sum_univ_four] at h32 ⊢
    linear_combination 8 * h32
  apply main k (fun i => k i * (z i).re) (fun i => k i * (z i).im)
    (fun i => k i * ‖z i‖ ^ 2 - 1 / k i)
  intro i j
  split_ifs with hij
  · subst hij
    have h2 := (Descartes.product (k i) (k i) (z i) (z i) (hk i) (hk i)).2
    linear_combination h2
  · have h2 := (Descartes.product (k i) (k j) (z i) (z j) (hk i) (hk j)).1.mp (ht i j hij)
    linear_combination h2

/-- The same rule for the places: it holds for each bend times its place, as complex numbers. -/
theorem Descartes.rule_places (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) :
    (∑ i, k i * z i) ^ 2 = 2 * ∑ i, (k i * z i) ^ 2 := by
  have main : ∀ (k x y b : Fin 4 → ℝ),
      (∀ i j, x i * x j + y i * y j - (k i * b j + k j * b i) / 2 =
        if i = j then (1 : ℝ) else -1) →
      (2 * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 = 4) ∧
      (2 * ∑ i, y i ^ 2 - (∑ i, y i) ^ 2 = 4) ∧
      (2 * ∑ i, x i * y i - (∑ i, x i) * (∑ i, y i) = 0) := by
    intro k x y b h
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i => ![x i, y i, k i, b i]
    let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![fun i => (2 * x i - ∑ l, x l) / 4, fun i => (2 * y i - ∑ l, y l) / 4,
        fun i => -(2 * b i - ∑ l, b l) / 8, fun i => -(2 * k i - ∑ l, k l) / 8]
    have e : ∀ i j, (A * B) i j =
        (2 * (x i * x j + y i * y j - (k i * b j + k j * b i) / 2) -
          ((x i * x 0 + y i * y 0 - (k i * b 0 + k 0 * b i) / 2) +
           (x i * x 1 + y i * y 1 - (k i * b 1 + k 1 * b i) / 2) +
           (x i * x 2 + y i * y 2 - (k i * b 2 + k 2 * b i) / 2) +
           (x i * x 3 + y i * y 3 - (k i * b 3 + k 3 * b i) / 2))) / 4 := by
      intro i j
      have e1 : (A * B) i j =
          x i * ((2 * x j - ∑ l, x l) / 4) + y i * ((2 * y j - ∑ l, y l) / 4) +
          k i * (-(2 * b j - ∑ l, b l) / 8) + b i * (-(2 * k j - ∑ l, k l) / 8) := by
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        rfl
      rw [e1]
      simp only [Fin.sum_univ_four]
      ring
    have s : ∀ i : Fin 4, (if i = 0 then (1 : ℝ) else -1) + (if i = 1 then (1 : ℝ) else -1) +
        (if i = 2 then (1 : ℝ) else -1) + (if i = 3 then (1 : ℝ) else -1) = -2 := by
      intro i
      fin_cases i <;> norm_num
    have hAB : A * B = 1 := by
      ext i j
      rw [e i j, h i j, h i 0, h i 1, h i 2, h i 3, s i, Matrix.one_apply]
      split_ifs <;> norm_num
    have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
    have h00 : (B * A) 0 0 = 1 := by
      rw [hBA]
      exact Matrix.one_apply_eq 0
    have h11 : (B * A) 1 1 = 1 := by
      rw [hBA]
      exact Matrix.one_apply_eq 1
    have h01 : (B * A) 0 1 = 0 := by
      rw [hBA]
      exact Matrix.one_apply_ne (by decide)
    have e00 : (B * A) 0 0 =
        ((2 * x 0 - ∑ l, x l) / 4) * x 0 + ((2 * x 1 - ∑ l, x l) / 4) * x 1 +
        ((2 * x 2 - ∑ l, x l) / 4) * x 2 + ((2 * x 3 - ∑ l, x l) / 4) * x 3 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      rfl
    have e11 : (B * A) 1 1 =
        ((2 * y 0 - ∑ l, y l) / 4) * y 0 + ((2 * y 1 - ∑ l, y l) / 4) * y 1 +
        ((2 * y 2 - ∑ l, y l) / 4) * y 2 + ((2 * y 3 - ∑ l, y l) / 4) * y 3 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      rfl
    have e01 : (B * A) 0 1 =
        ((2 * x 0 - ∑ l, x l) / 4) * y 0 + ((2 * x 1 - ∑ l, x l) / 4) * y 1 +
        ((2 * x 2 - ∑ l, x l) / 4) * y 2 + ((2 * x 3 - ∑ l, x l) / 4) * y 3 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      rfl
    rw [e00] at h00
    rw [e11] at h11
    rw [e01] at h01
    simp only [Fin.sum_univ_four] at h00 h11 h01 ⊢
    refine ⟨?_, ?_, ?_⟩
    · linear_combination 4 * h00
    · linear_combination 4 * h11
    · linear_combination 4 * h01
  have fin : ∀ x y : Fin 4 → ℝ,
      (2 * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2 = 4) →
      (2 * ∑ i, y i ^ 2 - (∑ i, y i) ^ 2 = 4) →
      (2 * ∑ i, x i * y i - (∑ i, x i) * (∑ i, y i) = 0) →
      (∑ i, ((x i : ℂ) + (y i : ℂ) * Complex.I)) ^ 2 =
        2 * ∑ i, ((x i : ℂ) + (y i : ℂ) * Complex.I) ^ 2 := by
    intro x y hx hy hxy
    have hx' : 2 * ∑ i, (x i : ℂ) ^ 2 - (∑ i, (x i : ℂ)) ^ 2 = 4 := by
      exact_mod_cast hx
    have hy' : 2 * ∑ i, (y i : ℂ) ^ 2 - (∑ i, (y i : ℂ)) ^ 2 = 4 := by
      exact_mod_cast hy
    have hxy' : 2 * ∑ i, (x i : ℂ) * (y i : ℂ) - (∑ i, (x i : ℂ)) * (∑ i, (y i : ℂ)) = 0 := by
      exact_mod_cast hxy
    simp only [Fin.sum_univ_four] at hx' hy' hxy' ⊢
    linear_combination -hx' - Complex.I ^ 2 * hy' - 2 * Complex.I * hxy' - 4 * Complex.I_sq
  have hG : ∀ i j, (k i * (z i).re) * (k j * (z j).re) + (k i * (z i).im) * (k j * (z j).im) -
      (k i * (k j * ‖z j‖ ^ 2 - 1 / k j) + k j * (k i * ‖z i‖ ^ 2 - 1 / k i)) / 2 =
        if i = j then (1 : ℝ) else -1 := by
    intro i j
    split_ifs with hij
    · subst hij
      have h2 := (Descartes.product (k i) (k i) (z i) (z i) (hk i) (hk i)).2
      linear_combination h2
    · have h2 := (Descartes.product (k i) (k j) (z i) (z j) (hk i) (hk j)).1.mp (ht i j hij)
      linear_combination h2
  obtain ⟨hx, hy, hxy⟩ := main k (fun i => k i * (z i).re) (fun i => k i * (z i).im)
    (fun i => k i * ‖z i‖ ^ 2 - 1 / k i) hG
  have hz : ∀ i, (k i : ℂ) * z i =
      ((k i * (z i).re : ℝ) : ℂ) + ((k i * (z i).im : ℝ) : ℂ) * Complex.I := by
    intro i
    push_cast
    linear_combination (-(k i : ℂ)) * Complex.re_add_im (z i)
  have hfin := fin (fun i => k i * (z i).re) (fun i => k i * (z i).im) hx hy hxy
  have s1 : ∑ i, (k i : ℂ) * z i =
      ∑ i, (((k i * (z i).re : ℝ) : ℂ) + ((k i * (z i).im : ℝ) : ℂ) * Complex.I) :=
    Finset.sum_congr rfl fun i _ => hz i
  have s2 : ∑ i, ((k i : ℂ) * z i) ^ 2 =
      ∑ i, (((k i * (z i).re : ℝ) : ℂ) + ((k i * (z i).im : ℝ) : ℂ) * Complex.I) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hz i]
  rw [s1, s2]
  exact hfin

/-- `Descartes.rule` and `Descartes.rule_places` without `hk`: where Lean reads `1 / 0` as 0, two points
between two circles would count as circles. -/
theorem Descartes.rule_flat :
    (¬ ∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) →
      (∑ i, k i) ^ 2 = 2 * ∑ i, k i ^ 2) ∧
    ¬ ∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) →
      (∑ i, k i * z i) ^ 2 = 2 * ∑ i, (k i * z i) ^ 2 := by
  have ht : ∀ i j : Fin 4, i ≠ j →
      ‖(![1, 1, 0, 0] : Fin 4 → ℂ) i - (![1, 1, 0, 0] : Fin 4 → ℂ) j‖ =
        |1 / (![1, -1, 0, 0] : Fin 4 → ℝ) i + 1 / (![1, -1, 0, 0] : Fin 4 → ℝ) j| := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | norm_num
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h ![1, -1, 0, 0] ![1, 1, 0, 0] ht
    simp only [Fin.sum_univ_four] at h1
    norm_num at h1
  · have h1 := h ![1, -1, 0, 0] ![1, 1, 0, 0] ht
    simp only [Fin.sum_univ_four] at h1
    norm_num at h1

/-- The same two without `ht`: four circles of bend 1, all at the place 1. -/
theorem Descartes.rule_apart :
    (¬ ∀ (k : Fin 4 → ℝ) (_ : Fin 4 → ℂ), (∀ i, k i ≠ 0) → (∑ i, k i) ^ 2 = 2 * ∑ i, k i ^ 2) ∧
    ¬ ∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i, k i ≠ 0) →
      (∑ i, k i * z i) ^ 2 = 2 * ∑ i, (k i * z i) ^ 2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => by norm_num)
    simp only [Fin.sum_univ_four] at h1
    norm_num at h1
  · have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => by norm_num)
    simp only [Fin.sum_univ_four] at h1
    norm_num at h1

/-- The fourth bend is the sum of the three others, plus or minus twice a square root. -/
theorem Descartes.two_answers (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) :
    (k 3 - (k 0 + k 1 + k 2)) ^ 2 = 4 * (k 0 * k 1 + k 1 * k 2 + k 2 * k 0) := by
  have h := Descartes.rule k z hk ht
  simp only [Fin.sum_univ_four] at h
  linear_combination -h

/-- The other circle. Four circles touch each other, and no bend is 0. Take away circle `i`. A circle with
bend `l` and place `w` touches the three that are left exactly when it is circle `i` again, or the one
other circle: its bend is twice the sum of the three bends minus the old one, and its bend times its
place follows the same rule. When that gives bend 0, the other one is a straight line and no circle, and
only circle `i` touches the three. (`2 * ∑ j, k j - 3 * k i` is twice the sum of the three others minus
`k i`.) -/
theorem Descartes.other_circle (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|)
    (i : Fin 4) (l : ℝ) (w : ℂ) :
    (∀ j, j ≠ i → ‖w - z j‖ = |1 / l + 1 / k j|) ↔
      (l = k i ∧ w = z i) ∨
        (l = 2 * ∑ j, k j - 3 * k i ∧ l * w = 2 * ∑ j, k j * z j - 3 * (k i * z i)) := by
  have hn : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    intro u
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have R1 : ∀ (r : ℝ) (u : ℂ), ((r : ℂ) * u).re = r * u.re := by
    intro r u
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have R2 : ∀ (r : ℝ) (u : ℂ), ((r : ℂ) * u).im = r * u.im := by
    intro r u
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have D1 : ∀ S a : ℂ, (2 * S - 3 * a).re = 2 * S.re - 3 * a.re := by
    intro S a
    simp
  have D2 : ∀ S a : ℂ, (2 * S - 3 * a).im = 2 * S.im - 3 * a.im := by
    intro S a
    simp
  have s0 : ∀ i : Fin 4, (if i = 0 then (1 : ℝ) else -1) + (if i = 1 then (1 : ℝ) else -1) +
      (if i = 2 then (1 : ℝ) else -1) + (if i = 3 then (1 : ℝ) else -1) = -2 := by
    intro i
    fin_cases i <;> norm_num
  have sumL : ∀ (i : Fin 4) (g p : Fin 4 → ℝ) (s : ℝ), (∀ j, j ≠ i → g j = s) →
      (∑ j, g j = 3 * s + g i) ∧
      ∑ j, (2 * g j - ∑ l, g l) / 4 * p j =
        -(s + g i) / 4 * ∑ j, p j + (g i - s) / 2 * p i := by
    intro i g p s h
    have hj : ∀ j, g j = s + (if j = i then g i - s else 0) := by
      intro j
      by_cases hji : j = i
      · rw [ite_eq_left hji, hji]
        ring
      · rw [ite_eq_right hji, h j hji, add_zero]
    have hs : ∑ l, g l = 4 * s + (g i - s) := by
      calc ∑ l, g l = ∑ l, (s + (if l = i then g i - s else 0)) :=
            Finset.sum_congr rfl fun j _ => hj j
        _ = 4 * s + (g i - s) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
            simp
    refine ⟨by rw [hs]; ring, ?_⟩
    calc ∑ j, (2 * g j - ∑ l, g l) / 4 * p j
        = ∑ j, (-(s + g i) / 4 * p j + (if j = i then (g i - s) / 2 * p i else 0)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hs]
          by_cases hji : j = i
          · rw [ite_eq_left hji, hji]
            ring
          · rw [ite_eq_right hji, h j hji]
            ring
      _ = -(s + g i) / 4 * ∑ j, p j + (g i - s) / 2 * p i := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum,
            ite_eq_left (Finset.mem_univ i)]
  have main : ∀ (k x y b : Fin 4 → ℝ),
      (∀ i j, x i * x j + y i * y j - (k i * b j + k j * b i) / 2 =
        if i = j then (1 : ℝ) else -1) →
      ∀ (X Y K B' : ℝ) (g : Fin 4 → ℝ) (s : ℝ) (i : Fin 4),
        (∀ j, X * x j + Y * y j - (K * b j + k j * B') / 2 = g j) →
        (∀ j, j ≠ i → g j = s) →
        X = -(s + g i) / 4 * ∑ j, x j + (g i - s) / 2 * x i ∧
        Y = -(s + g i) / 4 * ∑ j, y j + (g i - s) / 2 * y i ∧
        K = -(s + g i) / 4 * ∑ j, k j + (g i - s) / 2 * k i ∧
        X * X + Y * Y - K * B' =
          -(s + g i) / 4 * (3 * s + g i) + (g i - s) / 2 * g i := by
    intro k x y b h X Y K B' g s i hg hs
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i => ![x i, y i, k i, b i]
    let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![fun i => (2 * x i - ∑ l, x l) / 4, fun i => (2 * y i - ∑ l, y l) / 4,
        fun i => -(2 * b i - ∑ l, b l) / 8, fun i => -(2 * k i - ∑ l, k l) / 8]
    have e : ∀ i j, (A * B) i j =
        (2 * (x i * x j + y i * y j - (k i * b j + k j * b i) / 2) -
          ((x i * x 0 + y i * y 0 - (k i * b 0 + k 0 * b i) / 2) +
           (x i * x 1 + y i * y 1 - (k i * b 1 + k 1 * b i) / 2) +
           (x i * x 2 + y i * y 2 - (k i * b 2 + k 2 * b i) / 2) +
           (x i * x 3 + y i * y 3 - (k i * b 3 + k 3 * b i) / 2))) / 4 := by
      intro i j
      have e1 : (A * B) i j =
          x i * ((2 * x j - ∑ l, x l) / 4) + y i * ((2 * y j - ∑ l, y l) / 4) +
          k i * (-(2 * b j - ∑ l, b l) / 8) + b i * (-(2 * k j - ∑ l, k l) / 8) := by
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        rfl
      rw [e1]
      simp only [Fin.sum_univ_four]
      ring
    have hAB : A * B = 1 := by
      ext i j
      rw [e i j, h i j, h i 0, h i 1, h i 2, h i 3, s0 i, Matrix.one_apply]
      split_ifs <;> norm_num
    have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
    have F : ∀ (u : Fin 4 → ℝ) (m : Fin 4),
        ∑ j, (∑ a, u a * B a j) * A j m = u m := by
      intro u m
      have E2 : Matrix.vecMul (Matrix.vecMul u B) A = u := by
        rw [Matrix.vecMul_vecMul, hBA, Matrix.vecMul_one]
      exact congrFun E2 m
    have c : ∀ j, X * ((2 * x j - ∑ l, x l) / 4) + Y * ((2 * y j - ∑ l, y l) / 4) +
        K * (-(2 * b j - ∑ l, b l) / 8) + B' * (-(2 * k j - ∑ l, k l) / 8) =
        (2 * g j - ∑ l, g l) / 4 := by
      intro j
      simp only [Fin.sum_univ_four]
      linear_combination (1 / 2) * hg j - (1 / 4) * (hg 0 + hg 1 + hg 2 + hg 3)
    have G : ∀ m, ∑ j, (2 * g j - ∑ l, g l) / 4 * A j m =
        (![X, Y, K, B'] : Fin 4 → ℝ) m := by
      intro m
      rw [← F ![X, Y, K, B'] m]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : ∑ a, (![X, Y, K, B'] : Fin 4 → ℝ) a * B a j =
          X * ((2 * x j - ∑ l, x l) / 4) + Y * ((2 * y j - ∑ l, y l) / 4) +
          K * (-(2 * b j - ∑ l, b l) / 8) + B' * (-(2 * k j - ∑ l, k l) / 8) := by
        rw [Fin.sum_univ_four]
        rfl
      rw [e1, c j]
    have gX : ∑ j, (2 * g j - ∑ l, g l) / 4 * x j = X := G 0
    have gY : ∑ j, (2 * g j - ∑ l, g l) / 4 * y j = Y := G 1
    have gK : ∑ j, (2 * g j - ∑ l, g l) / 4 * k j = K := G 2
    have gB : ∑ j, (2 * g j - ∑ l, g l) / 4 * b j = B' := G 3
    have N : ∀ c : Fin 4 → ℝ, ∑ j, c j * x j = X → ∑ j, c j * y j = Y →
        ∑ j, c j * k j = K → ∑ j, c j * b j = B' →
        X * X + Y * Y - K * B' = ∑ j, c j * g j := by
      intro c h1 h2 h3 h4
      simp only [Fin.sum_univ_four] at h1 h2 h3 h4 ⊢
      linear_combination (-X) * h1 - Y * h2 + (B' / 2) * h3 + (K / 2) * h4 +
        c 0 * hg 0 + c 1 * hg 1 + c 2 * hg 2 + c 3 * hg 3
    have hN : X * X + Y * Y - K * B' = ∑ j, (2 * g j - ∑ l, g l) / 4 * g j :=
      N (fun j => (2 * g j - ∑ l, g l) / 4) gX gY gK gB
    refine ⟨gX.symm.trans (sumL i g x s hs).2, gY.symm.trans (sumL i g y s hs).2,
      gK.symm.trans (sumL i g k s hs).2, ?_⟩
    rw [hN, (sumL i g g s hs).2, (sumL i g g s hs).1]
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → ℝ, ∀ j, x j = k j * (z j).re :=
    ⟨fun j => k j * (z j).re, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → ℝ, ∀ j, y j = k j * (z j).im :=
    ⟨fun j => k j * (z j).im, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → ℝ, ∀ j, b j = k j * ‖z j‖ ^ 2 - 1 / k j :=
    ⟨fun j => k j * ‖z j‖ ^ 2 - 1 / k j, fun _ => rfl⟩
  have hG : ∀ i j, x i * x j + y i * y j - (k i * b j + k j * b i) / 2 =
      if i = j then (1 : ℝ) else -1 := by
    intro i j
    simp only [hx, hy, hb]
    split_ifs with hij
    · subst hij
      have h2 := (Descartes.product (k i) (k i) (z i) (z i) (hk i) (hk i)).2
      linear_combination h2
    · have h2 := (Descartes.product (k i) (k j) (z i) (z j) (hk i) (hk j)).1.mp (ht i j hij)
      linear_combination h2
  have hsre : (∑ j, (k j : ℂ) * z j).re = ∑ j, x j := by
    simp only [Fin.sum_univ_four, Complex.add_re, R1, hx]
  have hsim : (∑ j, (k j : ℂ) * z j).im = ∑ j, y j := by
    simp only [Fin.sum_univ_four, Complex.add_im, R2, hy]
  have hC : ((l : ℂ) * w = 2 * ∑ j, (k j : ℂ) * z j - 3 * ((k i : ℂ) * z i)) ↔
      (l * w.re = 2 * ∑ j, x j - 3 * x i ∧ l * w.im = 2 * ∑ j, y j - 3 * y i) := by
    rw [Complex.ext_iff, D1, D2, hsre, hsim, R1, R2, R1, R2, hx i, hy i]
  constructor
  · intro h
    by_cases hl : l = 0
    · exfalso
      have h0 : ∀ j, j ≠ i →
          w.re * x j + w.im * y j - (1 * b j + k j * ‖w‖ ^ 2) / 2 = 0 := by
        intro j hj
        have h1 := h j hj
        rw [hl, div_zero, zero_add] at h1
        have h2 : ‖w - z j‖ ^ 2 = (1 / k j) ^ 2 := by rw [h1, sq_abs]
        have hka : k j * (1 / k j) = 1 := mul_one_div_cancel (hk j)
        rw [hx, hy, hb]
        obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / k j := ⟨_, rfl⟩
        rw [← ha] at hka h2 ⊢
        simp only [hn, Complex.sub_re, Complex.sub_im] at h2 ⊢
        linear_combination (-(k j) / 2) * h2 - (a / 2) * hka
      obtain ⟨g, hg⟩ : ∃ g : Fin 4 → ℝ, ∀ j,
          w.re * x j + w.im * y j - (1 * b j + k j * ‖w‖ ^ 2) / 2 = g j :=
        ⟨fun j => w.re * x j + w.im * y j - (1 * b j + k j * ‖w‖ ^ 2) / 2, fun _ => rfl⟩
      obtain ⟨_, _, h3, h4⟩ := main k x y b hG w.re w.im 1 (‖w‖ ^ 2) g 0 i hg
        (fun j hj => (hg j).symm.trans (h0 j hj))
      rw [hn] at h4
      have h5 : g i * g i = 0 := by linear_combination (-4) * h4
      have h6 : g i = 0 := mul_self_eq_zero.mp h5
      rw [h6] at h3
      have h7 : (1 : ℝ) = 0 := by linear_combination h3
      exact one_ne_zero h7
    · have hP : ∀ j, j ≠ i → (l * w.re) * x j + (l * w.im) * y j -
          (l * b j + k j * (l * ‖w‖ ^ 2 - 1 / l)) / 2 = -1 := by
        intro j hj
        rw [hx, hy, hb]
        exact (Descartes.product l (k j) w (z j) hl (hk j)).1.mp (h j hj)
      have hQ := (Descartes.product l l w w hl hl).2
      obtain ⟨g, hg⟩ : ∃ g : Fin 4 → ℝ, ∀ j, (l * w.re) * x j + (l * w.im) * y j -
          (l * b j + k j * (l * ‖w‖ ^ 2 - 1 / l)) / 2 = g j :=
        ⟨fun j => (l * w.re) * x j + (l * w.im) * y j -
          (l * b j + k j * (l * ‖w‖ ^ 2 - 1 / l)) / 2, fun _ => rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := main k x y b hG (l * w.re) (l * w.im) l
        (l * ‖w‖ ^ 2 - 1 / l) g (-1) i hg (fun j hj => (hg j).symm.trans (hP j hj))
      have h5 : (g i - 1) * (g i + 7) = 0 := by linear_combination 4 * hQ - 4 * h4
      rcases mul_eq_zero.mp h5 with h6 | h6
      · left
        have h7 : g i = 1 := by linarith
        rw [h7] at h1 h2 h3
        have h8 : l = k i := by linear_combination h3
        rw [hx i] at h1
        rw [hy i] at h2
        refine ⟨h8, Complex.ext ?_ ?_⟩
        · apply mul_left_cancel₀ hl
          linear_combination h1 - (z i).re * h8
        · apply mul_left_cancel₀ hl
          linear_combination h2 - (z i).im * h8
      · right
        have h7 : g i = -7 := by linarith
        rw [h7] at h1 h2 h3
        exact ⟨by linear_combination h3,
          hC.mpr ⟨by linear_combination h1, by linear_combination h2⟩⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · intro j hj
      rw [h1, h2]
      exact ht i j (Ne.symm hj)
    · obtain ⟨h3, h4⟩ := hC.mp h2
      have r : ∀ j, (x j * x 0 + y j * y 0 - (k j * b 0 + k 0 * b j) / 2) +
          (x j * x 1 + y j * y 1 - (k j * b 1 + k 1 * b j) / 2) +
          (x j * x 2 + y j * y 2 - (k j * b 2 + k 2 * b j) / 2) +
          (x j * x 3 + y j * y 3 - (k j * b 3 + k 3 * b j) / 2) = -2 := by
        intro j
        rw [hG j 0, hG j 1, hG j 2, hG j 3]
        exact s0 j
      have hii := hG i i
      rw [ite_eq_left rfl] at hii
      have hN : (2 * ∑ j, x j - 3 * x i) * (2 * ∑ j, x j - 3 * x i) +
          (2 * ∑ j, y j - 3 * y i) * (2 * ∑ j, y j - 3 * y i) -
          (2 * ∑ j, k j - 3 * k i) * (2 * ∑ j, b j - 3 * b i) = 1 := by
        simp only [Fin.sum_univ_four]
        linear_combination 4 * (r 0 + r 1 + r 2 + r 3) - 12 * r i + 9 * hii
      rw [← h3, ← h4, ← h1] at hN
      have hl : l ≠ 0 := by
        intro h0
        rw [h0] at hN
        have h7 : (0 : ℝ) = 1 := by linear_combination hN
        exact zero_ne_one h7
      have hQ := (Descartes.product l l w w hl hl).2
      have hB : l * ‖w‖ ^ 2 - 1 / l = 2 * ∑ j, b j - 3 * b i := by
        apply mul_left_cancel₀ hl
        linear_combination hN - hQ
      intro j hj
      apply (Descartes.product l (k j) w (z j) hl (hk j)).1.mpr
      have hij := hG j i
      rw [ite_eq_right hj] at hij
      have h5 : (l * w.re) * x j + (l * w.im) * y j -
          (l * b j + k j * (l * ‖w‖ ^ 2 - 1 / l)) / 2 = -1 := by
        rw [hB, h3, h4, h1]
        simp only [Fin.sum_univ_four]
        linear_combination 2 * r j - 3 * hij
      rw [hx, hy, hb] at h5
      exact h5

/-- `Descartes.other_circle` without `hk`: again two points would count as circles. -/
theorem Descartes.other_flat :
    ¬ ∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) →
      ∀ (i : Fin 4) (l : ℝ) (w : ℂ), (∀ j, j ≠ i → ‖w - z j‖ = |1 / l + 1 / k j|) ↔
        (l = k i ∧ w = z i) ∨
          (l = 2 * ∑ j, k j - 3 * k i ∧ l * w = 2 * ∑ j, k j * z j - 3 * (k i * z i)) := by
  intro h
  have h1 := (h (fun _ => 0) (fun _ => 0) (fun i j _ => by simp) 0 0 1).mpr
    (Or.inr ⟨by simp, by simp⟩) 1 (by decide)
  simp at h1

/-- `Descartes.other_circle` without `ht`: four circles of bend 1 at one place. -/
theorem Descartes.other_apart :
    ¬ ∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i, k i ≠ 0) →
      ∀ (i : Fin 4) (l : ℝ) (w : ℂ), (∀ j, j ≠ i → ‖w - z j‖ = |1 / l + 1 / k j|) ↔
        (l = k i ∧ w = z i) ∨
          (l = 2 * ∑ j, k j - 3 * k i ∧ l * w = 2 * ∑ j, k j * z j - 3 * (k i * z i)) := by
  intro h
  have h1 := (h (fun _ => 1) (fun _ => 0) (fun _ => by norm_num) 0 1 0).mpr
    (Or.inl ⟨rfl, rfl⟩) 1 (by decide)
  norm_num at h1

/-- Bends 1, 1, 4 and 12 touch each other, and the swap of the 12 gives bend 0: there is no other circle
then. -/
theorem Descartes.other_line :
    ∃ z : Fin 4 → ℂ,
      (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (![1, 1, 4, 12] : Fin 4 → ℝ) i + 1 / (![1, 1, 4, 12] : Fin 4 → ℝ) j|) ∧
      ∀ (l : ℝ) (w : ℂ), (∀ j, j ≠ 3 → ‖w - z j‖ = |1 / l + 1 / (![1, 1, 4, 12] : Fin 4 → ℝ) j|) →
        l = 12 ∧ w = z 3 := by
  have hn : ∀ (u : ℂ) (r : ℝ), u.re ^ 2 + u.im ^ 2 = r ^ 2 → ‖u‖ = |r| := by
    intro u r h
    have h4 : ‖u‖ ^ 2 = r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      linear_combination h
    have h5 : |‖u‖| = |r| := (sq_eq_sq_iff_abs_eq_abs _ _).mp h4
    rwa [abs_of_nonneg (norm_nonneg u)] at h5
  have hk : ∀ i, (![1, 1, 4, 12] : Fin 4 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num
  have ht : ∀ i j : Fin 4, i ≠ j →
      ‖(![Complex.mk (-1) 0, Complex.mk 1 0, Complex.mk 0 (3 / 4), Complex.mk 0 (5 / 12)] :
          Fin 4 → ℂ) i -
        (![Complex.mk (-1) 0, Complex.mk 1 0, Complex.mk 0 (3 / 4), Complex.mk 0 (5 / 12)] :
          Fin 4 → ℂ) j‖ =
        |1 / (![1, 1, 4, 12] : Fin 4 → ℝ) i + 1 / (![1, 1, 4, 12] : Fin 4 → ℝ) j| := by
    intro i j hij
    refine hn _ _ ?_
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | norm_num [Complex.sub_re, Complex.sub_im]
  refine ⟨![Complex.mk (-1) 0, Complex.mk 1 0, Complex.mk 0 (3 / 4), Complex.mk 0 (5 / 12)],
    ht, ?_⟩
  intro l w h
  rcases (Descartes.other_circle (![1, 1, 4, 12] : Fin 4 → ℝ) _ hk ht 3 l w).mp h with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1.trans (by norm_num), h2⟩
  · exfalso
    have hl : l = 0 := by
      rw [h1, Fin.sum_univ_four]
      norm_num
    rw [hl, Fin.sum_univ_four] at h2
    have h3 := congrArg Complex.im h2
    norm_num [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
      Complex.sub_im] at h3

/-- A first ring that is reduced, which means that no swap lowers its largest bend, has exactly one negative
bend. The programs ask for that, and it follows. -/
theorem Descartes.neg_one (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|)
    (hred : ∀ m, (∀ j, k j ≤ k m) → k m ≤ 2 * ∑ j, k j - 3 * k m) :
    ∃ m, k m < 0 ∧ ∀ j, j ≠ m → 0 < k j := by
  have T : ∀ x y w d : ℤ, 0 < x → 0 < y → x ≤ w → y ≤ w → w ≤ d → d ≤ x + y + w →
      (x + y + w + d) ^ 2 = 2 * (x ^ 2 + y ^ 2 + w ^ 2 + d ^ 2) → False := by
    intro x y w d hx hy hxw hyw hwd hd h
    have e : (x + y + w - d) ^ 2 = 4 * (x * y + y * w + w * x) := by
      linear_combination -h
    have e2 : (x + y + w - d) ^ 2 ≤ (x + y) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e3 : x * x ≤ w * x := mul_le_mul_of_nonneg_right hxw hx.le
    have e4 : y * y ≤ w * y := mul_le_mul_of_nonneg_right hyw hy.le
    have e5 : 0 < x * y := mul_pos hx hy
    nlinarith [sq_nonneg x, sq_nonneg y]
  have Q : ∀ x y u v : ℤ, x ≠ 0 → u ≠ 0 →
      2 * (x + y) * (u + v) = (x - y) ^ 2 + (u - v) ^ 2 → 0 < (x + y) * (u + v) := by
    intro x y u v hx hu h
    by_contra hn
    have hn' : (x + y) * (u + v) ≤ 0 := not_lt.mp hn
    have h0 : (x - y) ^ 2 + (u - v) ^ 2 ≤ 0 := by
      rw [← h, mul_assoc]
      linarith
    have s1 := sq_nonneg (x - y)
    have s2 := sq_nonneg (u - v)
    have e1 : (x - y) ^ 2 = 0 := le_antisymm (by linarith) s1
    have e2 : (u - v) ^ 2 = 0 := le_antisymm (by linarith) s2
    have f1 : x - y = 0 := (pow_eq_zero_iff two_ne_zero).mp e1
    have f2 : u - v = 0 := (pow_eq_zero_iff two_ne_zero).mp e2
    have g1 : y = x := by omega
    have g2 : v = u := by omega
    rw [e1, e2, g1, g2] at h
    have h3 : x * u = 0 := by nlinarith
    exact (mul_ne_zero hx hu) h3
  have key : ∀ a b c d : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      (a + b + c + d) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) →
      a ≤ d → b ≤ d → c ≤ d → d ≤ 2 * (a + b + c + d) - 3 * d →
      0 < a + b ∧ 0 < c + d ∧ 0 < a + c ∧ 0 < b + d ∧ 0 < a + d ∧ 0 < b + c ∧
        (a < 0 ∨ b < 0 ∨ c < 0) := by
    intro a b c d ha hb hc hd h h1 h2 h3 h4
    have P1 := Q a b c d ha hc (by linear_combination h)
    have P2 := Q a c b d ha hb (by linear_combination h)
    have P3 := Q a d b c ha hb (by linear_combination h)
    have R1 : 0 < a + b ∧ 0 < c + d := by
      rcases mul_pos_iff.mp P1 with p | ⟨p, q⟩
      · exact p
      · exfalso
        omega
    have R2 : 0 < a + c ∧ 0 < b + d := by
      rcases mul_pos_iff.mp P2 with p | ⟨p, q⟩
      · exact p
      · exfalso
        omega
    have R3 : 0 < a + d ∧ 0 < b + c := by
      rcases mul_pos_iff.mp P3 with p | ⟨p, q⟩
      · exact p
      · exfalso
        omega
    refine ⟨R1.1, R1.2, R2.1, R2.2, R3.1, R3.2, ?_⟩
    by_contra hn
    have a0 : 0 < a := by omega
    have b0 : 0 < b := by omega
    have c0 : 0 < c := by omega
    rcases le_total a b with u | u
    · rcases le_total b c with v | v
      · exact T a b c d a0 b0 (by omega) v h3 (by omega) (by linear_combination h)
      · exact T a c b d a0 c0 u v h2 (by omega) (by linear_combination h)
    · rcases le_total a c with v | v
      · exact T a b c d a0 b0 v (by omega) h3 (by omega) (by linear_combination h)
      · exact T b c a d b0 c0 u v h1 (by omega) (by linear_combination h)
  have h := Descartes.rule (fun i => (k i : ℝ)) z (fun i => Int.cast_ne_zero.mpr (hk i)) ht
  have h' : (k 0 + k 1 + k 2 + k 3) ^ 2 =
      2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
    simp only [Fin.sum_univ_four] at h
    exact_mod_cast h
  have cs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨m, hm⟩ := Finite.exists_max k
  have hr := hred m hm
  rw [Fin.sum_univ_four] at hr
  have m0 := hm 0
  have m1 := hm 1
  have m2 := hm 2
  have m3 := hm 3
  have fact : 0 < k 0 + k 1 ∧ 0 < k 0 + k 2 ∧ 0 < k 0 + k 3 ∧ 0 < k 1 + k 2 ∧
      0 < k 1 + k 3 ∧ 0 < k 2 + k 3 ∧ (k 0 < 0 ∨ k 1 < 0 ∨ k 2 < 0 ∨ k 3 < 0) := by
    rcases cs m with rfl | rfl | rfl | rfl
    · obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := key (k 1) (k 2) (k 3) (k 0) (hk 1) (hk 2) (hk 3)
        (hk 0) (by linear_combination h') m1 m2 m3 (by linarith)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := key (k 0) (k 2) (k 3) (k 1) (hk 0) (hk 2) (hk 3)
        (hk 1) (by linear_combination h') m0 m2 m3 (by linarith)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := key (k 0) (k 1) (k 3) (k 2) (hk 0) (hk 1) (hk 3)
        (hk 2) (by linear_combination h') m0 m1 m3 (by linarith)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := key (k 0) (k 1) (k 2) (k 3) (hk 0) (hk 1) (hk 2)
        (hk 3) (by linear_combination h') m0 m1 m2 (by linarith)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨p01, p02, p03, p12, p13, p23, hneg⟩ := fact
  have P : ∀ i j : Fin 4, i ≠ j → 0 < k i + k j := by
    intro i j hij
    rcases cs i with rfl | rfl | rfl | rfl <;> rcases cs j with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij
        | omega
  have hex : ∃ i, k i < 0 := by
    rcases hneg with q | q | q | q
    · exact ⟨0, q⟩
    · exact ⟨1, q⟩
    · exact ⟨2, q⟩
    · exact ⟨3, q⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj => ?_⟩
  have hp := P i j (Ne.symm hj)
  omega

/-- The programs take four whole numbers and never see a place. Four whole numbers that pass their test,
Descartes' rule and exactly one negative bend, are always the bends of four circles that touch each
other. -/
theorem Descartes.every_ring (k : Fin 4 → ℤ)
    (hr : (∑ j, k j) ^ 2 = 2 * ∑ j, k j ^ 2) (hn : ∃ m, k m < 0 ∧ ∀ j, j ≠ m → 0 < k j) :
    ∃ z : Fin 4 → ℂ, ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)| := by
  have hnorm : ∀ (u : ℂ) (r : ℝ), u.re ^ 2 + u.im ^ 2 = r ^ 2 → ‖u‖ = |r| := by
    intro u r h
    have h4 : ‖u‖ ^ 2 = r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      linear_combination h
    have h5 : |‖u‖| = |r| := (sq_eq_sq_iff_abs_eq_abs _ _).mp h4
    rwa [abs_of_nonneg (norm_nonneg u)] at h5
  have nrm : ∀ x1 y1 x2 y2 r : ℝ, (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = r ^ 2 →
      ‖(Complex.mk x1 y1) - (Complex.mk x2 y2)‖ = |r| := by
    intro x1 y1 x2 y2 r h
    refine hnorm _ _ ?_
    rw [Complex.sub_re, Complex.sub_im]
    exact h
  have P0 : ∀ k K e x y : ℝ, k * K = 1 → x ^ 2 + y ^ 2 = (k * e + 1) ^ 2 →
      (K * x) ^ 2 + (K * y) ^ 2 = (e + K) ^ 2 := by
    intro k K e x y hk h1
    have A : K * (k * e + 1) = e + K := by linear_combination e * hk
    linear_combination K ^ 2 * h1 + (K * (k * e + 1) + e + K) * A
  have P : ∀ k l K L e x1 y1 x2 y2 : ℝ, k * K = 1 → l * L = 1 →
      x1 ^ 2 + y1 ^ 2 = (k * e + 1) ^ 2 → x2 ^ 2 + y2 ^ 2 = (l * e + 1) ^ 2 →
      x1 * x2 + y1 * y2 = (k * e + 1) * (l * e + 1) - 2 →
      (K * x1 - L * x2) ^ 2 + (K * y1 - L * y2) ^ 2 = (K + L) ^ 2 := by
    intro k l K L e x1 y1 x2 y2 hk hl h1 h2 h3
    have A : K * (k * e + 1) = e + K := by linear_combination e * hk
    have B : L * (l * e + 1) = e + L := by linear_combination e * hl
    linear_combination K ^ 2 * h1 + L ^ 2 * h2 - 2 * K * L * h3 +
      (K * (k * e + 1) + e + K) * A + (L * (l * e + 1) + e + L) * B -
      2 * (L * (l * e + 1)) * A - 2 * (e + K) * B
  have main : ∀ a b c d : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      (a + b + c + d) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) →
      ∃ z0 z1 z2 z3 : ℂ, ‖z0 - z1‖ = |1 / a + 1 / b| ∧ ‖z0 - z2‖ = |1 / a + 1 / c| ∧
        ‖z0 - z3‖ = |1 / a + 1 / d| ∧ ‖z1 - z2‖ = |1 / b + 1 / c| ∧
        ‖z1 - z3‖ = |1 / b + 1 / d| ∧ ‖z2 - z3‖ = |1 / c + 1 / d| := by
    intro a b c d ha hb hc hd H
    have hs : a + b ≠ 0 := by
      intro h0
      have q1 : (a - b) ^ 2 + (c - d) ^ 2 = 0 := by
        linear_combination 2 * (c + d) * h0 - H
      have q2 : (a - b) ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg (c - d)]) (sq_nonneg _)
      have q3 : a - b = 0 := (pow_eq_zero_iff two_ne_zero).mp q2
      exact ha (by linarith)
    obtain ⟨S, hS⟩ : ∃ S : ℝ, (a + b) * S = 1 := ⟨1 / (a + b), mul_one_div_cancel hs⟩
    have he0 : a * (1 / a) = 1 := mul_one_div_cancel ha
    have hB0 : b * (1 / b) = 1 := mul_one_div_cancel hb
    have hC0 : c * (1 / c) = 1 := mul_one_div_cancel hc
    have hD0 : d * (1 / d) = 1 := mul_one_div_cancel hd
    obtain ⟨e, he'⟩ : ∃ e : ℝ, e = 1 / a := ⟨_, rfl⟩
    obtain ⟨B, hB'⟩ : ∃ B : ℝ, B = 1 / b := ⟨_, rfl⟩
    obtain ⟨C, hC'⟩ : ∃ C : ℝ, C = 1 / c := ⟨_, rfl⟩
    obtain ⟨D, hD'⟩ : ∃ D : ℝ, D = 1 / d := ⟨_, rfl⟩
    have he : a * e = 1 := by rw [he']; exact he0
    have hB : b * B = 1 := by rw [hB']; exact hB0
    have hC : c * C = 1 := by rw [hC']; exact hC0
    have hD : d * D = 1 := by rw [hD']; exact hD0
    rw [← he', ← hB', ← hC', ← hD']
    have U1 : (b * e + 1) ^ 2 + (0 : ℝ) ^ 2 = (b * e + 1) ^ 2 := by ring
    have U2 : (c * e + 1 - 2 * a * S) ^ 2 + ((d - c - (a + b)) * S) ^ 2 =
        (c * e + 1) ^ 2 := by
      linear_combination (-4 * S * c) * he + (4 * S * (c + a)) * hS - S ^ 2 * H
    have U3 : (d * e + 1 - 2 * a * S) ^ 2 + ((d - c + (a + b)) * S) ^ 2 =
        (d * e + 1) ^ 2 := by
      linear_combination (-4 * S * d) * he + (4 * S * (d + a)) * hS - S ^ 2 * H
    have U12 : (b * e + 1) * (c * e + 1 - 2 * a * S) + 0 * ((d - c - (a + b)) * S) =
        (b * e + 1) * (c * e + 1) - 2 := by
      linear_combination (-2 * S * b) * he - 2 * hS
    have U13 : (b * e + 1) * (d * e + 1 - 2 * a * S) + 0 * ((d - c + (a + b)) * S) =
        (b * e + 1) * (d * e + 1) - 2 := by
      linear_combination (-2 * S * b) * he - 2 * hS
    have U23 : (c * e + 1 - 2 * a * S) * (d * e + 1 - 2 * a * S) +
        ((d - c - (a + b)) * S) * ((d - c + (a + b)) * S) =
        (c * e + 1) * (d * e + 1) - 2 := by
      linear_combination (-2 * S * (c + d)) * he +
        (2 * S * (c + d + 2 * a) - 2 * ((a + b) * S + 1)) * hS - S ^ 2 * H
    refine ⟨Complex.mk 0 0, Complex.mk (B * (b * e + 1)) (B * 0),
      Complex.mk (C * (c * e + 1 - 2 * a * S)) (C * ((d - c - (a + b)) * S)),
      Complex.mk (D * (d * e + 1 - 2 * a * S)) (D * ((d - c + (a + b)) * S)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine nrm _ _ _ _ _ ?_
      linear_combination P0 b B e _ _ hB U1
    · refine nrm _ _ _ _ _ ?_
      linear_combination P0 c C e _ _ hC U2
    · refine nrm _ _ _ _ _ ?_
      linear_combination P0 d D e _ _ hD U3
    · exact nrm _ _ _ _ _ (P b c B C e _ _ _ _ hB hC U1 U2 U12)
    · exact nrm _ _ _ _ _ (P b d B D e _ _ _ _ hB hD U1 U3 U13)
    · exact nrm _ _ _ _ _ (P c d C D e _ _ _ _ hC hD U2 U3 U23)
  have hk : ∀ i, (k i : ℝ) ≠ 0 := by
    intro i
    obtain ⟨m, hm, hp⟩ := hn
    apply Int.cast_ne_zero.mpr
    by_cases h : i = m
    · rw [h]
      exact ne_of_lt hm
    · exact (hp i h).ne'
  have H : ((k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) + (k 3 : ℝ)) ^ 2 =
      2 * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2 + (k 3 : ℝ) ^ 2) := by
    have h := hr
    simp only [Fin.sum_univ_four] at h
    exact_mod_cast h
  have sw : ∀ (u v : ℂ) (p q : ℝ), ‖u - v‖ = |p + q| → ‖v - u‖ = |q + p| := by
    intro u v p q h
    rw [norm_sub_rev, add_comm]
    exact h
  have cs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨z0, z1, z2, z3, h01, h02, h03, h12, h13, h23⟩ :=
    main (k 0) (k 1) (k 2) (k 3) (hk 0) (hk 1) (hk 2) (hk 3) H
  have h10 := sw _ _ _ _ h01
  have h20 := sw _ _ _ _ h02
  have h30 := sw _ _ _ _ h03
  have h21 := sw _ _ _ _ h12
  have h31 := sw _ _ _ _ h13
  have h32 := sw _ _ _ _ h23
  refine ⟨![z0, z1, z2, z3], ?_⟩
  intro i j hij
  rcases cs i with rfl | rfl | rfl | rfl
  · rcases cs j with rfl | rfl | rfl | rfl
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · exact h03
  · rcases cs j with rfl | rfl | rfl | rfl
    · exact h10
    · exact absurd rfl hij
    · exact h12
    · exact h13
  · rcases cs j with rfl | rfl | rfl | rfl
    · exact h20
    · exact h21
    · exact absurd rfl hij
    · exact h23
  · rcases cs j with rfl | rfl | rfl | rfl
    · exact h30
    · exact h31
    · exact h32
    · exact absurd rfl hij

/-- Swapping the same circle twice changes nothing. -/
theorem Descartes.back {V : Type*} [AddCommGroup V] (σ : (Fin 4 → V) → Fin 4 → Fin 4 → V)
    (hσ : ∀ (q : Fin 4 → V) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (q : Fin 4 → V) (i : Fin 4) : σ (σ q i) i = q := by
  have hs : ∑ l, σ q i l = (3 : ℤ) • ∑ l, q l - (4 : ℤ) • q i := by
    have e : ∀ l, σ q i l =
        q l + (if l = i then (2 : ℤ) • ∑ m, q m - (4 : ℤ) • q i else 0) := by
      intro l
      refine (hσ q i l).trans ?_
      by_cases hl : l = i
      · rw [ite_eq_left hl, ite_eq_left hl, hl]
        module
      · rw [ite_eq_right hl, ite_eq_right hl, add_zero]
    refine (Finset.sum_congr rfl fun l _ => e l).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
    module
  have h1 : σ q i i = (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i :=
    (hσ q i i).trans (ite_eq_left rfl)
  have h2 : σ (σ q i) i i = (2 : ℤ) • ∑ l, σ q i l - (3 : ℤ) • σ q i i :=
    (hσ (σ q i) i i).trans (ite_eq_left rfl)
  funext j
  by_cases hj : j = i
  · rw [hj, h2, hs, h1]
    module
  · exact ((hσ (σ q i) i j).trans (ite_eq_right hj)).trans
      ((hσ q i j).trans (ite_eq_right hj))

/-- Take a row of swaps `i :: w` in which no swap is undone at once. Written in the first four, the circle
that comes in last has a negative number at `i`, where the row began, and none anywhere else. -/
theorem Descartes.first_step {V : Type*} [AddCommGroup V] (σ : (Fin 4 → V) → Fin 4 → Fin 4 → V)
    (hσ : ∀ (q : Fin 4 → V) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (q : Fin 4 → V) (i : Fin 4) (w : List (Fin 4)) (hw : List.IsChain (· ≠ ·) (i :: w)) :
    ∃ a : Fin 4 → ℤ, (i :: w).foldl σ q ((i :: w).getLast (by simp)) = ∑ l, a l • q l ∧
      a i < 0 ∧ ∀ l, l ≠ i → 0 ≤ a l := by
  have cs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ (f : Fin 4 → ℤ) (j n : Fin 4), j ≠ n → (∀ m, 0 ≤ f m ∧ f m ≤ f j) →
      f j ≤ 2 * (f 0 + f 1 + f 2 + f 3) - 3 * f n := by
    intro f j n hjn h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rcases cs j with rfl | rfl | rfl | rfl <;> rcases cs n with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hjn
        | omega
  have main : ∀ (w : List (Fin 4)) (p : Fin 4 → V) (j : Fin 4),
      List.IsChain (· ≠ ·) (j :: w) →
      ∀ A : Fin 4 → Fin 4 → ℤ, (∀ m, p m = ∑ l, A m l • q l) →
      (∀ m, 0 ≤ -(A m i) ∧ -(A m i) ≤ -(A j i)) → A j i < 0 →
      (∀ l, l ≠ i → ∀ m, 0 ≤ A m l ∧ A m l ≤ A j l) →
      ∃ a : Fin 4 → ℤ, w.foldl σ p ((j :: w).getLast (by simp)) = ∑ l, a l • q l ∧
        a i < 0 ∧ ∀ l, l ≠ i → 0 ≤ a l := by
    intro w
    induction w with
    | nil =>
      intro p j _ A h1 h2 h3 h4
      refine ⟨A j, ?_, h3, fun l hl => (h4 l hl j).1⟩
      exact h1 j
    | cons n w ih =>
      intro p j hw A h1 h2 h3 h4
      have hc : j ≠ n ∧ List.IsChain (· ≠ ·) (n :: w) := by
        exact List.isChain_cons_cons.mp hw
      obtain ⟨hjn, hw'⟩ := hc
      obtain ⟨B, hBn, hBm⟩ : ∃ B : Fin 4 → Fin 4 → ℤ,
          (∀ l, B n l = 2 * (A 0 l + A 1 l + A 2 l + A 3 l) - 3 * A n l) ∧
          ∀ m, m ≠ n → ∀ l, B m l = A m l :=
        ⟨fun m l => if m = n then 2 * (A 0 l + A 1 l + A 2 l + A 3 l) - 3 * A n l else A m l,
          fun l => by simp, fun m hm l => by simp [hm]⟩
      have e1 : ∀ m, σ p n m = ∑ l, B m l • q l := by
        intro m
        by_cases hm : m = n
        · have e : σ p n n = (2 : ℤ) • ∑ l, p l - (3 : ℤ) • p n :=
            (hσ p n n).trans (ite_eq_left rfl)
          rw [hm, e]
          simp only [h1, hBn, Fin.sum_univ_four]
          module
        · exact ((hσ p n m).trans (ite_eq_right hm)).trans
            ((h1 m).trans (Finset.sum_congr rfl fun l _ => by rw [hBm m hm l]))
      have k1 : -(A j i) ≤ 2 * (-(A 0 i) + -(A 1 i) + -(A 2 i) + -(A 3 i)) - 3 * (-(A n i)) :=
        key (fun m => -(A m i)) j n hjn h2
      have b1 := hBn i
      have g2 : ∀ m, 0 ≤ -(B m i) ∧ -(B m i) ≤ -(B n i) := by
        intro m
        by_cases hm : m = n
        · rw [hm, b1]
          constructor <;> omega
        · have h5 := h2 m
          rw [hBm m hm i, b1]
          constructor <;> omega
      have g3 : B n i < 0 := by
        rw [b1]
        omega
      have g4 : ∀ l, l ≠ i → ∀ m, 0 ≤ B m l ∧ B m l ≤ B n l := by
        intro l hl m
        have k2 : A j l ≤ 2 * (A 0 l + A 1 l + A 2 l + A 3 l) - 3 * A n l :=
          key (fun m => A m l) j n hjn (h4 l hl)
        have h6 := h4 l hl j
        have b2 := hBn l
        by_cases hm : m = n
        · rw [hm, b2]
          constructor <;> omega
        · have h5 := h4 l hl m
          rw [hBm m hm l, b2]
          constructor <;> omega
      have r := ih (σ p n) n hw' B e1 g2 g3 g4
      exact r
  obtain ⟨A, hAi, hAm⟩ : ∃ A : Fin 4 → Fin 4 → ℤ,
      (∀ l, A i l = if l = i then (-1 : ℤ) else 2) ∧
      ∀ m, m ≠ i → ∀ l, A m l = if l = m then (1 : ℤ) else 0 :=
    ⟨fun m l => if m = i then (if l = i then (-1 : ℤ) else 2) else (if l = m then (1 : ℤ) else 0),
      fun l => by simp, fun m hm l => by simp [hm]⟩
  have aii : A i i = -1 := (hAi i).trans (ite_eq_left rfl)
  have ami : ∀ m, m ≠ i → A m i = 0 := fun m hm =>
    (hAm m hm i).trans (ite_eq_right (Ne.symm hm))
  have e1 : ∀ m, σ q i m = ∑ l, A m l • q l := by
    intro m
    by_cases hm : m = i
    · have e : σ q i i = (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i :=
        (hσ q i i).trans (ite_eq_left rfl)
      have e2 : ∀ l, A i l • q l =
          (2 : ℤ) • q l + (if l = i then (-3 : ℤ) • q i else 0) := by
        intro l
        rw [hAi l]
        by_cases hl : l = i
        · rw [ite_eq_left hl, ite_eq_left hl, hl]
          module
        · rw [ite_eq_right hl, ite_eq_right hl, add_zero]
      have hs : ∑ l, (2 : ℤ) • q l = (2 : ℤ) • ∑ l, q l := by
        simp only [Fin.sum_univ_four]
        module
      have e3 : ∑ l, A i l • q l = (2 : ℤ) • ∑ l, q l + (-3 : ℤ) • q i := by
        refine (Finset.sum_congr rfl fun l _ => e2 l).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), hs]
      rw [hm, e, e3]
      module
    · have e3 : ∑ l, A m l • q l = q m := by
        have e2 : ∀ l, A m l • q l = if l = m then q m else 0 := by
          intro l
          rw [hAm m hm l]
          by_cases hl : l = m
          · rw [ite_eq_left hl, ite_eq_left hl, hl, one_smul]
          · rw [ite_eq_right hl, ite_eq_right hl, zero_smul]
        refine (Finset.sum_congr rfl fun l _ => e2 l).trans ?_
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ m)]
      exact ((hσ q i m).trans (ite_eq_right hm)).trans e3.symm
  have g2 : ∀ m, 0 ≤ -(A m i) ∧ -(A m i) ≤ -(A i i) := by
    intro m
    by_cases hm : m = i
    · rw [hm, aii]
      constructor <;> omega
    · rw [ami m hm, aii]
      constructor <;> omega
  have g3 : A i i < 0 := by
    rw [aii]
    omega
  have g4 : ∀ l, l ≠ i → ∀ m, 0 ≤ A m l ∧ A m l ≤ A i l := by
    intro l hl m
    have ail : A i l = 2 := (hAi l).trans (ite_eq_right hl)
    by_cases hm : m = i
    · rw [hm, ail]
      constructor <;> omega
    · rw [hAm m hm l, ail]
      split_ifs <;> constructor <;> omega
  have r := main w (σ q i) i hw A e1 g2 g3 g4
  exact r

/-- So two different rows of swaps never bring in the same circle, as long as no swap is undone at once and
the first four are independent: only zeros add up to nothing. -/
theorem Descartes.two_paths {V : Type*} [AddCommGroup V] (σ : (Fin 4 → V) → Fin 4 → Fin 4 → V)
    (hσ : ∀ (q : Fin 4 → V) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (q : Fin 4 → V) (hq : ∀ a : Fin 4 → ℤ, ∑ l, a l • q l = 0 → a = 0)
    (i i' : Fin 4) (w w' : List (Fin 4)) (hw : List.IsChain (· ≠ ·) (i :: w)) (hw' : List.IsChain (· ≠ ·) (i' :: w'))
    (h : (i :: w).foldl σ q ((i :: w).getLast (by simp)) = (i' :: w').foldl σ q ((i' :: w').getLast (by simp))) :
    i :: w = i' :: w' := by
  have uniq : ∀ q : Fin 4 → V, (∀ a : Fin 4 → ℤ, ∑ l, a l • q l = 0 → a = 0) →
      ∀ a b : Fin 4 → ℤ, ∑ l, a l • q l = ∑ l, b l • q l → a = b := by
    intro q hq a b e
    have h0 : ∑ l, (a l - b l) • q l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [e, sub_self]
    have h1 := hq (fun l => a l - b l) h0
    funext l
    have h6 : a l - b l = 0 := congrFun h1 l
    omega
  have ind : ∀ (q : Fin 4 → V) (i : Fin 4),
      (∀ a : Fin 4 → ℤ, ∑ l, a l • q l = 0 → a = 0) →
      ∀ a : Fin 4 → ℤ, ∑ l, a l • σ q i l = 0 → a = 0 := by
    intro q i hq a ha
    have e1 : ∀ l, a l • σ q i l = a l • q l +
        (if l = i then a i • ((2 : ℤ) • ∑ m, q m - (4 : ℤ) • q i) else 0) := by
      intro l
      by_cases hl : l = i
      · have e : σ q i l = (2 : ℤ) • ∑ m, q m - (3 : ℤ) • q i :=
          (hσ q i l).trans (ite_eq_left hl)
        rw [e, ite_eq_left hl, hl]
        module
      · have e : σ q i l = q l := (hσ q i l).trans (ite_eq_right hl)
        rw [e, ite_eq_right hl, add_zero]
    have s1 : ∑ l, a l • σ q i l =
        ∑ l, a l • q l + a i • ((2 : ℤ) • ∑ m, q m - (4 : ℤ) • q i) := by
      refine (Finset.sum_congr rfl fun l _ => e1 l).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
    have e2 : ∀ l, (a l + 2 * a i + (if l = i then -4 * a i else 0)) • q l =
        a l • q l + (2 * a i) • q l + (if l = i then (-4 * a i) • q i else 0) := by
      intro l
      by_cases hl : l = i
      · rw [ite_eq_left hl, ite_eq_left hl, hl]
        module
      · rw [ite_eq_right hl, ite_eq_right hl]
        module
    have e3 : ∑ l, (2 * a i) • q l = (2 * a i) • ∑ l, q l := Finset.smul_sum.symm
    have s2 : ∑ l, (a l + 2 * a i + (if l = i then -4 * a i else 0)) • q l = 0 := by
      refine (Finset.sum_congr rfl fun l _ => e2 l).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ i), e3]
      rw [s1] at ha
      refine Eq.trans ?_ ha
      module
    have hb := hq (fun l => a l + 2 * a i + (if l = i then -4 * a i else 0)) s2
    have hbi : a i + 2 * a i + (if i = i then -4 * a i else 0) = 0 := congrFun hb i
    rw [ite_eq_left rfl] at hbi
    have ai : a i = 0 := by omega
    funext l
    show a l = 0
    have hbl : a l + 2 * a i + (if l = i then -4 * a i else 0) = 0 := congrFun hb l
    by_cases hl : l = i
    · rw [hl]
      exact ai
    · rw [ite_eq_right hl, ai] at hbl
      omega
  have hd : ∀ (q : Fin 4 → V) (i i' : Fin 4) (w w' : List (Fin 4)),
      (∀ a : Fin 4 → ℤ, ∑ l, a l • q l = 0 → a = 0) →
      List.IsChain (· ≠ ·) (i :: w) → List.IsChain (· ≠ ·) (i' :: w') →
      (i :: w).foldl σ q ((i :: w).getLast (by simp)) =
        (i' :: w').foldl σ q ((i' :: w').getLast (by simp)) → i = i' := by
    intro q i i' w w' hq hw hw' h
    obtain ⟨a, ha, h1, h2⟩ := Descartes.first_step σ hσ q i w hw
    obtain ⟨b, hb, h3, h4⟩ := Descartes.first_step σ hσ q i' w' hw'
    have e : ∑ l, a l • q l = ∑ l, b l • q l := ha.symm.trans (h.trans hb)
    have ab := uniq q hq a b e
    by_contra hne
    have h5 := h4 i hne
    rw [ab] at h1
    omega
  have lone : ∀ (q : Fin 4 → V) (i j : Fin 4) (v : List (Fin 4)),
      (∀ a : Fin 4 → ℤ, ∑ l, a l • q l = 0 → a = 0) →
      List.IsChain (· ≠ ·) (i :: j :: v) →
      (i :: []).foldl σ q ((i :: []).getLast (by simp)) =
        (i :: j :: v).foldl σ q ((i :: j :: v).getLast (by simp)) → False := by
    intro q i j v hq hw h
    have hc : i ≠ j ∧ List.IsChain (· ≠ ·) (j :: v) := by
      exact List.isChain_cons_cons.mp hw
    obtain ⟨hij, hv⟩ := hc
    obtain ⟨a, ha, h1, _⟩ := Descartes.first_step σ hσ (σ q i) j v hv
    have h' : σ q i i = ∑ l, a l • σ q i l := h.trans ha
    have e : ∑ l, (if l = i then (1 : ℤ) else 0) • σ q i l = ∑ l, a l • σ q i l := by
      refine Eq.trans ?_ h'
      have e2 : ∀ l, (if l = i then (1 : ℤ) else 0) • σ q i l =
          if l = i then σ q i i else 0 := by
        intro l
        by_cases hl : l = i
        · rw [ite_eq_left hl, ite_eq_left hl, hl, one_smul]
        · rw [ite_eq_right hl, ite_eq_right hl, zero_smul]
      refine (Finset.sum_congr rfl fun l _ => e2 l).trans ?_
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
    have u := uniq (σ q i) (ind q i hq) (fun l => if l = i then (1 : ℤ) else 0) a e
    have u1 : (if j = i then (1 : ℤ) else 0) = a j := congrFun u j
    rw [ite_eq_right (Ne.symm hij)] at u1
    omega
  have main : ∀ (w w' : List (Fin 4)) (q : Fin 4 → V) (i i' : Fin 4),
      (∀ a : Fin 4 → ℤ, ∑ l, a l • q l = 0 → a = 0) →
      List.IsChain (· ≠ ·) (i :: w) → List.IsChain (· ≠ ·) (i' :: w') →
      (i :: w).foldl σ q ((i :: w).getLast (by simp)) =
        (i' :: w').foldl σ q ((i' :: w').getLast (by simp)) → i :: w = i' :: w' := by
    intro w
    induction w with
    | nil =>
      intro w' q i i' hq hw hw' h
      have hi : i = i' := hd q i i' [] w' hq hw hw' h
      subst hi
      cases w' with
      | nil => rfl
      | cons j v => exact (lone q i j v hq hw' h).elim
    | cons n w ih =>
      intro w' q i i' hq hw hw' h
      have hi : i = i' := hd q i i' (n :: w) w' hq hw hw' h
      subst hi
      cases w' with
      | nil => exact (lone q i n w hq hw h.symm).elim
      | cons j v =>
        have c1 : i ≠ n ∧ List.IsChain (· ≠ ·) (n :: w) := by
          exact List.isChain_cons_cons.mp hw
        have c2 : i ≠ j ∧ List.IsChain (· ≠ ·) (j :: v) := by
          exact List.isChain_cons_cons.mp hw'
        have r : n :: w = j :: v := ih v (σ q i) n j (ind q i hq) c1.2 c2.2 h
        exact congrArg (List.cons i) r
  exact main w w' q i i' hq hw hw' h

/-- Four circles that touch each other are independent, once each also carries the bend of the circle turned
over in the unit circle. -/
theorem Descartes.independent (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|)
    (a : Fin 4 → ℝ) (h1 : ∑ j, a j * k j = 0) (h2 : ∑ j, (a j : ℂ) * (k j * z j) = 0)
    (h3 : ∑ j, a j * (k j * ‖z j‖ ^ 2 - 1 / k j) = 0) : a = 0 := by
  have R1 : ∀ (r : ℝ) (u : ℂ), ((r : ℂ) * u).re = r * u.re := by
    intro r u
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have R2 : ∀ (r : ℝ) (u : ℂ), ((r : ℂ) * u).im = r * u.im := by
    intro r u
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hx := congrArg Complex.re h2
  have hy := congrArg Complex.im h2
  simp only [Fin.sum_univ_four, Complex.add_re, R1, Complex.zero_re] at hx
  simp only [Fin.sum_univ_four, Complex.add_im, R2, Complex.zero_im] at hy
  simp only [Fin.sum_univ_four] at h1 h3
  obtain ⟨P, hd, ho, hF⟩ : ∃ P : Fin 4 → Fin 4 → ℝ, (∀ i, P i i = 1) ∧
      (∀ i j, i ≠ j → P i j = -1) ∧
      ∀ i, a 0 * P i 0 + a 1 * P i 1 + a 2 * P i 2 + a 3 * P i 3 = 0 := by
    refine ⟨fun i j => (k i * (z i).re) * (k j * (z j).re) + (k i * (z i).im) * (k j * (z j).im) -
      (k i * (k j * ‖z j‖ ^ 2 - 1 / k j) + k j * (k i * ‖z i‖ ^ 2 - 1 / k i)) / 2, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      have h := (Descartes.product (k i) (k i) (z i) (z i) (hk i) (hk i)).2
      linear_combination h
    · intro i j hij
      dsimp only
      have h := (Descartes.product (k i) (k j) (z i) (z j) (hk i) (hk j)).1.mp (ht i j hij)
      linear_combination h
    · intro i
      dsimp only
      linear_combination (k i * (z i).re) * hx + (k i * (z i).im) * hy - (k i / 2) * h3 -
        ((k i * ‖z i‖ ^ 2 - 1 / k i) / 2) * h1
  have e0 := hF 0
  have e1 := hF 1
  have e2 := hF 2
  have e3 := hF 3
  rw [hd 0, ho 0 1 (by decide), ho 0 2 (by decide), ho 0 3 (by decide)] at e0
  rw [hd 1, ho 1 0 (by decide), ho 1 2 (by decide), ho 1 3 (by decide)] at e1
  rw [hd 2, ho 2 0 (by decide), ho 2 1 (by decide), ho 2 3 (by decide)] at e2
  rw [hd 3, ho 3 0 (by decide), ho 3 1 (by decide), ho 3 2 (by decide)] at e3
  have cs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  funext i
  rcases cs i with rfl | rfl | rfl | rfl
  · show a 0 = 0
    linarith
  · show a 1 = 0
    linarith
  · show a 2 = 0
    linarith
  · show a 3 = 0
    linarith

/-- Whatever swaps are made, each circle at hand is one of the first four, or the one that came in last by a
row of swaps in which no swap is undone at once. -/
theorem Descartes.words {V : Type*} [AddCommGroup V] (σ : (Fin 4 → V) → Fin 4 → Fin 4 → V)
    (hσ : ∀ (q : Fin 4 → V) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (q : Fin 4 → V) (w : List (Fin 4)) (l : Fin 4) :
    (∃ j, w.foldl σ q l = q j) ∨ ∃ (i : Fin 4) (v : List (Fin 4)), List.IsChain (· ≠ ·) (i :: v) ∧
      w.foldl σ q l = (i :: v).foldl σ q ((i :: v).getLast (by simp)) := by
  have red : ∀ (w : List (Fin 4)) (p : Fin 4 → V), ∃ v : List (Fin 4),
      List.IsChain (· ≠ ·) v ∧ v.foldl σ p = w.foldl σ p := by
    intro w
    induction w with
    | nil =>
      intro p
      exact ⟨[], by simp, rfl⟩
    | cons n w ih =>
      intro p
      obtain ⟨v, hv, e⟩ := ih (σ p n)
      cases v with
      | nil => exact ⟨[n], by simp, e⟩
      | cons m t =>
        by_cases hnm : n = m
        · subst hnm
          have hb := Descartes.back σ hσ p n
          have e' : t.foldl σ (σ (σ p n) n) = w.foldl σ (σ p n) := e
          rw [hb] at e'
          refine ⟨t, ?_, e'⟩
          cases t with
          | nil => simp
          | cons a s => exact (List.isChain_cons_cons.mp hv).2
        · exact ⟨n :: m :: t, List.isChain_cons_cons.mpr ⟨hnm, hv⟩, e⟩
  have main : ∀ (v : List (Fin 4)) (p : Fin 4 → V) (i : Fin 4),
      List.IsChain (· ≠ ·) (i :: v) → ∀ l : Fin 4,
      v.foldl σ p l = p l ∨ ∃ u : List (Fin 4), List.IsChain (· ≠ ·) (i :: u) ∧
        v.foldl σ p l = u.foldl σ p ((i :: u).getLast (by simp)) := by
    intro v
    induction v with
    | nil =>
      intro p i _ l
      exact Or.inl rfl
    | cons n v ih =>
      intro p i hv l
      have hc : i ≠ n ∧ List.IsChain (· ≠ ·) (n :: v) := by
        exact List.isChain_cons_cons.mp hv
      obtain ⟨hin, hv'⟩ := hc
      rcases ih (σ p n) n hv' l with h | ⟨u, hu, h⟩
      · have h' : (n :: v).foldl σ p l = σ p n l := h
        by_cases hl : l = n
        · right
          refine ⟨[n], List.isChain_cons_cons.mpr ⟨hin, by simp⟩, ?_⟩
          rw [h', hl]
          rfl
        · left
          rw [h']
          exact (hσ p n l).trans (by simp [hl])
      · right
        exact ⟨n :: u, List.isChain_cons_cons.mpr ⟨hin, hu⟩, h⟩
  obtain ⟨v, hv, e⟩ := red w q
  rw [← e]
  cases v with
  | nil => exact Or.inl ⟨l, rfl⟩
  | cons i v =>
    rcases main v (σ q i) i hv l with h | ⟨u, hu, h⟩
    · have h' : (i :: v).foldl σ q l = σ q i l := h
      by_cases hl : l = i
      · right
        refine ⟨i, [], by simp, ?_⟩
        rw [h', hl]
        rfl
      · left
        refine ⟨l, ?_⟩
        rw [h']
        exact (hσ q i l).trans (by simp [hl])
    · right
      exact ⟨i, u, hu, h⟩

/-- Bends grow along a row of swaps. Say circle `j` has the largest of four bends, any two bends add up to at
least 1, and swapping circle `j` would not bring a larger one. After each row of swaps that undoes none
at once, the same holds for the circle that came in last, and its bend is not smaller than that of `j`. -/
theorem Descartes.grow (σ : (Fin 4 → ℤ) → Fin 4 → Fin 4 → ℤ)
    (hσ : ∀ (q : Fin 4 → ℤ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (a : Fin 4 → ℤ) (j : Fin 4) (w : List (Fin 4)) (hw : List.IsChain (· ≠ ·) (j :: w))
    (h : (∀ i, a i ≤ a j) ∧ (∀ i l, i ≠ l → 1 ≤ a i + a l) ∧
      2 * ∑ l, a l - 3 * a j ≤ a j) :
    ((∀ i, w.foldl σ a i ≤ w.foldl σ a ((j :: w).getLast (by simp))) ∧ (∀ i l, i ≠ l → 1 ≤ w.foldl σ a i + w.foldl σ a l) ∧
      2 * ∑ l, w.foldl σ a l - 3 * w.foldl σ a ((j :: w).getLast (by simp)) ≤ w.foldl σ a ((j :: w).getLast (by simp))) ∧
      a j ≤ w.foldl σ a ((j :: w).getLast (by simp)) := by
  have cs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have step : ∀ (a : Fin 4 → ℤ) (j n : Fin 4), j ≠ n →
      ((∀ i, a i ≤ a j) ∧ (∀ i l, i ≠ l → 1 ≤ a i + a l) ∧
        2 * ∑ l, a l - 3 * a j ≤ a j) →
      ((∀ i, σ a n i ≤ σ a n n) ∧ (∀ i l, i ≠ l → 1 ≤ σ a n i + σ a n l) ∧
        2 * ∑ l, σ a n l - 3 * σ a n n ≤ σ a n n) ∧ a j ≤ σ a n n := by
    intro a j n hjn h
    obtain ⟨h1, h2, _⟩ := h
    have K : a j + 2 ≤ 2 * (a 0 + a 1 + a 2 + a 3) - 3 * a n := by
      have a0 := h1 0
      have a1 := h1 1
      have a2 := h1 2
      have a3 := h1 3
      have p01 := h2 0 1 (by decide)
      have p02 := h2 0 2 (by decide)
      have p03 := h2 0 3 (by decide)
      have p12 := h2 1 2 (by decide)
      have p13 := h2 1 3 (by decide)
      have p23 := h2 2 3 (by decide)
      rcases cs j with rfl | rfl | rfl | rfl <;> rcases cs n with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hjn
          | omega
    have J : 1 ≤ 2 * a j := by
      have a0 := h1 0
      have a1 := h1 1
      have p01 := h2 0 1 (by decide)
      omega
    have en : σ a n n = 2 * (a 0 + a 1 + a 2 + a 3) - 3 * a n := by
      have e : σ a n n = (2 : ℤ) • ∑ l, a l - (3 : ℤ) • a n :=
        (hσ a n n).trans (ite_eq_left rfl)
      refine e.trans ?_
      simp only [Fin.sum_univ_four, smul_eq_mul]
    have eo : ∀ i, i ≠ n → σ a n i = a i := fun i hi =>
      (hσ a n i).trans (ite_eq_right hi)
    have hs : ∑ l, σ a n l = (a 0 + a 1 + a 2 + a 3) - a n + σ a n n := by
      rw [Fin.sum_univ_four]
      rcases cs n with rfl | rfl | rfl | rfl
      · rw [eo 1 (by decide), eo 2 (by decide), eo 3 (by decide)]
        ring
      · rw [eo 0 (by decide), eo 2 (by decide), eo 3 (by decide)]
        ring
      · rw [eo 0 (by decide), eo 1 (by decide), eo 3 (by decide)]
        ring
      · rw [eo 0 (by decide), eo 1 (by decide), eo 2 (by decide)]
        ring
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      by_cases hi : i = n
      · rw [hi]
      · rw [eo i hi, en]
        have h5 := h1 i
        omega
    · intro i l hil
      by_cases hi : i = n
      · have hl : l ≠ n := fun h => hil (hi.trans h.symm)
        rw [hi, en, eo l hl]
        by_cases hlj : l = j
        · rw [hlj]
          omega
        · have h5 := h2 j l (Ne.symm hlj)
          omega
      · by_cases hl : l = n
        · rw [hl, en, eo i hi]
          by_cases hij : i = j
          · rw [hij]
            omega
          · have h5 := h2 i j hij
            omega
        · rw [eo i hi, eo l hl]
          exact h2 i l hil
    · rw [hs, en]
      have h5 := h1 n
      omega
    · rw [en]
      omega
  induction w generalizing a j with
  | nil => exact ⟨h, le_refl _⟩
  | cons n w ih =>
    have hc : j ≠ n ∧ List.IsChain (· ≠ ·) (n :: w) := by
      exact List.isChain_cons_cons.mp hw
    obtain ⟨hs, hle⟩ := step a j n hc.1 h
    obtain ⟨r1, r2⟩ := ih (σ a n) n hc.2 hs
    exact ⟨r1, le_trans hle r2⟩

/-- After the first swap in a reduced ring the circle that came in has all that `Descartes.grow` asks for,
and a positive bend. -/
theorem Descartes.first_swaps (k : Fin 4 → ℤ) (z : Fin 4 → ℂ)
    (σ : (Fin 4 → ℤ) → Fin 4 → Fin 4 → ℤ)
    (hσ : ∀ (q : Fin 4 → ℤ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (hk : ∀ i, k i ≠ 0) (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|)
    (hred : ∀ m, (∀ j, k j ≤ k m) → k m ≤ 2 * ∑ j, k j - 3 * k m) (j : Fin 4) :
    ((∀ i, σ k j i ≤ σ k j j) ∧ (∀ i l, i ≠ l → 1 ≤ σ k j i + σ k j l) ∧
      2 * ∑ l, σ k j l - 3 * σ k j j ≤ σ k j j) ∧ 0 < σ k j j := by
  have cs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have Q : ∀ x y u v : ℤ, x < 0 → 0 < y → 0 < u → 0 < v →
      (x + y + u + v) ^ 2 = 2 * (x ^ 2 + y ^ 2 + u ^ 2 + v ^ 2) → 0 < x + y := by
    intro x y u v hx hy hu hv h
    by_contra hn
    have hn' : x + y ≤ 0 := not_lt.mp hn
    have e : 2 * ((x + y) * (u + v)) = (y - x) ^ 2 + (u - v) ^ 2 := by
      linear_combination h
    have e1 : 0 ≤ (-(x + y)) * (u + v) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 < (y - x) ^ 2 := pow_pos (by linarith) 2
    have e3 : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
    have e4 : (-(x + y)) * (u + v) = -((x + y) * (u + v)) := by ring
    rw [e4] at e1
    linarith
  obtain ⟨n, hn, hpos⟩ := Descartes.neg_one k z hk ht hred
  have h := Descartes.rule (fun i => (k i : ℝ)) z (fun i => Int.cast_ne_zero.mpr (hk i)) ht
  have h' : (k 0 + k 1 + k 2 + k 3) ^ 2 =
      2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
    simp only [Fin.sum_univ_four] at h
    exact_mod_cast h
  have P : ∀ i l : Fin 4, i ≠ l → 0 < k i + k l := by
    intro i l hil
    rcases cs n with rfl | rfl | rfl | rfl
    · have p1 := hpos 1 (by decide)
      have p2 := hpos 2 (by decide)
      have p3 := hpos 3 (by decide)
      have q1 := Q (k 0) (k 1) (k 2) (k 3) hn p1 p2 p3 (by linear_combination h')
      have q2 := Q (k 0) (k 2) (k 1) (k 3) hn p2 p1 p3 (by linear_combination h')
      have q3 := Q (k 0) (k 3) (k 1) (k 2) hn p3 p1 p2 (by linear_combination h')
      rcases cs i with rfl | rfl | rfl | rfl <;> rcases cs l with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hil
          | omega
    · have p1 := hpos 0 (by decide)
      have p2 := hpos 2 (by decide)
      have p3 := hpos 3 (by decide)
      have q1 := Q (k 1) (k 0) (k 2) (k 3) hn p1 p2 p3 (by linear_combination h')
      have q2 := Q (k 1) (k 2) (k 0) (k 3) hn p2 p1 p3 (by linear_combination h')
      have q3 := Q (k 1) (k 3) (k 0) (k 2) hn p3 p1 p2 (by linear_combination h')
      rcases cs i with rfl | rfl | rfl | rfl <;> rcases cs l with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hil
          | omega
    · have p1 := hpos 0 (by decide)
      have p2 := hpos 1 (by decide)
      have p3 := hpos 3 (by decide)
      have q1 := Q (k 2) (k 0) (k 1) (k 3) hn p1 p2 p3 (by linear_combination h')
      have q2 := Q (k 2) (k 1) (k 0) (k 3) hn p2 p1 p3 (by linear_combination h')
      have q3 := Q (k 2) (k 3) (k 0) (k 1) hn p3 p1 p2 (by linear_combination h')
      rcases cs i with rfl | rfl | rfl | rfl <;> rcases cs l with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hil
          | omega
    · have p1 := hpos 0 (by decide)
      have p2 := hpos 1 (by decide)
      have p3 := hpos 2 (by decide)
      have q1 := Q (k 3) (k 0) (k 1) (k 2) hn p1 p2 p3 (by linear_combination h')
      have q2 := Q (k 3) (k 1) (k 0) (k 2) hn p2 p1 p3 (by linear_combination h')
      have q3 := Q (k 3) (k 2) (k 0) (k 1) hn p3 p1 p2 (by linear_combination h')
      rcases cs i with rfl | rfl | rfl | rfl <;> rcases cs l with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hil
          | omega
  obtain ⟨m, hm⟩ := Finite.exists_max k
  have hr := hred m hm
  have hM : 0 < k m := by
    have a0 := hm 0
    have a1 := hm 1
    have a2 := P 0 1 (by decide)
    linarith
  have en : σ k j j = 2 * ∑ l, k l - 3 * k j := by
    have e : σ k j j = (2 : ℤ) • ∑ l, k l - (3 : ℤ) • k j :=
      (hσ k j j).trans (ite_eq_left rfl)
    refine e.trans ?_
    simp only [smul_eq_mul]
  have eo : ∀ i, i ≠ j → σ k j i = k i := fun i hi =>
    (hσ k j i).trans (ite_eq_right hi)
  have hs : ∑ l, σ k j l = ∑ l, k l - k j + σ k j j := by
    simp only [Fin.sum_univ_four]
    rcases cs j with rfl | rfl | rfl | rfl
    · rw [eo 1 (by decide), eo 2 (by decide), eo 3 (by decide)]
      ring
    · rw [eo 0 (by decide), eo 2 (by decide), eo 3 (by decide)]
      ring
    · rw [eo 0 (by decide), eo 1 (by decide), eo 3 (by decide)]
      ring
    · rw [eo 0 (by decide), eo 1 (by decide), eo 2 (by decide)]
      ring
  have hmj := hm j
  have hmax : ∀ i, k i ≤ σ k j j := by
    intro i
    have hi := hm i
    rw [en]
    linarith
  have hMj : k m ≤ σ k j j := hmax m
  have hP : ∀ l, l ≠ j → 1 ≤ σ k j j + k l := by
    intro l _
    by_cases hl : l = m
    · rw [hl]
      omega
    · have h5 := P m l (Ne.symm hl)
      omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i = j
    · exact le_of_eq (by rw [hi])
    · rw [eo i hi]
      exact hmax i
  · intro i l hil
    by_cases hi : i = j
    · have hl : l ≠ j := fun h => hil (hi.trans h.symm)
      rw [hi, eo l hl]
      exact hP l hl
    · by_cases hl : l = j
      · rw [hl, eo i hi]
        have h5 := hP i hi
        linarith
      · rw [eo i hi, eo l hl]
        have h5 := P i l hil
        omega
  · rw [hs]
    linarith
  · linarith

/-- Swaps carry a third number along: the bend of the circle turned over in the unit circle. Start with a
reduced ring and give each circle as its bend, its bend times its place, and that number. After any row
of swaps `w` the four circles touch each other, no bend is 0, and each circle still has its own three
numbers. -/
theorem Descartes.carry (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ × ℝ)
    (σ : (Fin 4 → ℤ × ℂ × ℝ) → Fin 4 → Fin 4 → ℤ × ℂ × ℝ)
    (hk : ∀ i, k i ≠ 0) (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|)
    (hred : ∀ m, (∀ j, k j ≤ k m) → k m ≤ 2 * ∑ j, k j - 3 * k m)
    (hc : ∀ j, c j = (k j, (k j : ℂ) * z j, k j * ‖z j‖ ^ 2 - 1 / k j))
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ × ℝ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (w : List (Fin 4)) :
    ∃ (k' : Fin 4 → ℤ) (z' : Fin 4 → ℂ), (∀ i, k' i ≠ 0) ∧
      (∀ i j, i ≠ j → ‖z' i - z' j‖ = |1 / (k' i : ℝ) + 1 / (k' j : ℝ)|) ∧
      ∀ i, w.foldl σ c i = (k' i, (k' i : ℂ) * z' i, k' i * ‖z' i‖ ^ 2 - 1 / k' i) := by
  have step : ∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i, k i ≠ 0) →
      (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) →
      ∀ (i : Fin 4) (l : ℝ) (w : ℂ), l ≠ 0 →
      l = 2 * ∑ j, k j - 3 * k i →
      (l : ℂ) * w = 2 * ∑ j, (k j : ℂ) * z j - 3 * ((k i : ℂ) * z i) →
      l * ‖w‖ ^ 2 - 1 / l =
        2 * ∑ j, (k j * ‖z j‖ ^ 2 - 1 / k j) - 3 * (k i * ‖z i‖ ^ 2 - 1 / k i) := by
    intro k z hk ht i l w hl h1 h2
    have R1 : ∀ (r : ℝ) (u : ℂ), ((r : ℂ) * u).re = r * u.re := by
      intro r u
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have R2 : ∀ (r : ℝ) (u : ℂ), ((r : ℂ) * u).im = r * u.im := by
      intro r u
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have D1 : ∀ S a : ℂ, (2 * S - 3 * a).re = 2 * S.re - 3 * a.re := by
      intro S a
      simp
    have D2 : ∀ S a : ℂ, (2 * S - 3 * a).im = 2 * S.im - 3 * a.im := by
      intro S a
      simp
    have s0 : ∀ i : Fin 4, (if i = 0 then (1 : ℝ) else -1) + (if i = 1 then (1 : ℝ) else -1) +
        (if i = 2 then (1 : ℝ) else -1) + (if i = 3 then (1 : ℝ) else -1) = -2 := by
      intro i
      fin_cases i <;> norm_num
    obtain ⟨x, hx⟩ : ∃ x : Fin 4 → ℝ, ∀ j, x j = k j * (z j).re :=
      ⟨fun j => k j * (z j).re, fun _ => rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin 4 → ℝ, ∀ j, y j = k j * (z j).im :=
      ⟨fun j => k j * (z j).im, fun _ => rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 4 → ℝ, ∀ j, b j = k j * ‖z j‖ ^ 2 - 1 / k j :=
      ⟨fun j => k j * ‖z j‖ ^ 2 - 1 / k j, fun _ => rfl⟩
    have hG : ∀ i j, x i * x j + y i * y j - (k i * b j + k j * b i) / 2 =
        if i = j then (1 : ℝ) else -1 := by
      intro i j
      simp only [hx, hy, hb]
      split_ifs with hij
      · subst hij
        have h2 := (Descartes.product (k i) (k i) (z i) (z i) (hk i) (hk i)).2
        linear_combination h2
      · have h2 := (Descartes.product (k i) (k j) (z i) (z j) (hk i) (hk j)).1.mp (ht i j hij)
        linear_combination h2
    have hsre : (∑ j, (k j : ℂ) * z j).re = ∑ j, x j := by
      simp only [Fin.sum_univ_four, Complex.add_re, R1, hx]
    have hsim : (∑ j, (k j : ℂ) * z j).im = ∑ j, y j := by
      simp only [Fin.sum_univ_four, Complex.add_im, R2, hy]
    have h3 : l * w.re = 2 * ∑ j, x j - 3 * x i := by
      have h := congrArg Complex.re h2
      rw [D1, hsre, R1, R1] at h
      rw [hx i]
      exact h
    have h4 : l * w.im = 2 * ∑ j, y j - 3 * y i := by
      have h := congrArg Complex.im h2
      rw [D2, hsim, R2, R2] at h
      rw [hy i]
      exact h
    have r : ∀ j, (x j * x 0 + y j * y 0 - (k j * b 0 + k 0 * b j) / 2) +
        (x j * x 1 + y j * y 1 - (k j * b 1 + k 1 * b j) / 2) +
        (x j * x 2 + y j * y 2 - (k j * b 2 + k 2 * b j) / 2) +
        (x j * x 3 + y j * y 3 - (k j * b 3 + k 3 * b j) / 2) = -2 := by
      intro j
      rw [hG j 0, hG j 1, hG j 2, hG j 3]
      exact s0 j
    have hii := hG i i
    rw [ite_eq_left rfl] at hii
    have hN : (2 * ∑ j, x j - 3 * x i) * (2 * ∑ j, x j - 3 * x i) +
        (2 * ∑ j, y j - 3 * y i) * (2 * ∑ j, y j - 3 * y i) -
        (2 * ∑ j, k j - 3 * k i) * (2 * ∑ j, b j - 3 * b i) = 1 := by
      simp only [Fin.sum_univ_four]
      linear_combination 4 * (r 0 + r 1 + r 2 + r 3) - 12 * r i + 9 * hii
    rw [← h3, ← h4, ← h1] at hN
    have hQ := (Descartes.product l l w w hl hl).2
    have hB : l * ‖w‖ ^ 2 - 1 / l = 2 * ∑ j, b j - 3 * b i := by
      apply mul_left_cancel₀ hl
      linear_combination hN - hQ
    simp only [hb] at hB
    exact hB
  have hom : ∀ (V B : Type) [AddCommGroup V] [CommRing B] (f : V →+ B) (q : Fin 4 → V)
      (i : Fin 4), f ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i) =
        2 * ∑ l, f (q l) - 3 * f (q i) := by
    intro V B _ _ f q i
    simp only [map_sub, map_zsmul, map_sum, zsmul_eq_mul, Int.cast_ofNat]
  have c1 : ∀ (q : Fin 4 → ℤ × ℂ × ℝ) (i : Fin 4),
      ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i).1 = 2 * ∑ l, (q l).1 - 3 * (q i).1 := by
    intro q i
    have h := hom (ℤ × ℂ × ℝ) ℤ (AddMonoidHom.fst ℤ (ℂ × ℝ)) q i
    exact h
  have c2 : ∀ (q : Fin 4 → ℤ × ℂ × ℝ) (i : Fin 4),
      ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i).2.1 = 2 * ∑ l, (q l).2.1 - 3 * (q i).2.1 := by
    intro q i
    have h := hom (ℤ × ℂ × ℝ) ℂ
      ((AddMonoidHom.fst ℂ ℝ).comp (AddMonoidHom.snd ℤ (ℂ × ℝ))) q i
    exact h
  have c3 : ∀ (q : Fin 4 → ℤ × ℂ × ℝ) (i : Fin 4),
      ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i).2.2 = 2 * ∑ l, (q l).2.2 - 3 * (q i).2.2 := by
    intro q i
    have h := hom (ℤ × ℂ × ℝ) ℝ
      ((AddMonoidHom.snd ℂ ℝ).comp (AddMonoidHom.snd ℤ (ℂ × ℝ))) q i
    exact h
  have nz : ∀ (w : List (Fin 4)) (l : Fin 4), (w.foldl σ c l).1 ≠ 0 := by
    intro w l
    obtain ⟨τ, hτ⟩ : ∃ τ : (Fin 4 → ℤ) → Fin 4 → Fin 4 → ℤ,
        ∀ (q : Fin 4 → ℤ) (i j : Fin 4), τ q i j =
          if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j :=
      ⟨fun q i j => if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j,
        fun _ _ _ => rfl⟩
    have proj : ∀ (w : List (Fin 4)) (q : Fin 4 → ℤ × ℂ × ℝ) (p : Fin 4 → ℤ),
        (∀ j, (q j).1 = p j) → ∀ l, (w.foldl σ q l).1 = w.foldl τ p l := by
      intro w
      induction w with
      | nil =>
        intro q p h l
        exact h l
      | cons n w ih =>
        intro q p h l
        rw [List.foldl_cons, List.foldl_cons]
        refine ih (σ q n) (τ p n) (fun j => ?_) l
        rw [hσ, hτ]
        by_cases hj : j = n
        · rw [ite_eq_left hj, ite_eq_left hj, c1]
          simp only [h, smul_eq_mul]
        · rw [ite_eq_right hj, ite_eq_right hj]
          exact h j
    have e : (w.foldl σ c l).1 = w.foldl τ k l :=
      proj w c k (fun j => congrArg Prod.fst (hc j)) l
    rw [e]
    rcases Descartes.words τ hτ k w l with ⟨j, h⟩ | ⟨i, v, hv, h⟩
    · rw [h]
      exact hk j
    · obtain ⟨h1, h2⟩ := Descartes.first_swaps k z τ hτ hk ht hred i
      have h3 := (Descartes.grow τ hτ (τ k i) i v hv h1).2
      have h4 : w.foldl τ k l = v.foldl τ (τ k i) ((i :: v).getLast (by simp)) := h
      rw [h4]
      exact (lt_of_lt_of_le h2 h3).ne'
  have main : ∀ u : List (Fin 4), ∃ (k' : Fin 4 → ℤ) (z' : Fin 4 → ℂ), (∀ i, k' i ≠ 0) ∧
      (∀ i j, i ≠ j → ‖z' i - z' j‖ = |1 / (k' i : ℝ) + 1 / (k' j : ℝ)|) ∧
      ∀ i, u.reverse.foldl σ c i =
        (k' i, (k' i : ℂ) * z' i, k' i * ‖z' i‖ ^ 2 - 1 / k' i) := by
    intro u
    induction u with
    | nil =>
      refine ⟨k, z, hk, ht, ?_⟩
      intro i
      simp only [List.reverse_nil, List.foldl_nil]
      exact hc i
    | cons n u ih =>
      obtain ⟨k', z', hk', ht', h⟩ := ih
      have en : ∀ i, (n :: u).reverse.foldl σ c i = σ (u.reverse.foldl σ c) n i := by
        intro i
        simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have f1 : ∀ i, (u.reverse.foldl σ c i).1 = k' i := fun i => congrArg Prod.fst (h i)
      have f2 : ∀ i, (u.reverse.foldl σ c i).2.1 = (k' i : ℂ) * z' i :=
        fun i => congrArg (fun t : ℤ × ℂ × ℝ => t.2.1) (h i)
      have f3 : ∀ i, (u.reverse.foldl σ c i).2.2 =
          (k' i : ℝ) * ‖z' i‖ ^ 2 - 1 / (k' i : ℝ) :=
        fun i => congrArg (fun t : ℤ × ℂ × ℝ => t.2.2) (h i)
      have hn := nz (n :: u).reverse n
      rw [en, hσ, ite_eq_left rfl, c1] at hn
      simp only [f1] at hn
      obtain ⟨L, hL⟩ : ∃ L : ℤ, L = 2 * ∑ l, k' l - 3 * k' n := ⟨_, rfl⟩
      rw [← hL] at hn
      have hLr : (L : ℝ) = 2 * ∑ j, (k' j : ℝ) - 3 * (k' n : ℝ) := by
        exact_mod_cast hL
      have hL0 : (L : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hLc : (L : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      obtain ⟨W, hW⟩ : ∃ W : ℂ, (L : ℂ) * W =
          2 * ∑ j, (k' j : ℂ) * z' j - 3 * ((k' n : ℂ) * z' n) :=
        ⟨(L : ℂ)⁻¹ * (2 * ∑ j, (k' j : ℂ) * z' j - 3 * ((k' n : ℂ) * z' n)),
          mul_inv_cancel_left₀ hLc _⟩
      have hWr : ((L : ℝ) : ℂ) * W =
          2 * ∑ j, ((k' j : ℝ) : ℂ) * z' j - 3 * (((k' n : ℝ) : ℂ) * z' n) := by
        simp only [Complex.ofReal_intCast]
        exact hW
      have hkr : ∀ i, (k' i : ℝ) ≠ 0 := fun i => Int.cast_ne_zero.mpr (hk' i)
      have T := (Descartes.other_circle (fun j => (k' j : ℝ)) z' hkr ht' n (L : ℝ) W).mpr
        (Or.inr ⟨hLr, hWr⟩)
      have B := step (fun j => (k' j : ℝ)) z' hkr ht' n (L : ℝ) W hL0 hLr hWr
      obtain ⟨K, K1, K2⟩ : ∃ K : Fin 4 → ℤ, K n = L ∧ ∀ j, j ≠ n → K j = k' j :=
        ⟨fun j => if j = n then L else k' j, by simp, fun j hj => by simp [hj]⟩
      obtain ⟨Z, Z1, Z2⟩ : ∃ Z : Fin 4 → ℂ, Z n = W ∧ ∀ j, j ≠ n → Z j = z' j :=
        ⟨fun j => if j = n then W else z' j, by simp, fun j hj => by simp [hj]⟩
      refine ⟨K, Z, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = n
        · rw [hi, K1]
          exact hn
        · rw [K2 i hi]
          exact hk' i
      · intro i j hij
        by_cases hi : i = n
        · have hj : j ≠ n := fun e => hij (hi.trans e.symm)
          rw [hi, K1, Z1, K2 j hj, Z2 j hj]
          exact T j hj
        · by_cases hj : j = n
          · rw [hj, K1, Z1, K2 i hi, Z2 i hi, norm_sub_rev, add_comm (1 / (k' i : ℝ))]
            exact T i hi
          · rw [K2 i hi, K2 j hj, Z2 i hi, Z2 j hj]
            exact ht' i j hij
      · intro i
        rw [en, hσ]
        by_cases hi : i = n
        · rw [ite_eq_left hi, hi, K1, Z1]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rw [c1]
            simp only [f1]
            exact hL.symm
          · rw [c2]
            simp only [f2]
            exact hW.symm
          · rw [c3]
            simp only [f3]
            exact B.symm
        · rw [ite_eq_right hi, K2 i hi, Z2 i hi]
          exact h i
  have r := main w.reverse
  rw [List.reverse_reverse] at r
  exact r

/-- What the walk from `q` takes: each circle with a bend up to `n` that some row of swaps brings in, when no
swap is undone at once, also not the one that brought in circle `j`. `b` gives the bend. -/
theorem Descartes.list_all {V : Type*} [AddCommGroup V] (σ : (Fin 4 → V) → Fin 4 → Fin 4 → V)
    (hσ : ∀ (q : Fin 4 → V) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (b : V →+ ℤ) (n : ℤ) (R : (Fin 4 → V) → Fin 4 → List V)
    (hR : ∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
      if b (q i) < b (σ q i i) ∧ b (σ q i i) ≤ n then R (σ q i) i else [])
    (q : Fin 4 → V) (j : Fin 4) (hn : b (q j) ≤ n)
    (h : (∀ i, b (q i) ≤ b (q j)) ∧ (∀ i l, i ≠ l → 1 ≤ b (q i) + b (q l)) ∧
      2 * ∑ l, b (q l) - 3 * b (q j) ≤ b (q j))
    (C : V) :
    C ∈ R q j ↔ ∃ w : List (Fin 4), List.IsChain (· ≠ ·) (j :: w) ∧
      C = w.foldl σ q ((j :: w).getLast (by simp)) ∧ b C ≤ n := by
  have cs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have istep : ∀ (a s : Fin 4 → ℤ) (j n : Fin 4), j ≠ n →
      (s n = 2 * ∑ l, a l - 3 * a n) → (∀ i, i ≠ n → s i = a i) →
      ((∀ i, a i ≤ a j) ∧ (∀ i l, i ≠ l → 1 ≤ a i + a l) ∧
        2 * ∑ l, a l - 3 * a j ≤ a j) →
      ((∀ i, s i ≤ s n) ∧ (∀ i l, i ≠ l → 1 ≤ s i + s l) ∧
        2 * ∑ l, s l - 3 * s n ≤ s n) ∧ a j < s n ∧ a n < s n := by
    intro a s j n hjn en0 eo h
    obtain ⟨h1, h2, _⟩ := h
    rw [Fin.sum_univ_four] at en0
    have K : a j + 2 ≤ 2 * (a 0 + a 1 + a 2 + a 3) - 3 * a n := by
      clear en0 eo
      have a0 := h1 0
      have a1 := h1 1
      have a2 := h1 2
      have a3 := h1 3
      have p01 := h2 0 1 (by decide)
      have p02 := h2 0 2 (by decide)
      have p03 := h2 0 3 (by decide)
      have p12 := h2 1 2 (by decide)
      have p13 := h2 1 3 (by decide)
      have p23 := h2 2 3 (by decide)
      rcases cs j with rfl | rfl | rfl | rfl <;> rcases cs n with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hjn
          | omega
    have J : 1 ≤ 2 * a j := by
      have a0 := h1 0
      have a1 := h1 1
      have p01 := h2 0 1 (by decide)
      omega
    have hs : ∑ l, s l = (a 0 + a 1 + a 2 + a 3) - a n + s n := by
      clear en0 K
      rw [Fin.sum_univ_four]
      rcases cs n with rfl | rfl | rfl | rfl
      · rw [eo 1 (by decide), eo 2 (by decide), eo 3 (by decide)]
        ring
      · rw [eo 0 (by decide), eo 2 (by decide), eo 3 (by decide)]
        ring
      · rw [eo 0 (by decide), eo 1 (by decide), eo 3 (by decide)]
        ring
      · rw [eo 0 (by decide), eo 1 (by decide), eo 2 (by decide)]
        ring
    have hjn1 := h1 n
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      by_cases hi : i = n
      · exact le_of_eq (by rw [hi])
      · rw [eo i hi, en0]
        have h5 := h1 i
        omega
    · intro i l hil
      by_cases hi : i = n
      · have hl : l ≠ n := fun h => hil (hi.trans h.symm)
        rw [hi, en0, eo l hl]
        by_cases hlj : l = j
        · rw [hlj]
          omega
        · have h5 := h2 j l (Ne.symm hlj)
          omega
      · by_cases hl : l = n
        · rw [hl, en0, eo i hi]
          by_cases hij : i = j
          · rw [hij]
            omega
          · have h5 := h2 i j hij
            omega
        · rw [eo i hi, eo l hl]
          exact h2 i l hil
    · rw [hs, en0]
      omega
    · rw [en0]
      omega
    · rw [en0]
      omega
  have hom : ∀ (B : Type) [CommRing B] (f : V →+ B) (q : Fin 4 → V)
      (i : Fin 4), f ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i) =
        2 * ∑ l, f (q l) - 3 * f (q i) := by
    intro B _ f q i
    simp only [map_sub, map_zsmul, map_sum, zsmul_eq_mul, Int.cast_ofNat]
  have en : ∀ (q : Fin 4 → V) (i : Fin 4),
      b (σ q i i) = 2 * ∑ l, b (q l) - 3 * b (q i) := by
    intro q i
    have e : σ q i i = (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i :=
      (hσ q i i).trans (ite_eq_left rfl)
    have e2 := hom ℤ b q i
    exact (congrArg b e).trans e2
  have step : ∀ (q : Fin 4 → V) (j i : Fin 4), j ≠ i →
      ((∀ i, b (q i) ≤ b (q j)) ∧ (∀ i l, i ≠ l → 1 ≤ b (q i) + b (q l)) ∧
        2 * ∑ l, b (q l) - 3 * b (q j) ≤ b (q j)) →
      ((∀ m, b (σ q i m) ≤ b (σ q i i)) ∧
        (∀ m l, m ≠ l → 1 ≤ b (σ q i m) + b (σ q i l)) ∧
        2 * ∑ l, b (σ q i l) - 3 * b (σ q i i) ≤ b (σ q i i)) ∧
        b (q j) < b (σ q i i) ∧ b (q i) < b (σ q i i) := by
    intro q j i hji h
    exact istep (fun l => b (q l)) (fun l => b (σ q i l)) j i hji (en q i)
      (fun l hl => congrArg b ((hσ q i l).trans (ite_eq_right hl))) h
  have mono : ∀ (w : List (Fin 4)) (q : Fin 4 → V) (j : Fin 4),
      List.IsChain (· ≠ ·) (j :: w) →
      ((∀ i, b (q i) ≤ b (q j)) ∧ (∀ i l, i ≠ l → 1 ≤ b (q i) + b (q l)) ∧
        2 * ∑ l, b (q l) - 3 * b (q j) ≤ b (q j)) →
      b (q j) ≤ b (w.foldl σ q ((j :: w).getLast (by simp))) := by
    intro w
    induction w with
    | nil =>
      intro q j _ _
      exact le_refl _
    | cons i w ih =>
      intro q j hw h
      have hc : j ≠ i ∧ List.IsChain (· ≠ ·) (i :: w) := by
        exact List.isChain_cons_cons.mp hw
      obtain ⟨hji, hw'⟩ := hc
      obtain ⟨h1, h2, _⟩ := step q j i hji h
      have r := ih (σ q i) i hw' h1
      exact le_trans h2.le r
  have main : ∀ (m : ℕ) (q : Fin 4 → V) (j : Fin 4), n - b (q j) < (m : ℤ) → b (q j) ≤ n →
      ((∀ i, b (q i) ≤ b (q j)) ∧ (∀ i l, i ≠ l → 1 ≤ b (q i) + b (q l)) ∧
        2 * ∑ l, b (q l) - 3 * b (q j) ≤ b (q j)) →
      ∀ C : V, C ∈ R q j ↔ ∃ w : List (Fin 4), List.IsChain (· ≠ ·) (j :: w) ∧
        C = w.foldl σ q ((j :: w).getLast (by simp)) ∧ b C ≤ n := by
    intro m
    induction m with
    | zero =>
      intro q j hm hn _ C
      exfalso
      omega
    | succ m ih =>
      intro q j hm hn h C
      rw [hR q j, List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (hC | ⟨i, _, hi⟩)
        · refine ⟨[], by simp, hC, ?_⟩
          rw [hC]
          exact hn
        · have hi' : C ∈ (if b (q i) < b (σ q i i) ∧ b (σ q i i) ≤ n
              then R (σ q i) i else []) := hi
          by_cases hc : b (q i) < b (σ q i i) ∧ b (σ q i i) ≤ n
          · rw [ite_eq_left hc] at hi'
            have hji : j ≠ i := by
              intro e
              rw [← e] at hc
              have h3 := h.2.2
              have e1 := en q j
              have h4 := hc.1
              rw [e1] at h4
              exact absurd h4 (not_lt.mpr h3)
            obtain ⟨h1, h2, _⟩ := step q j i hji h
            have hm' : n - b (σ q i i) < (m : ℤ) := by
              push_cast at hm
              linarith
            obtain ⟨w, hw, hC, hb⟩ := (ih (σ q i) i hm' hc.2 h1 C).mp hi'
            exact ⟨i :: w, List.isChain_cons_cons.mpr ⟨hji, hw⟩, hC, hb⟩
          · rw [ite_eq_right hc] at hi'
            simp at hi'
      · rintro ⟨w, hw, hC, hb⟩
        cases w with
        | nil =>
          left
          exact hC
        | cons i w =>
          right
          have hc0 : j ≠ i ∧ List.IsChain (· ≠ ·) (i :: w) := by
            exact List.isChain_cons_cons.mp hw
          obtain ⟨hji, hw'⟩ := hc0
          obtain ⟨h1, h2, h3⟩ := step q j i hji h
          have hC' : C = w.foldl σ (σ q i) ((i :: w).getLast (by simp)) := hC
          have hm2 : b (σ q i i) ≤ b C :=
            le_trans (mono w (σ q i) i hw' h1) (le_of_eq (congrArg b hC'.symm))
          have hc : b (q i) < b (σ q i i) ∧ b (σ q i i) ≤ n := ⟨h3, le_trans hm2 hb⟩
          have hm' : n - b (σ q i i) < (m : ℤ) := by
            push_cast at hm
            linarith
          refine ⟨i, List.mem_finRange i, ?_⟩
          show C ∈ (if b (q i) < b (σ q i i) ∧ b (σ q i i) ≤ n
              then R (σ q i) i else [])
          rw [ite_eq_left hc]
          exact (ih (σ q i) i hm' hc.2 h1 C).mpr ⟨w, hw', hC', hb⟩
  exact main ((n - b (q j)).toNat + 1) q j (by omega) hn h C

/-- The walk takes no circle twice, when different rows of swaps bring in different circles. -/
theorem Descartes.list_once {V : Type*} [AddCommGroup V] (σ : (Fin 4 → V) → Fin 4 → Fin 4 → V)
    (hσ : ∀ (q : Fin 4 → V) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (b : V →+ ℤ) (n : ℤ) (R : (Fin 4 → V) → Fin 4 → List V)
    (hR : ∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
      if b (q i) < b (σ q i i) ∧ b (σ q i i) ≤ n then R (σ q i) i else [])
    (q : Fin 4 → V) (j : Fin 4) (hn : b (q j) ≤ n)
    (h : (∀ i, b (q i) ≤ b (q j)) ∧ (∀ i l, i ≠ l → 1 ≤ b (q i) + b (q l)) ∧
      2 * ∑ l, b (q l) - 3 * b (q j) ≤ b (q j))
    (hd : ∀ w w' : List (Fin 4), List.IsChain (· ≠ ·) (j :: w) → List.IsChain (· ≠ ·) (j :: w') →
      w.foldl σ q ((j :: w).getLast (by simp)) = w'.foldl σ q ((j :: w').getLast (by simp)) → w = w') :
    (R q j).Nodup := by
  have cs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have istep : ∀ (a s : Fin 4 → ℤ) (j n : Fin 4), j ≠ n →
      (s n = 2 * ∑ l, a l - 3 * a n) → (∀ i, i ≠ n → s i = a i) →
      ((∀ i, a i ≤ a j) ∧ (∀ i l, i ≠ l → 1 ≤ a i + a l) ∧
        2 * ∑ l, a l - 3 * a j ≤ a j) →
      ((∀ i, s i ≤ s n) ∧ (∀ i l, i ≠ l → 1 ≤ s i + s l) ∧
        2 * ∑ l, s l - 3 * s n ≤ s n) ∧ a j < s n ∧ a n < s n := by
    intro a s j n hjn en0 eo h
    obtain ⟨h1, h2, _⟩ := h
    rw [Fin.sum_univ_four] at en0
    have K : a j + 2 ≤ 2 * (a 0 + a 1 + a 2 + a 3) - 3 * a n := by
      clear en0 eo
      have a0 := h1 0
      have a1 := h1 1
      have a2 := h1 2
      have a3 := h1 3
      have p01 := h2 0 1 (by decide)
      have p02 := h2 0 2 (by decide)
      have p03 := h2 0 3 (by decide)
      have p12 := h2 1 2 (by decide)
      have p13 := h2 1 3 (by decide)
      have p23 := h2 2 3 (by decide)
      rcases cs j with rfl | rfl | rfl | rfl <;> rcases cs n with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hjn
          | omega
    have J : 1 ≤ 2 * a j := by
      have a0 := h1 0
      have a1 := h1 1
      have p01 := h2 0 1 (by decide)
      omega
    have hs : ∑ l, s l = (a 0 + a 1 + a 2 + a 3) - a n + s n := by
      clear en0 K
      rw [Fin.sum_univ_four]
      rcases cs n with rfl | rfl | rfl | rfl
      · rw [eo 1 (by decide), eo 2 (by decide), eo 3 (by decide)]
        ring
      · rw [eo 0 (by decide), eo 2 (by decide), eo 3 (by decide)]
        ring
      · rw [eo 0 (by decide), eo 1 (by decide), eo 3 (by decide)]
        ring
      · rw [eo 0 (by decide), eo 1 (by decide), eo 2 (by decide)]
        ring
    have hjn1 := h1 n
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      by_cases hi : i = n
      · exact le_of_eq (by rw [hi])
      · rw [eo i hi, en0]
        have h5 := h1 i
        omega
    · intro i l hil
      by_cases hi : i = n
      · have hl : l ≠ n := fun h => hil (hi.trans h.symm)
        rw [hi, en0, eo l hl]
        by_cases hlj : l = j
        · rw [hlj]
          omega
        · have h5 := h2 j l (Ne.symm hlj)
          omega
      · by_cases hl : l = n
        · rw [hl, en0, eo i hi]
          by_cases hij : i = j
          · rw [hij]
            omega
          · have h5 := h2 i j hij
            omega
        · rw [eo i hi, eo l hl]
          exact h2 i l hil
    · rw [hs, en0]
      omega
    · rw [en0]
      omega
    · rw [en0]
      omega
  have hom : ∀ (B : Type) [CommRing B] (f : V →+ B) (q : Fin 4 → V)
      (i : Fin 4), f ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i) =
        2 * ∑ l, f (q l) - 3 * f (q i) := by
    intro B _ f q i
    simp only [map_sub, map_zsmul, map_sum, zsmul_eq_mul, Int.cast_ofNat]
  have en : ∀ (q : Fin 4 → V) (i : Fin 4),
      b (σ q i i) = 2 * ∑ l, b (q l) - 3 * b (q i) := by
    intro q i
    have e : σ q i i = (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i :=
      (hσ q i i).trans (ite_eq_left rfl)
    have e2 := hom ℤ b q i
    exact (congrArg b e).trans e2
  have step : ∀ (q : Fin 4 → V) (j i : Fin 4), j ≠ i →
      ((∀ i, b (q i) ≤ b (q j)) ∧ (∀ i l, i ≠ l → 1 ≤ b (q i) + b (q l)) ∧
        2 * ∑ l, b (q l) - 3 * b (q j) ≤ b (q j)) →
      ((∀ m, b (σ q i m) ≤ b (σ q i i)) ∧
        (∀ m l, m ≠ l → 1 ≤ b (σ q i m) + b (σ q i l)) ∧
        2 * ∑ l, b (σ q i l) - 3 * b (σ q i i) ≤ b (σ q i i)) ∧
        b (q j) < b (σ q i i) ∧ b (q i) < b (σ q i i) := by
    intro q j i hji h
    exact istep (fun l => b (q l)) (fun l => b (σ q i l)) j i hji (en q i)
      (fun l hl => congrArg b ((hσ q i l).trans (ite_eq_right hl))) h
  have sne : ∀ (q : Fin 4 → V) (j i : Fin 4),
      2 * ∑ l, b (q l) - 3 * b (q j) ≤ b (q j) → b (q i) < b (σ q i i) → j ≠ i := by
    intro q j i h3 h4 e
    rw [← e] at h4
    rw [en q j] at h4
    exact absurd h4 (not_lt.mpr h3)
  have nd : ∀ (f : Fin 4 → List V) (L : List (Fin 4)), L.Nodup →
      (∀ i ∈ L, (f i).Nodup) →
      (∀ i ∈ L, ∀ i' ∈ L, ∀ C : V, C ∈ f i → C ∈ f i' → i = i') →
      (L.flatMap f).Nodup := by
    intro f L
    induction L with
    | nil =>
      intro _ _ _
      simp
    | cons a L ih =>
      intro hL h1 h2
      have hL' := List.nodup_cons.mp hL
      rw [List.flatMap_cons]
      refine List.Nodup.append (h1 a (by simp))
        (ih hL'.2 (fun i hi => h1 i (List.mem_cons_of_mem _ hi))
          (fun i hi i' hi' => h2 i (List.mem_cons_of_mem _ hi) i'
            (List.mem_cons_of_mem _ hi'))) ?_
      intro C hC hC'
      obtain ⟨i', hi', hC2⟩ := List.mem_flatMap.mp hC'
      have e := h2 a (by simp) i' (List.mem_cons_of_mem _ hi') C hC hC2
      rw [← e] at hi'
      exact hL'.1 hi'
  have main : ∀ (m : ℕ) (q : Fin 4 → V) (j : Fin 4), n - b (q j) < (m : ℤ) → b (q j) ≤ n →
      ((∀ i, b (q i) ≤ b (q j)) ∧ (∀ i l, i ≠ l → 1 ≤ b (q i) + b (q l)) ∧
        2 * ∑ l, b (q l) - 3 * b (q j) ≤ b (q j)) →
      (∀ w w' : List (Fin 4), List.IsChain (· ≠ ·) (j :: w) →
        List.IsChain (· ≠ ·) (j :: w') →
        w.foldl σ q ((j :: w).getLast (by simp)) =
          w'.foldl σ q ((j :: w').getLast (by simp)) → w = w') →
      (R q j).Nodup := by
    intro m
    induction m with
    | zero =>
      intro q j hm hn _ _
      exfalso
      omega
    | succ m ih =>
      intro q j hm hn h hd
      have sub : ∀ (i : Fin 4) (C : V),
          C ∈ (if b (q i) < b (σ q i i) ∧ b (σ q i i) ≤ n then R (σ q i) i else []) →
          ∃ w : List (Fin 4), List.IsChain (· ≠ ·) (j :: i :: w) ∧
            C = (i :: w).foldl σ q ((j :: i :: w).getLast (by simp)) := by
        intro i C hi
        by_cases hc : b (q i) < b (σ q i i) ∧ b (σ q i i) ≤ n
        · rw [ite_eq_left hc] at hi
          have hji : j ≠ i := sne q j i h.2.2 hc.1
          obtain ⟨h1, _, _⟩ := step q j i hji h
          obtain ⟨w, hw, hC, _⟩ :=
            (Descartes.list_all σ hσ b n R hR (σ q i) i hc.2 h1 C).mp hi
          exact ⟨w, List.isChain_cons_cons.mpr ⟨hji, hw⟩, hC⟩
        · rw [ite_eq_right hc] at hi
          simp at hi
      rw [hR q j, List.nodup_cons]
      refine ⟨?_, nd _ _ (List.nodup_finRange 4) ?_ ?_⟩
      · intro hmem
        obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hmem
        obtain ⟨w, hw, hC⟩ := sub i (q j) hi
        have e : [] = i :: w := hd [] (i :: w) (by simp) hw hC
        exact List.cons_ne_nil _ _ e.symm
      · intro i _
        show (if b (q i) < b (σ q i i) ∧ b (σ q i i) ≤ n
          then R (σ q i) i else []).Nodup
        by_cases hc : b (q i) < b (σ q i i) ∧ b (σ q i i) ≤ n
        · rw [ite_eq_left hc]
          have hji : j ≠ i := sne q j i h.2.2 hc.1
          obtain ⟨h1, h2, _⟩ := step q j i hji h
          have hm' : n - b (σ q i i) < (m : ℤ) := by
            push_cast at hm
            linarith
          refine ih (σ q i) i hm' hc.2 h1 ?_
          intro w w' hw hw' e
          have e' : i :: w = i :: w' := hd (i :: w) (i :: w')
            (List.isChain_cons_cons.mpr ⟨hji, hw⟩)
            (List.isChain_cons_cons.mpr ⟨hji, hw'⟩) e
          exact (List.cons.inj e').2
        · rw [ite_eq_right hc]
          exact List.nodup_nil
      · intro i _ i' _ C hC hC'
        obtain ⟨w, hw, e1⟩ := sub i C hC
        obtain ⟨w', hw', e2⟩ := sub i' C hC'
        have e : i :: w = i' :: w' := hd (i :: w) (i' :: w') hw hw' (e1.symm.trans e2)
        exact (List.cons.inj e).1
  exact main ((n - b (q j)).toNat + 1) q j (by omega) hn h hd

/-- Nobody is met twice, and nobody is left out. `c` holds the first four circles, which touch each other,
each as its bend and its bend times its place; the bends are whole numbers, none is 0, and no swap lowers
the largest one. `σ q i` swaps circle `i` of the four circles `q` for the other one. `R q j` is the
programs' walk from `q` on, where circle `j` came in last: it takes circle `j`, and goes on with each
swap that brings a larger bend up to `n`. `T` is the whole list: those of the first four with a positive
bend up to `n`, and then the walks from the four first swaps up to `n`. No circle is in `T` twice, and
`T` holds exactly the circles with a positive bend up to `n` that any row of swaps `w` can reach. -/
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
      ∀ C, C ∈ T ↔ (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ n := by
  obtain ⟨τ, hτ⟩ : ∃ τ : (Fin 4 → ℤ) → Fin 4 → Fin 4 → ℤ,
      ∀ (q : Fin 4 → ℤ) (i j : Fin 4), τ q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j :=
    ⟨fun q i j => if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j,
      fun _ _ _ => rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin 4 → ℤ × ℂ × ℝ) → Fin 4 → Fin 4 → ℤ × ℂ × ℝ,
      ∀ (q : Fin 4 → ℤ × ℂ × ℝ) (i j : Fin 4), ρ q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j :=
    ⟨fun q i j => if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j,
      fun _ _ _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin 4 → ℤ × ℂ × ℝ,
      ∀ j, d j = (k j, (k j : ℂ) * z j, k j * ‖z j‖ ^ 2 - 1 / k j) :=
    ⟨fun j => (k j, (k j : ℂ) * z j, k j * ‖z j‖ ^ 2 - 1 / k j), fun _ => rfl⟩
  have proj : ∀ (V W : Type) [AddCommGroup V] [AddCommGroup W] (f : V →+ W)
      (s : (Fin 4 → V) → Fin 4 → Fin 4 → V) (t : (Fin 4 → W) → Fin 4 → Fin 4 → W),
      (∀ (q : Fin 4 → V) (i j : Fin 4), s q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
      (∀ (q : Fin 4 → W) (i j : Fin 4), t q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
      ∀ (w : List (Fin 4)) (q : Fin 4 → V) (p : Fin 4 → W), (∀ j, f (q j) = p j) →
        ∀ l, f (w.foldl s q l) = w.foldl t p l := by
    intro V W _ _ f s t hs hs' w
    induction w with
    | nil =>
      intro q p h l
      exact h l
    | cons m w ih =>
      intro q p h l
      rw [List.foldl_cons, List.foldl_cons]
      refine ih (s q m) (t p m) (fun j => ?_) l
      rw [hs, hs']
      by_cases hj : j = m
      · rw [ite_eq_left hj, ite_eq_left hj]
        simp only [map_sub, map_zsmul, map_sum, h]
      · rw [ite_eq_right hj, ite_eq_right hj]
        exact h j
  have P1 : ∀ (w : List (Fin 4)) (l : Fin 4), (w.foldl σ c l).1 = w.foldl τ k l :=
    fun w l => proj (ℤ × ℂ) ℤ (AddMonoidHom.fst ℤ ℂ) σ τ hσ hτ w c k
      (fun j => congrArg Prod.fst (hc j)) l
  have e0 : ∀ j, ((d j).1, (d j).2.1) = c j := fun j =>
    (congrArg (fun t : ℤ × ℂ × ℝ => (t.1, t.2.1)) (hd j)).trans (hc j).symm
  have P2 : ∀ (w : List (Fin 4)) (l : Fin 4),
      ((w.foldl ρ d l).1, (w.foldl ρ d l).2.1) = w.foldl σ c l :=
    fun w l => proj (ℤ × ℂ × ℝ) (ℤ × ℂ)
      ((AddMonoidHom.fst ℤ (ℂ × ℝ)).prod
        ((AddMonoidHom.fst ℂ ℝ).comp (AddMonoidHom.snd ℤ (ℂ × ℝ)))) ρ σ hρ hσ w d c e0 l
  have inj : ∀ (w w' : List (Fin 4)) (l l' : Fin 4),
      w.foldl σ c l = w'.foldl σ c l' → w.foldl ρ d l = w'.foldl ρ d l' := by
    intro w w' l l' h
    obtain ⟨k1, z1, hk1, _, e1⟩ := Descartes.carry k z d ρ hk ht hred hd hρ w
    obtain ⟨k2, z2, hk2, _, e2⟩ := Descartes.carry k z d ρ hk ht hred hd hρ w'
    rw [← P2 w l, ← P2 w' l', e1 l, e2 l'] at h
    have h1 : k1 l = k2 l' := congrArg Prod.fst h
    have h2 : (k1 l : ℂ) * z1 l = (k2 l' : ℂ) * z2 l' := congrArg Prod.snd h
    rw [← h1] at h2
    have h0 : (k1 l : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hk1 l)
    have h3 : z1 l = z2 l' := mul_left_cancel₀ h0 h2
    rw [e1 l, e2 l', ← h1, ← h3]
  have homs : ∀ (V B : Type) [AddCommGroup V] [CommRing B] (f : V →+ B) (a : Fin 4 → ℤ)
      (q : Fin 4 → V), ∑ l, a l • q l = 0 → ∑ l, (a l : B) * f (q l) = 0 := by
    intro V B _ _ f a q h
    have h' : f (∑ l, a l • q l) = f 0 := by rw [h]
    simpa only [map_sum, map_zsmul, zsmul_eq_mul, map_zero] using h'
  have hq : ∀ a : Fin 4 → ℤ, ∑ l, a l • d l = 0 → a = 0 := by
    intro a ha
    have g1 : ∑ l, (a l : ℝ) * ((d l).1 : ℝ) = 0 :=
      homs (ℤ × ℂ × ℝ) ℝ ((Int.castAddHom ℝ).comp (AddMonoidHom.fst ℤ (ℂ × ℝ))) a d ha
    have g2 : ∑ l, (a l : ℂ) * (d l).2.1 = 0 :=
      homs (ℤ × ℂ × ℝ) ℂ
        ((AddMonoidHom.fst ℂ ℝ).comp (AddMonoidHom.snd ℤ (ℂ × ℝ))) a d ha
    have g3 : ∑ l, (a l : ℝ) * (d l).2.2 = 0 :=
      homs (ℤ × ℂ × ℝ) ℝ
        ((AddMonoidHom.snd ℂ ℝ).comp (AddMonoidHom.snd ℤ (ℂ × ℝ))) a d ha
    simp only [hd] at g1 g2 g3
    have h0 := Descartes.independent (fun i => (k i : ℝ)) z
      (fun i => Int.cast_ne_zero.mpr (hk i)) ht (fun i => (a i : ℝ)) g1
      (by
        simp only [Complex.ofReal_intCast]
        exact g2) g3
    funext l
    have h1 : (a l : ℝ) = 0 := congrFun h0 l
    show a l = 0
    exact Int.cast_eq_zero.mp h1
  have uniq : ∀ (V : Type) [AddCommGroup V] (q : Fin 4 → V),
      (∀ a : Fin 4 → ℤ, ∑ l, a l • q l = 0 → a = 0) →
      ∀ a b : Fin 4 → ℤ, ∑ l, a l • q l = ∑ l, b l • q l → a = b := by
    intro V _ q hq a b e
    have h0 : ∑ l, (a l - b l) • q l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [e, sub_self]
    have h1 := hq (fun l => a l - b l) h0
    funext l
    have h6 : a l - b l = 0 := congrFun h1 l
    omega
  have single : ∀ (V : Type) [AddCommGroup V] (q : Fin 4 → V) (j : Fin 4),
      ∑ l, (if l = j then (1 : ℤ) else 0) • q l = q j := by
    intro V _ q j
    have e2 : ∀ l, (if l = j then (1 : ℤ) else 0) • q l = if l = j then q j else 0 := by
      intro l
      by_cases hl : l = j
      · rw [ite_eq_left hl, ite_eq_left hl, hl, one_smul]
      · rw [ite_eq_right hl, ite_eq_right hl, zero_smul]
    refine (Finset.sum_congr rfl fun l _ => e2 l).trans ?_
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
  have A : ∀ (V : Type) [AddCommGroup V] (q : Fin 4 → V),
      (∀ a : Fin 4 → ℤ, ∑ l, a l • q l = 0 → a = 0) →
      ∀ j j' : Fin 4, q j = q j' → j = j' := by
    intro V _ q hq j j' e
    have u := uniq V q hq (fun l => if l = j then (1 : ℤ) else 0)
      (fun l => if l = j' then (1 : ℤ) else 0)
      ((single V q j).trans (e.trans (single V q j').symm))
    have u1 : (if j = j then (1 : ℤ) else 0) = if j = j' then (1 : ℤ) else 0 := congrFun u j
    by_contra hne
    rw [ite_eq_left (rfl : j = j), ite_eq_right hne] at u1
    omega
  have B : ∀ (V : Type) [AddCommGroup V] (s : (Fin 4 → V) → Fin 4 → Fin 4 → V),
      (∀ (q : Fin 4 → V) (i j : Fin 4), s q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
      ∀ (q : Fin 4 → V), (∀ a : Fin 4 → ℤ, ∑ l, a l • q l = 0 → a = 0) →
      ∀ (j i : Fin 4) (v : List (Fin 4)), List.IsChain (· ≠ ·) (i :: v) →
        q j = (i :: v).foldl s q ((i :: v).getLast (by simp)) → False := by
    intro V _ s hs q hq j i v hv e
    obtain ⟨a, ha, h1, h2⟩ := Descartes.first_step s hs q i v hv
    have u := uniq V q hq (fun l => if l = j then (1 : ℤ) else 0) a
      ((single V q j).trans (e.trans ha))
    have u1 : (if i = j then (1 : ℤ) else 0) = a i := congrFun u i
    rw [← u1] at h1
    by_cases hij : i = j
    · rw [ite_eq_left hij] at h1
      omega
    · rw [ite_eq_right hij] at h1
      omega
  have Cinj : ∀ j j' : Fin 4, c j = c j' → j = j' := fun j j' e =>
    A (ℤ × ℂ × ℝ) d hq j j' (inj [] [] j j' e)
  have Cne : ∀ (j i : Fin 4) (v : List (Fin 4)), List.IsChain (· ≠ ·) (i :: v) →
      c j = (i :: v).foldl σ c ((i :: v).getLast (by simp)) → False := fun j i v hv e =>
    B (ℤ × ℂ × ℝ) ρ hρ d hq j i v hv (inj [] (i :: v) j _ e)
  have Cpaths : ∀ (i i' : Fin 4) (w w' : List (Fin 4)), List.IsChain (· ≠ ·) (i :: w) →
      List.IsChain (· ≠ ·) (i' :: w') →
      (i :: w).foldl σ c ((i :: w).getLast (by simp)) =
        (i' :: w').foldl σ c ((i' :: w').getLast (by simp)) → i :: w = i' :: w' :=
    fun i i' w w' hw hw' e =>
      Descartes.two_paths ρ hρ d hq i i' w w' hw hw' (inj (i :: w) (i' :: w') _ _ e)
  have F : ∀ i, ((∀ m, (σ c i m).1 ≤ (σ c i i).1) ∧
      (∀ m l, m ≠ l → 1 ≤ (σ c i m).1 + (σ c i l).1) ∧
      2 * ∑ l, (σ c i l).1 - 3 * (σ c i i).1 ≤ (σ c i i).1) ∧ 0 < (σ c i i).1 := by
    intro i
    have h := Descartes.first_swaps k z τ hτ hk ht hred i
    have e : ∀ l, (σ c i l).1 = τ k i l := fun l => P1 [i] l
    simp only [e]
    exact h
  have G : ∀ (i : Fin 4) (w : List (Fin 4)), List.IsChain (· ≠ ·) (i :: w) →
      0 < ((i :: w).foldl σ c ((i :: w).getLast (by simp))).1 := by
    intro i w hw
    rw [P1 (i :: w)]
    have h := Descartes.first_swaps k z τ hτ hk ht hred i
    exact lt_of_lt_of_le h.2 (Descartes.grow τ hτ (τ k i) i w hw h.1).2
  have L : ∀ i, (σ c i i).1 ≤ n → ∀ C : ℤ × ℂ, C ∈ R (σ c i) i ↔
      ∃ w : List (Fin 4), List.IsChain (· ≠ ·) (i :: w) ∧
        C = w.foldl σ (σ c i) ((i :: w).getLast (by simp)) ∧ C.1 ≤ n :=
    fun i hi C => Descartes.list_all σ hσ (AddMonoidHom.fst ℤ ℂ) n R hR (σ c i) i hi (F i).1 C
  have N : ∀ i, (σ c i i).1 ≤ n → (R (σ c i) i).Nodup :=
    fun i hi => Descartes.list_once σ hσ (AddMonoidHom.fst ℤ ℂ) n R hR (σ c i) i hi (F i).1
      (fun w w' hw hw' e => (List.cons.inj (Cpaths i i w w' hw hw' e)).2)
  have sub : ∀ (i : Fin 4) (C : ℤ × ℂ),
      C ∈ (if (σ c i i).1 ≤ n then R (σ c i) i else []) →
      ∃ w : List (Fin 4), List.IsChain (· ≠ ·) (i :: w) ∧
        C = (i :: w).foldl σ c ((i :: w).getLast (by simp)) ∧ C.1 ≤ n := by
    intro i C h
    by_cases hi : (σ c i i).1 ≤ n
    · rw [ite_eq_left hi] at h
      exact (L i hi C).mp h
    · rw [ite_eq_right hi] at h
      simp at h
  have nd : ∀ (f : Fin 4 → List (ℤ × ℂ)) (L : List (Fin 4)), L.Nodup →
      (∀ i ∈ L, (f i).Nodup) →
      (∀ i ∈ L, ∀ i' ∈ L, ∀ C : ℤ × ℂ, C ∈ f i → C ∈ f i' → i = i') →
      (L.flatMap f).Nodup := by
    intro f L
    induction L with
    | nil =>
      intro _ _ _
      simp
    | cons a L ih =>
      intro hL h1 h2
      have hL' := List.nodup_cons.mp hL
      rw [List.flatMap_cons]
      refine List.Nodup.append (h1 a (by simp))
        (ih hL'.2 (fun i hi => h1 i (List.mem_cons_of_mem _ hi))
          (fun i hi i' hi' => h2 i (List.mem_cons_of_mem _ hi) i'
            (List.mem_cons_of_mem _ hi'))) ?_
      intro C hC hC'
      obtain ⟨i', hi', hC2⟩ := List.mem_flatMap.mp hC'
      have e := h2 a (by simp) i' (List.mem_cons_of_mem _ hi') C hC hC2
      rw [← e] at hi'
      exact hL'.1 hi'
  constructor
  · rw [hT]
    refine List.Nodup.append ?_ (nd _ _ (List.nodup_finRange 4) ?_ ?_) ?_
    · exact List.Nodup.map (fun j j' e => Cinj j j' e) ((List.nodup_finRange 4).filter _)
    · intro i _
      show (if (σ c i i).1 ≤ n then R (σ c i) i else []).Nodup
      by_cases hi : (σ c i i).1 ≤ n
      · rw [ite_eq_left hi]
        exact N i hi
      · rw [ite_eq_right hi]
        exact List.nodup_nil
    · intro i _ i' _ C h h'
      obtain ⟨w, hw, e1, _⟩ := sub i C h
      obtain ⟨w', hw', e2, _⟩ := sub i' C h'
      exact (List.cons.inj (Cpaths i i' w w' hw hw' (e1.symm.trans e2))).1
    · intro C h h'
      obtain ⟨j, _, hj⟩ := List.mem_map.mp h
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h'
      obtain ⟨w, hw, e, _⟩ := sub i C hi
      exact Cne j i w hw (hj.trans e)
  · intro C
    rw [hT, List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · rintro (⟨j, hj, hjC⟩ | ⟨i, _, hi⟩)
      · have hj' := (List.mem_filter.mp hj).2
        have h2 : 0 < k j ∧ k j ≤ n := of_decide_eq_true hj'
        have e : C.1 = k j :=
          (congrArg Prod.fst hjC.symm).trans (congrArg Prod.fst (hc j))
        refine ⟨⟨[], j, hjC.symm⟩, ?_, ?_⟩
        · rw [e]
          exact h2.1
        · rw [e]
          exact h2.2
      · obtain ⟨w, hw, e, hb⟩ := sub i C hi
        refine ⟨⟨i :: w, _, e⟩, ?_, hb⟩
        rw [e]
        exact G i w hw
    · rintro ⟨⟨w, l, e⟩, h0, hn⟩
      rcases Descartes.words σ hσ c w l with ⟨j, h⟩ | ⟨i, v, hv, h⟩
      · left
        have e' : C = c j := e.trans h
        have e1 : C.1 = k j :=
          (congrArg Prod.fst e').trans (congrArg Prod.fst (hc j))
        have h2 : 0 < k j ∧ k j ≤ n := by
          rw [e1] at h0 hn
          exact ⟨h0, hn⟩
        refine ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, ?_⟩, e'.symm⟩
        exact decide_eq_true h2
      · right
        have e' : C = (i :: v).foldl σ c ((i :: v).getLast (by simp)) := e.trans h
        have hC : C.1 = (i :: v).foldl τ k ((i :: v).getLast (by simp)) :=
          (congrArg Prod.fst e').trans (P1 _ _)
        have hm : (σ c i i).1 ≤ C.1 := by
          have h3 := (Descartes.grow τ hτ (τ k i) i v hv
            (Descartes.first_swaps k z τ hτ hk ht hred i).1).2
          rw [hC]
          exact le_trans (le_of_eq (P1 [i] i)) h3
        have hi : (σ c i i).1 ≤ n := le_trans hm hn
        refine ⟨i, List.mem_finRange i, ?_⟩
        show C ∈ (if (σ c i i).1 ≤ n then R (σ c i) i else [])
        rw [ite_eq_left hi]
        exact (L i hi C).mpr ⟨v, hv, e', hn⟩

/-- The walk exists, for every limit. -/
theorem Descartes.run_exists (n : ℤ) (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) :
    ∃ R : (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ),
      ∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
        if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then R (σ q i) i else [] := by
  obtain ⟨M, hM⟩ : ∃ M : (Fin 4 → ℤ × ℂ) → ℕ, ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4),
      (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n → M (σ q i) < M q := by
    refine ⟨fun q => ∑ l, (n - (q l).1).toNat, fun q i h => ?_⟩
    show ∑ l, (n - (σ q i l).1).toNat < ∑ l, (n - (q l).1).toNat
    obtain ⟨h1, h2⟩ := h
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hl : l = i
      · rw [hl]
        omega
      · have e : σ q i l = q l := (hσ q i l).trans (by simp [hl])
        exact le_of_eq (by rw [e])
    · omega
  obtain ⟨F, hF⟩ : ∃ F : ℕ → (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ),
      ∀ (m : ℕ) (q : Fin 4 → ℤ × ℂ) (j : Fin 4),
        F (m + 1) q j = q j :: (List.finRange 4).flatMap fun i =>
          if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then F m (σ q i) i else [] :=
    ⟨fun m => Nat.rec (motive := fun _ => (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ))
      (fun _ _ => [])
      (fun _ f q j => q j :: (List.finRange 4).flatMap fun i =>
        if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then f (σ q i) i else []) m,
      fun _ _ _ => rfl⟩
  have st : ∀ (m m' : ℕ) (q : Fin 4 → ℤ × ℂ) (j : Fin 4), M q < m → M q < m' →
      F m q j = F m' q j := by
    intro m
    induction m with
    | zero =>
      intro m' q j h1 _
      exact absurd h1 (Nat.not_lt_zero _)
    | succ m ih =>
      intro m' q j h1 h2
      cases m' with
      | zero => exact absurd h2 (Nat.not_lt_zero _)
      | succ m' =>
        have key : ∀ i : Fin 4,
            (if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then F m (σ q i) i else []) =
            (if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then F m' (σ q i) i else []) := by
          intro i
          by_cases hc : (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n
          · have h3 := hM q i hc
            have h4 : F m (σ q i) i = F m' (σ q i) i :=
              ih m' (σ q i) i (by omega) (by omega)
            rw [h4]
          · exact (ite_eq_right hc).trans (ite_eq_right hc).symm
        exact (hF m q j).trans
          ((congrArg (fun g => q j :: (List.finRange 4).flatMap g) (funext key)).trans
            (hF m' q j).symm)
  refine ⟨fun q j => F (M q + 1) q j, fun q j => ?_⟩
  have key : ∀ i : Fin 4,
      (if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then F (M q) (σ q i) i else []) =
      (if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n
        then F (M (σ q i) + 1) (σ q i) i else []) := by
    intro i
    by_cases hc : (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n
    · have h4 : F (M q) (σ q i) i = F (M (σ q i) + 1) (σ q i) i :=
        st _ _ (σ q i) i (hM q i hc) (Nat.lt_succ_self _)
      rw [h4]
    · exact (ite_eq_right hc).trans (ite_eq_right hc).symm
  exact (hF (M q) q j).trans
    (congrArg (fun g => q j :: (List.finRange 4).flatMap g) (funext key))

/-- A real ring: bends -1, 2, 2 and 3, with the ring of radius 1 around the middle. It meets every condition
of `Descartes.walk`, so that theorem and `Descartes.counts` are about something. -/
theorem Descartes.ring_exists :
    ∃ z : Fin 4 → ℂ,
      (∀ i, (![-1, 2, 2, 3] : Fin 4 → ℤ) i ≠ 0) ∧
      (∀ i j, i ≠ j →
        ‖z i - z j‖ = |1 / ((![-1, 2, 2, 3] i : ℤ) : ℝ) + 1 / ((![-1, 2, 2, 3] j : ℤ) : ℝ)|) ∧
      ∀ m, (∀ j, (![-1, 2, 2, 3] : Fin 4 → ℤ) j ≤ ![-1, 2, 2, 3] m) →
        (![-1, 2, 2, 3] : Fin 4 → ℤ) m ≤ 2 * ∑ j, (![-1, 2, 2, 3] : Fin 4 → ℤ) j - 3 * ![-1, 2, 2, 3] m := by
  have hr : (∑ j, (![-1, 2, 2, 3] : Fin 4 → ℤ) j) ^ 2 =
      2 * ∑ j, (![-1, 2, 2, 3] : Fin 4 → ℤ) j ^ 2 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num
  have hp : ∀ j : Fin 4, j ≠ 0 → 0 < (![-1, 2, 2, 3] : Fin 4 → ℤ) j := by
    decide
  have h0 : (![-1, 2, 2, 3] : Fin 4 → ℤ) 0 < 0 := by
    decide
  obtain ⟨z, hz⟩ := Descartes.every_ring (![-1, 2, 2, 3] : Fin 4 → ℤ) hr ⟨0, h0, hp⟩
  refine ⟨z, ?_, hz, ?_⟩
  · intro i
    by_cases hi : i = 0
    · rw [hi]
      exact ne_of_lt h0
    · exact (hp i hi).ne'
  · intro m _
    rw [Fin.sum_univ_four]
    fin_cases m <;> norm_num

/-- `Descartes.walk` without `ht`: with all four at one place, two circles of bend 2 are the same. -/
theorem Descartes.walk_apart :
    ¬ ∀ (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
      (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
      (n : ℤ) (R : (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ)) (T : List (ℤ × ℂ)),
      (∀ i, k i ≠ 0) →
      (∀ m, (∀ j, k j ≤ k m) → k m ≤ 2 * ∑ j, k j - 3 * k m) →
      (∀ j, c j = (k j, (k j : ℂ) * z j)) →
      (∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
      (∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
        if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then R (σ q i) i else []) →
      (T = ((List.finRange 4).filter fun j => 0 < k j ∧ k j ≤ n).map c ++
        (List.finRange 4).flatMap fun i => if (σ c i i).1 ≤ n then R (σ c i) i else []) →
      T.Nodup ∧
        ∀ C, C ∈ T ↔ (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ n := by
  intro h
  obtain ⟨_, hk, _, hred⟩ := Descartes.ring_exists
  obtain ⟨σ, hσ⟩ : ∃ σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ,
      ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j :=
    ⟨fun q i j => if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j,
      fun _ _ _ => rfl⟩
  obtain ⟨R, hR⟩ := Descartes.run_exists 2 σ hσ
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℤ × ℂ, ∀ j, c j =
      ((![-1, 2, 2, 3] : Fin 4 → ℤ) j, (((![-1, 2, 2, 3] : Fin 4 → ℤ) j : ℤ) : ℂ) * 0) :=
    ⟨fun j => ((![-1, 2, 2, 3] : Fin 4 → ℤ) j,
      (((![-1, 2, 2, 3] : Fin 4 → ℤ) j : ℤ) : ℂ) * 0), fun _ => rfl⟩
  have h1 := (h (![-1, 2, 2, 3] : Fin 4 → ℤ) (fun _ => 0) c σ 2 R _ hk hred hc hσ hR rfl).1
  have h2 := (List.nodup_append.mp h1).1
  have e1 : (![-1, 2, 2, 3] : Fin 4 → ℤ) 1 = (![-1, 2, 2, 3] : Fin 4 → ℤ) 2 := by decide
  have e : c 1 = c 2 :=
    (hc 1).trans ((congrArg (fun t : ℤ => (t, (t : ℂ) * 0)) e1).trans (hc 2).symm)
  have p1 : 0 < (![-1, 2, 2, 3] : Fin 4 → ℤ) 1 ∧ (![-1, 2, 2, 3] : Fin 4 → ℤ) 1 ≤ 2 := by
    decide
  have p2 : 0 < (![-1, 2, 2, 3] : Fin 4 → ℤ) 2 ∧ (![-1, 2, 2, 3] : Fin 4 → ℤ) 2 ≤ 2 := by
    decide
  have m1 : (1 : Fin 4) ∈ (List.finRange 4).filter fun j =>
      0 < (![-1, 2, 2, 3] : Fin 4 → ℤ) j ∧ (![-1, 2, 2, 3] : Fin 4 → ℤ) j ≤ 2 :=
    List.mem_filter.mpr ⟨List.mem_finRange 1, decide_eq_true p1⟩
  have m2 : (2 : Fin 4) ∈ (List.finRange 4).filter fun j =>
      0 < (![-1, 2, 2, 3] : Fin 4 → ℤ) j ∧ (![-1, 2, 2, 3] : Fin 4 → ℤ) j ≤ 2 :=
    List.mem_filter.mpr ⟨List.mem_finRange 2, decide_eq_true p2⟩
  have h3 : (1 : Fin 4) = 2 := List.inj_on_of_nodup_map h2 m1 m2 e
  exact absurd h3 (by decide)

/-- `Descartes.walk` without `hk`: two points with bend 0 would bring in one circle twice. -/
theorem Descartes.walk_flat :
    ¬ ∀ (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
      (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
      (n : ℤ) (R : (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ)) (T : List (ℤ × ℂ)),
      (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|) →
      (∀ m, (∀ j, k j ≤ k m) → k m ≤ 2 * ∑ j, k j - 3 * k m) →
      (∀ j, c j = (k j, (k j : ℂ) * z j)) →
      (∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
      (∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
        if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then R (σ q i) i else []) →
      (T = ((List.finRange 4).filter fun j => 0 < k j ∧ k j ≤ n).map c ++
        (List.finRange 4).flatMap fun i => if (σ c i i).1 ≤ n then R (σ c i) i else []) →
      T.Nodup ∧
        ∀ C, C ∈ T ↔ (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ n := by
  intro h
  obtain ⟨σ, hσ⟩ : ∃ σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ,
      ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j :=
    ⟨fun q i j => if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j,
      fun _ _ _ => rfl⟩
  obtain ⟨R, hR⟩ := Descartes.run_exists 0 σ hσ
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℤ × ℂ, ∀ j, c j = 0 := ⟨fun _ => 0, fun _ => rfl⟩
  have h1 := (h (fun _ => 0) (fun _ => 0) c σ 0 R _ (fun i j _ => by simp)
    (fun m _ => by simp) (fun j => (hc j).trans (Prod.ext (by simp) (by simp))) hσ hR rfl).2
  have e : σ c 0 0 = 0 := (hσ c 0 0).trans (by simp [hc])
  have e1 := congrArg Prod.fst e
  have hle : (σ c 0 0).1 ≤ 0 := le_of_eq e1
  have hm : (0 : ℤ × ℂ) ∈ (if (σ c 0 0).1 ≤ 0 then R (σ c 0) 0 else []) := by
    rw [ite_eq_left hle, hR, e]
    exact List.mem_cons.mpr (Or.inl rfl)
  have h2 := ((h1 (0 : ℤ × ℂ)).mp (List.mem_append.mpr (Or.inr
    (List.mem_flatMap.mpr ⟨0, List.mem_finRange 0, hm⟩)))).2.1
  exact lt_irrefl (0 : ℤ) h2

/-- `Descartes.walk` without `hred`: from bends -1, 6, 2 and 3 the walk never comes to the second circle of
bend 3. -/
theorem Descartes.walk_unreduced :
    ¬ ∀ (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
      (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
      (n : ℤ) (R : (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ)) (T : List (ℤ × ℂ)),
      (∀ i, k i ≠ 0) →
      (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|) →
      (∀ j, c j = (k j, (k j : ℂ) * z j)) →
      (∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
      (∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
        if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then R (σ q i) i else []) →
      (T = ((List.finRange 4).filter fun j => 0 < k j ∧ k j ≤ n).map c ++
        (List.finRange 4).flatMap fun i => if (σ c i i).1 ≤ n then R (σ c i) i else []) →
      T.Nodup ∧
        ∀ C, C ∈ T ↔ (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ n := by
  intro h
  have cs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨k, k0, k1, k2, k3⟩ : ∃ k : Fin 4 → ℤ, k 0 = -1 ∧ k 1 = 6 ∧ k 2 = 2 ∧ k 3 = 3 :=
    ⟨![-1, 6, 2, 3], rfl, rfl, rfl, rfl⟩
  have hr : (∑ j, k j) ^ 2 = 2 * ∑ j, k j ^ 2 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [k0, k1, k2, k3]
  have hp : ∀ j : Fin 4, j ≠ 0 → 0 < k j := by
    intro j hj
    rcases cs j with rfl | rfl | rfl | rfl
    · exact absurd rfl hj
    · omega
    · omega
    · omega
  have hk : ∀ i, k i ≠ 0 := by
    intro i
    rcases cs i with rfl | rfl | rfl | rfl <;> omega
  have h0 : k 0 < 0 := by omega
  obtain ⟨z, hz⟩ := Descartes.every_ring k hr ⟨0, h0, hp⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ,
      ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j :=
    ⟨fun q i j => if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j,
      fun _ _ _ => rfl⟩
  obtain ⟨R, hR⟩ := Descartes.run_exists 3 σ hσ
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℤ × ℂ, ∀ j, c j = (k j, (k j : ℂ) * z j) :=
    ⟨fun j => (k j, (k j : ℂ) * z j), fun _ => rfl⟩
  have h1 := (h k z c σ 3 R _ hk hz hc hσ hR rfl).2
  have hom : ∀ (V B : Type) [AddCommGroup V] [CommRing B] (f : V →+ B) (q : Fin 4 → V)
      (i : Fin 4), f ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i) =
        2 * ∑ l, f (q l) - 3 * f (q i) := by
    intro V B _ _ f q i
    simp only [map_sub, map_zsmul, map_sum, zsmul_eq_mul, Int.cast_ofNat]
  have c1 : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4),
      ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i).1 = 2 * ∑ l, (q l).1 - 3 * (q i).1 := by
    intro q i
    have h := hom (ℤ × ℂ) ℤ (AddMonoidHom.fst ℤ ℂ) q i
    exact h
  have c2 : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4),
      ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i).2 = 2 * ∑ l, (q l).2 - 3 * (q i).2 := by
    intro q i
    have h := hom (ℤ × ℂ) ℂ (AddMonoidHom.snd ℤ ℂ) q i
    exact h
  have en : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4),
      σ q i i = (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i := fun q i =>
    (hσ q i i).trans (ite_eq_left rfl)
  have eo : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), j ≠ i → σ q i j = q j := fun q i j hj =>
    (hσ q i j).trans (ite_eq_right hj)
  have e1 : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4), (σ q i i).1 =
      2 * ((q 0).1 + (q 1).1 + (q 2).1 + (q 3).1) - 3 * (q i).1 := by
    intro q i
    rw [en, c1, Fin.sum_univ_four]
  have e2 : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4), (σ q i i).2 =
      2 * ((q 0).2 + (q 1).2 + (q 2).2 + (q 3).2) - 3 * (q i).2 := by
    intro q i
    rw [en, c2, Fin.sum_univ_four]
  have ck : ∀ j, (c j).1 = k j := fun j => congrArg Prod.fst (hc j)
  have ck2 : ∀ j, (c j).2 = (k j : ℂ) * z j := fun j => congrArg Prod.snd (hc j)
  have d0 : (c 0).1 = -1 := (ck 0).trans k0
  have d1 : (c 1).1 = 6 := (ck 1).trans k1
  have d2 : (c 2).1 = 2 := (ck 2).trans k2
  have d3 : (c 3).1 = 3 := (ck 3).trans k3
  have s0 : (σ c 0 0).1 = 23 := by
    have t := e1 c 0
    omega
  have s1 : (σ c 1 1).1 = 2 := by
    have t := e1 c 1
    omega
  have s2 : (σ c 2 2).1 = 14 := by
    have t := e1 c 2
    omega
  have s3 : (σ c 3 3).1 = 11 := by
    have t := e1 c 3
    omega
  have b0 : (σ c 1 0).1 = -1 := (congrArg Prod.fst (eo c 1 0 (by decide))).trans d0
  have b2 : (σ c 1 2).1 = 2 := (congrArg Prod.fst (eo c 1 2 (by decide))).trans d2
  have b3 : (σ c 1 3).1 = 3 := (congrArg Prod.fst (eo c 1 3 (by decide))).trans d3
  have u0 : (σ (σ c 1) 0 0).1 = 15 := by
    have t := e1 (σ c 1) 0
    omega
  have u1 : (σ (σ c 1) 1 1).1 = 6 := by
    have t := e1 (σ c 1) 1
    omega
  have u2 : (σ (σ c 1) 2 2).1 = 6 := by
    have t := e1 (σ c 1) 2
    omega
  have u3 : (σ (σ c 1) 3 3).1 = 3 := by
    have t := e1 (σ c 1) 3
    omega
  have hne : c 3 = σ (σ c 1) 3 3 → False := by
    intro e
    have e' : (c 3).2 = (σ (σ c 1) 3 3).2 := congrArg Prod.snd e
    rw [e2 (σ c 1) 3, eo c 1 0 (by decide), eo c 1 2 (by decide), eo c 1 3 (by decide),
      e2 c 1, ck2 0, ck2 1, ck2 2, ck2 3, k0, k1, k2, k3] at e'
    push_cast at e'
    have e3 : z 3 - z 0 = 2 * (z 1 - z 2) := by
      linear_combination (-1 / 6 : ℂ) * e'
    have n1 := hz 3 0 (by decide)
    have n2 := hz 1 2 (by decide)
    rw [k3, k0] at n1
    rw [k1, k2] at n2
    have two : ‖(2 : ℂ)‖ = 2 := by norm_num
    have n3 : ‖z 3 - z 0‖ = 2 * ‖z 1 - z 2‖ := by
      rw [e3, norm_mul, two]
    have v1 : |1 / ((3 : ℤ) : ℝ) + 1 / ((-1 : ℤ) : ℝ)| = 2 / 3 := by
      have t : 1 / ((3 : ℤ) : ℝ) + 1 / ((-1 : ℤ) : ℝ) = -(2 / 3) := by norm_num
      rw [t, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    have v2 : |1 / ((6 : ℤ) : ℝ) + 1 / ((2 : ℤ) : ℝ)| = 2 / 3 := by
      have t : 1 / ((6 : ℤ) : ℝ) + 1 / ((2 : ℤ) : ℝ) = 2 / 3 := by norm_num
      rw [t, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    rw [n1, n2, v1, v2] at n3
    norm_num at n3
  have hmem := (h1 (σ (σ c 1) 3 3)).mpr ⟨⟨[1, 3], 3, rfl⟩, by omega, by omega⟩
  rcases List.mem_append.mp hmem with hm | hm
  · obtain ⟨j, _, e⟩ := List.mem_map.mp hm
    have e' : (c j).1 = 3 := (congrArg Prod.fst e).trans u3
    rcases cs j with rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · exact hne e
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hm
    have hi' : σ (σ c 1) 3 3 ∈ (if (σ c i i).1 ≤ 3 then R (σ c i) i else []) := hi
    by_cases hle : (σ c i i).1 ≤ 3
    · rw [ite_eq_left hle] at hi'
      have i1 : i = 1 := by
        clear hi hi'
        rcases cs i with rfl | rfl | rfl | rfl
        · exfalso
          omega
        · rfl
        · exfalso
          omega
        · exfalso
          omega
      subst i1
      rw [hR] at hi'
      rcases List.mem_cons.mp hi' with e | hi2
      · have e' : (σ (σ c 1) 3 3).1 = (σ c 1 1).1 := congrArg Prod.fst e
        omega
      · obtain ⟨m, _, hm2⟩ := List.mem_flatMap.mp hi2
        have hm3 : σ (σ c 1) 3 3 ∈
            (if (σ c 1 m).1 < (σ (σ c 1) m m).1 ∧ (σ (σ c 1) m m).1 ≤ 3
              then R (σ (σ c 1) m) m else []) := hm2
        have no : ¬ ((σ c 1 m).1 < (σ (σ c 1) m m).1 ∧ (σ (σ c 1) m m).1 ≤ 3) := by
          clear hm2 hm3
          rcases cs m with rfl | rfl | rfl | rfl <;> omega
        rw [ite_eq_right no] at hm3
        simp at hm3
    · rw [ite_eq_right hle] at hi'
      simp at hi'

/-- Every ring can be made into a reduced one by swaps, as the programs do with a ring that the user gives:
four circles that touch each other, with one negative bend, lead to four that are reduced and still
touch. -/
theorem Descartes.first_ring (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
    (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (hn : ∃ m, k m < 0 ∧ ∀ j, j ≠ m → 0 < k j) (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|)
    (hc : ∀ j, c j = (k j, (k j : ℂ) * z j))
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) :
    ∃ (w : List (Fin 4)) (k' : Fin 4 → ℤ) (z' : Fin 4 → ℂ),
      (∀ j, w.foldl σ c j = (k' j, (k' j : ℂ) * z' j)) ∧ (∀ i, k' i ≠ 0) ∧
      (∀ i j, i ≠ j → ‖z' i - z' j‖ = |1 / (k' i : ℝ) + 1 / (k' j : ℝ)|) ∧
      ∀ m, (∀ j, k' j ≤ k' m) → k' m ≤ 2 * ∑ j, k' j - 3 * k' m := by
  have cs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have other : ∀ n : Fin 4, ∃ j : Fin 4, j ≠ n := by decide
  have tn : ∀ a b : ℤ, 0 < b → a < b → a.toNat < b.toNat := by
    intro a b h1 h2
    omega
  have dl : ∀ a b c d : ℤ, a < 0 → 0 < b → 0 < c → 0 < d →
      (a + b + c + d) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) →
      0 < 2 * (a + b + c + d) - 3 * d := by
    intro a b c d ha hb hc hd h
    have e : d * (2 * (a + b + c + d) - 3 * d) =
        (b - c) ^ 2 + a ^ 2 + 2 * ((-a) * (b + c)) := by
      linear_combination h
    have e1 : 0 < (-a) * (b + c) := mul_pos (by linarith) (by linarith)
    have e2 : 0 < d * (2 * (a + b + c + d) - 3 * d) := by
      rw [e]
      have t1 := sq_nonneg (b - c)
      have t2 := sq_nonneg a
      linarith
    rcases mul_pos_iff.mp e2 with p | p
    · exact p.2
    · exact absurd p.1 (not_lt.mpr hd.le)
  have pq : ∀ n m : Fin 4, m ≠ n → ∃ p q : Fin 4, p ≠ n ∧ q ≠ n ∧
      ∀ f : Fin 4 → ℤ, f 0 + f 1 + f 2 + f 3 = f n + f p + f q + f m := by
    intro n m h
    rcases cs n with rfl | rfl | rfl | rfl <;> rcases cs m with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl h
        | (refine ⟨0, 1, by decide, by decide, fun f => ?_⟩; ring1)
        | (refine ⟨0, 2, by decide, by decide, fun f => ?_⟩; ring1)
        | (refine ⟨0, 3, by decide, by decide, fun f => ?_⟩; ring1)
        | (refine ⟨1, 2, by decide, by decide, fun f => ?_⟩; ring1)
        | (refine ⟨1, 3, by decide, by decide, fun f => ?_⟩; ring1)
        | (refine ⟨2, 3, by decide, by decide, fun f => ?_⟩; ring1)
  have hom : ∀ (V B : Type) [AddCommGroup V] [CommRing B] (f : V →+ B) (q : Fin 4 → V)
      (i : Fin 4), f ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i) =
        2 * ∑ l, f (q l) - 3 * f (q i) := by
    intro V B _ _ f q i
    simp only [map_sub, map_zsmul, map_sum, zsmul_eq_mul, Int.cast_ofNat]
  have c1 : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4),
      ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i).1 = 2 * ∑ l, (q l).1 - 3 * (q i).1 := by
    intro q i
    have h := hom (ℤ × ℂ) ℤ (AddMonoidHom.fst ℤ ℂ) q i
    exact h
  have c2 : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4),
      ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i).2 = 2 * ∑ l, (q l).2 - 3 * (q i).2 := by
    intro q i
    have h := hom (ℤ × ℂ) ℂ (AddMonoidHom.snd ℤ ℂ) q i
    exact h
  have main : ∀ (N : ℕ) (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ),
      (∑ j, (k j).toNat) < N →
      (∃ m, k m < 0 ∧ ∀ j, j ≠ m → 0 < k j) →
      (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|) →
      (∀ j, c j = (k j, (k j : ℂ) * z j)) →
      ∃ (w : List (Fin 4)) (k' : Fin 4 → ℤ) (z' : Fin 4 → ℂ),
        (∀ j, w.foldl σ c j = (k' j, (k' j : ℂ) * z' j)) ∧ (∀ i, k' i ≠ 0) ∧
        (∀ i j, i ≠ j → ‖z' i - z' j‖ = |1 / (k' i : ℝ) + 1 / (k' j : ℝ)|) ∧
        ∀ m, (∀ j, k' j ≤ k' m) → k' m ≤ 2 * ∑ j, k' j - 3 * k' m := by
    intro N
    induction N with
    | zero =>
      intro k z c hN
      exact absurd hN (Nat.not_lt_zero _)
    | succ N ih =>
      intro k z c hN hn ht hc
      obtain ⟨n, hneg, hpos⟩ := hn
      have hk : ∀ i, k i ≠ 0 := by
        intro i
        by_cases hi : i = n
        · rw [hi]
          exact ne_of_lt hneg
        · exact (hpos i hi).ne'
      by_cases hred : ∀ m, (∀ j, k j ≤ k m) → k m ≤ 2 * ∑ j, k j - 3 * k m
      · exact ⟨[], k, z, hc, hk, ht, hred⟩
      · obtain ⟨m, hm1⟩ := not_forall.mp hred
        obtain ⟨hm, hm2⟩ := Classical.not_imp.mp hm1
        have hlt := not_le.mp hm2
        have hmn : m ≠ n := by
          intro e
          obtain ⟨j, hj⟩ := other n
          have t1 := hpos j hj
          have t2 := hm j
          rw [e] at t2
          linarith
        have hdp : 0 < k m := hpos m hmn
        have h := Descartes.rule (fun i => (k i : ℝ)) z
          (fun i => Int.cast_ne_zero.mpr (hk i)) ht
        have h' : (k 0 + k 1 + k 2 + k 3) ^ 2 =
            2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
          simp only [Fin.sum_univ_four] at h
          exact_mod_cast h
        obtain ⟨p, q, hp, hq, hs⟩ := pq n m hmn
        have s1 : k 0 + k 1 + k 2 + k 3 = k n + k p + k q + k m := hs k
        have s2 : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 =
            k n ^ 2 + k p ^ 2 + k q ^ 2 + k m ^ 2 := hs (fun i => k i ^ 2)
        have h2 : (k n + k p + k q + k m) ^ 2 =
            2 * (k n ^ 2 + k p ^ 2 + k q ^ 2 + k m ^ 2) := by
          rw [← s1, ← s2]
          exact h'
        have hL := dl (k n) (k p) (k q) (k m) hneg (hpos p hp) (hpos q hq) hdp h2
        rw [← s1] at hL
        have hsum : ∑ j, k j = k 0 + k 1 + k 2 + k 3 := Fin.sum_univ_four k
        obtain ⟨L, hLd⟩ : ∃ L : ℤ, L = 2 * ∑ l, k l - 3 * k m := ⟨_, rfl⟩
        have hL0 : 0 < L := by
          rw [hLd, hsum]
          exact hL
        have hLt : L < k m := by
          rw [hLd]
          exact hlt
        have hLr : (L : ℝ) = 2 * ∑ j, (k j : ℝ) - 3 * (k m : ℝ) := by
          exact_mod_cast hLd
        have hLc : (L : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hL0.ne'
        obtain ⟨W, hW⟩ : ∃ W : ℂ, (L : ℂ) * W =
            2 * ∑ j, (k j : ℂ) * z j - 3 * ((k m : ℂ) * z m) :=
          ⟨(L : ℂ)⁻¹ * (2 * ∑ j, (k j : ℂ) * z j - 3 * ((k m : ℂ) * z m)),
            mul_inv_cancel_left₀ hLc _⟩
        have hWr : ((L : ℝ) : ℂ) * W =
            2 * ∑ j, ((k j : ℝ) : ℂ) * z j - 3 * (((k m : ℝ) : ℂ) * z m) := by
          simp only [Complex.ofReal_intCast]
          exact hW
        have hkr : ∀ i, (k i : ℝ) ≠ 0 := fun i => Int.cast_ne_zero.mpr (hk i)
        have T := (Descartes.other_circle (fun j => (k j : ℝ)) z hkr ht m (L : ℝ) W).mpr
          (Or.inr ⟨hLr, hWr⟩)
        obtain ⟨K, K1, K2⟩ : ∃ K : Fin 4 → ℤ, K m = L ∧ ∀ j, j ≠ m → K j = k j :=
          ⟨fun j => if j = m then L else k j, by simp, fun j hj => by simp [hj]⟩
        obtain ⟨Z, Z1, Z2⟩ : ∃ Z : Fin 4 → ℂ, Z m = W ∧ ∀ j, j ≠ m → Z j = z j :=
          ⟨fun j => if j = m then W else z j, by simp, fun j hj => by simp [hj]⟩
        have f1 : ∀ i, (c i).1 = k i := fun i => congrArg Prod.fst (hc i)
        have f2 : ∀ i, (c i).2 = (k i : ℂ) * z i := fun i => congrArg Prod.snd (hc i)
        have hlast : L.toNat < (k m).toNat := tn L (k m) hdp hLt
        have hdec : (∑ j, (K j).toNat) < ∑ j, (k j).toNat := by
          refine Finset.sum_lt_sum (fun l _ => ?_) ⟨m, Finset.mem_univ m, ?_⟩
          · by_cases hl : l = m
            · rw [hl, K1]
              exact hlast.le
            · exact le_of_eq (by rw [K2 l hl])
          · rw [K1]
            exact hlast
        have hn' : ∃ m, K m < 0 ∧ ∀ j, j ≠ m → 0 < K j := by
          refine ⟨n, ?_, fun j hj => ?_⟩
          · rw [K2 n (Ne.symm hmn)]
            exact hneg
          · by_cases hjm : j = m
            · rw [hjm, K1]
              exact hL0
            · rw [K2 j hjm]
              exact hpos j hj
        have ht' : ∀ i j, i ≠ j → ‖Z i - Z j‖ = |1 / (K i : ℝ) + 1 / (K j : ℝ)| := by
          intro i j hij
          by_cases hi : i = m
          · have hj : j ≠ m := fun e => hij (hi.trans e.symm)
            rw [hi, K1, Z1, K2 j hj, Z2 j hj]
            exact T j hj
          · by_cases hj : j = m
            · rw [hj, K1, Z1, K2 i hi, Z2 i hi, norm_sub_rev, add_comm (1 / (k i : ℝ))]
              exact T i hi
            · rw [K2 i hi, K2 j hj, Z2 i hi, Z2 j hj]
              exact ht i j hij
        have hc' : ∀ j, σ c m j = (K j, (K j : ℂ) * Z j) := by
          intro j
          rw [hσ]
          by_cases hj : j = m
          · rw [ite_eq_left hj, hj, K1, Z1]
            refine Prod.ext ?_ ?_
            · rw [c1]
              simp only [f1]
              exact hLd.symm
            · rw [c2]
              simp only [f2]
              exact hW.symm
          · rw [ite_eq_right hj, K2 j hj, Z2 j hj]
            exact hc j
        obtain ⟨w, k', z', r1, r2⟩ := ih K Z (σ c m)
          (lt_of_lt_of_le hdec (Nat.le_of_lt_succ hN)) hn' ht' hc'
        exact ⟨m :: w, k', z', r1, r2⟩
  exact main _ k z c (Nat.lt_succ_self _) hn ht hc

/-- Whole numbers. Start with four circles that touch each other, whose bends are whole numbers, one of them
negative and the others positive. `c` holds each circle as its bend and its bend times its place. `σ q i`
swaps circle `i` of the four circles `q` for the other one. After any row of swaps `w` the four circles
at hand touch each other again, and their bends are whole numbers and not 0. -/
theorem Descartes.whole (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
    (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (hn : ∃ m, k m < 0 ∧ ∀ j, j ≠ m → 0 < k j) (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|)
    (hc : ∀ j, c j = (k j, (k j : ℂ) * z j))
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (w : List (Fin 4)) :
    ∃ z' : Fin 4 → ℂ, (∀ i, (w.foldl σ c i).1 ≠ 0) ∧
      (∀ i, (w.foldl σ c i).2 = ((w.foldl σ c i).1 : ℂ) * z' i) ∧
      ∀ i j, i ≠ j → ‖z' i - z' j‖ = |1 / ((w.foldl σ c i).1 : ℝ) + 1 / ((w.foldl σ c j).1 : ℝ)| := by
  obtain ⟨w0, k', z0, e, hk, ht', hred⟩ := Descartes.first_ring k z c σ hn ht hc hσ
  have undo : ∀ (u : List (Fin 4)) (q : Fin 4 → ℤ × ℂ),
      u.reverse.foldl σ (u.foldl σ q) = q := by
    intro u
    induction u with
    | nil =>
      intro q
      rfl
    | cons n u ih =>
      intro q
      rw [List.reverse_cons, List.foldl_append]
      show σ (u.reverse.foldl σ (u.foldl σ (σ q n))) n = q
      rw [ih (σ q n)]
      exact Descartes.back σ hσ q n
  have H : w.foldl σ c = (w0.reverse ++ w).foldl σ (w0.foldl σ c) := by
    rw [List.foldl_append, undo w0 c]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin 4 → ℤ × ℂ × ℝ) → Fin 4 → Fin 4 → ℤ × ℂ × ℝ,
      ∀ (q : Fin 4 → ℤ × ℂ × ℝ) (i j : Fin 4), ρ q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j :=
    ⟨fun q i j => if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j,
      fun _ _ _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin 4 → ℤ × ℂ × ℝ,
      ∀ j, d j = (k' j, (k' j : ℂ) * z0 j, k' j * ‖z0 j‖ ^ 2 - 1 / k' j) :=
    ⟨fun j => (k' j, (k' j : ℂ) * z0 j, k' j * ‖z0 j‖ ^ 2 - 1 / k' j), fun _ => rfl⟩
  have proj : ∀ (V W : Type) [AddCommGroup V] [AddCommGroup W] (f : V →+ W)
      (s : (Fin 4 → V) → Fin 4 → Fin 4 → V) (t : (Fin 4 → W) → Fin 4 → Fin 4 → W),
      (∀ (q : Fin 4 → V) (i j : Fin 4), s q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
      (∀ (q : Fin 4 → W) (i j : Fin 4), t q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
      ∀ (w : List (Fin 4)) (q : Fin 4 → V) (p : Fin 4 → W), (∀ j, f (q j) = p j) →
        ∀ l, f (w.foldl s q l) = w.foldl t p l := by
    intro V W _ _ f s t hs hs' w
    induction w with
    | nil =>
      intro q p h l
      exact h l
    | cons m w ih =>
      intro q p h l
      rw [List.foldl_cons, List.foldl_cons]
      refine ih (s q m) (t p m) (fun j => ?_) l
      rw [hs, hs']
      by_cases hj : j = m
      · rw [ite_eq_left hj, ite_eq_left hj]
        simp only [map_sub, map_zsmul, map_sum, h]
      · rw [ite_eq_right hj, ite_eq_right hj]
        exact h j
  have e0 : ∀ j, ((d j).1, (d j).2.1) = w0.foldl σ c j := fun j =>
    (congrArg (fun t : ℤ × ℂ × ℝ => (t.1, t.2.1)) (hd j)).trans (e j).symm
  have P2 : ∀ (u : List (Fin 4)) (l : Fin 4),
      ((u.foldl ρ d l).1, (u.foldl ρ d l).2.1) = u.foldl σ (w0.foldl σ c) l :=
    fun u l => proj (ℤ × ℂ × ℝ) (ℤ × ℂ)
      ((AddMonoidHom.fst ℤ (ℂ × ℝ)).prod
        ((AddMonoidHom.fst ℂ ℝ).comp (AddMonoidHom.snd ℤ (ℂ × ℝ)))) ρ σ hρ hσ u d
      (w0.foldl σ c) e0 l
  obtain ⟨k2, z2, hk2, ht2, e2⟩ :=
    Descartes.carry k' z0 d ρ hk ht' hred hd hρ (w0.reverse ++ w)
  have E : ∀ l, w.foldl σ c l = (k2 l, (k2 l : ℂ) * z2 l) := fun l =>
    (congrFun H l).trans ((P2 (w0.reverse ++ w) l).symm.trans
      (congrArg (fun t : ℤ × ℂ × ℝ => (t.1, t.2.1)) (e2 l)))
  have E1 : ∀ l, (w.foldl σ c l).1 = k2 l := fun l => congrArg Prod.fst (E l)
  have E2 : ∀ l, (w.foldl σ c l).2 = (k2 l : ℂ) * z2 l := fun l => congrArg Prod.snd (E l)
  refine ⟨z2, ?_, ?_, ?_⟩
  · intro i
    rw [E1 i]
    exact hk2 i
  · intro i
    rw [E2 i, E1 i]
  · intro i j hij
    rw [E1 i, E1 j]
    exact ht2 i j hij

/-- `Descartes.whole` without `hn`: from bends 1, 1, 4 and 12, which touch each other, one swap leads to bend
0, a straight line. -/
theorem Descartes.whole_outside :
    ¬ ∀ (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
      (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ),
      (∀ i, k i ≠ 0) → (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|) →
      (∀ j, c j = (k j, (k j : ℂ) * z j)) →
      (∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
      ∀ (w : List (Fin 4)) (i : Fin 4), (w.foldl σ c i).1 ≠ 0 := by
  intro h
  have cs : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨z, hz, _⟩ := Descartes.other_line
  obtain ⟨σ, hσ⟩ : ∃ σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ,
      ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
        if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j :=
    ⟨fun q i j => if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j,
      fun _ _ _ => rfl⟩
  obtain ⟨k, k0, k1, k2, k3⟩ : ∃ k : Fin 4 → ℤ, k 0 = 1 ∧ k 1 = 1 ∧ k 2 = 4 ∧ k 3 = 12 :=
    ⟨![1, 1, 4, 12], rfl, rfl, rfl, rfl⟩
  have hk : ∀ i, k i ≠ 0 := by
    intro i
    rcases cs i with rfl | rfl | rfl | rfl <;> omega
  have hkr : ∀ i, (k i : ℝ) = (![1, 1, 4, 12] : Fin 4 → ℝ) i := by
    intro i
    rcases cs i with rfl | rfl | rfl | rfl
    · rw [k0]
      norm_num
    · rw [k1]
      norm_num
    · rw [k2]
      norm_num
    · rw [k3]
      norm_num
  have ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)| := by
    intro i j hij
    rw [hkr i, hkr j]
    exact hz i j hij
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℤ × ℂ, ∀ j, c j = (k j, (k j : ℂ) * z j) :=
    ⟨fun j => (k j, (k j : ℂ) * z j), fun _ => rfl⟩
  have h1 := h k z c σ hk ht hc hσ [3] 3
  have hom : ∀ (V B : Type) [AddCommGroup V] [CommRing B] (f : V →+ B) (q : Fin 4 → V)
      (i : Fin 4), f ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i) =
        2 * ∑ l, f (q l) - 3 * f (q i) := by
    intro V B _ _ f q i
    simp only [map_sub, map_zsmul, map_sum, zsmul_eq_mul, Int.cast_ofNat]
  have c1 : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4),
      ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i).1 = 2 * ∑ l, (q l).1 - 3 * (q i).1 := by
    intro q i
    have h := hom (ℤ × ℂ) ℤ (AddMonoidHom.fst ℤ ℂ) q i
    exact h
  have en : σ c 3 3 = (2 : ℤ) • ∑ l, c l - (3 : ℤ) • c 3 :=
    (hσ c 3 3).trans (ite_eq_left rfl)
  have d0 : (c 0).1 = 1 := (congrArg Prod.fst (hc 0)).trans k0
  have d1 : (c 1).1 = 1 := (congrArg Prod.fst (hc 1)).trans k1
  have d2 : (c 2).1 = 4 := (congrArg Prod.fst (hc 2)).trans k2
  have d3 : (c 3).1 = 12 := (congrArg Prod.fst (hc 3)).trans k3
  have e1 : (σ c 3 3).1 = 0 := by
    rw [en, c1, Fin.sum_univ_four]
    omega
  exact h1 e1

/-- The ring of bend -1 with two circles of bend 2 and one of bend 3 in it: swaps reach 8 circles with a
positive bend up to 10, 168 up to 100 and 3,328 up to 1,000, for every way to lay out the first four. -/
theorem Descartes.counts (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
    (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (ht : ∀ i j, i ≠ j →
      ‖z i - z j‖ = |1 / ((![-1, 2, 2, 3] i : ℤ) : ℝ) + 1 / ((![-1, 2, 2, 3] j : ℤ) : ℝ)|)
    (hc : ∀ j, c j = (![-1, 2, 2, 3] j, ((![-1, 2, 2, 3] j : ℤ) : ℂ) * z j))
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) :
    ∀ p ∈ ([(10, 8), (100, 168), (1000, 3328)] : List (ℤ × ℕ)),
      Set.ncard {C : ℤ × ℂ |
        (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ p.1} = p.2 := by
  obtain ⟨G, G0, GS, C1, C2, C3⟩ : ∃ G : ℤ → ℕ → ℤ → ℤ → ℤ → ℤ → ℕ,
      (∀ n a b x y, G n 0 a b x y = 10000) ∧
      (∀ n m a b x y, G n (m + 1) a b x y = 1 +
        (if a < 2 * (a + b + x + y) - 3 * a ∧ 2 * (a + b + x + y) - 3 * a ≤ n
          then G n m (2 * (a + b + x + y) - 3 * a) b x y else 0) +
        (if b < 2 * (a + b + x + y) - 3 * b ∧ 2 * (a + b + x + y) - 3 * b ≤ n
          then G n m a (2 * (a + b + x + y) - 3 * b) x y else 0) +
        (if x < 2 * (a + b + x + y) - 3 * x ∧ 2 * (a + b + x + y) - 3 * x ≤ n
          then G n m a b (2 * (a + b + x + y) - 3 * x) y else 0) +
        (if y < 2 * (a + b + x + y) - 3 * y ∧ 2 * (a + b + x + y) - 3 * y ≤ n
          then G n m a b x (2 * (a + b + x + y) - 3 * y) else 0)) ∧
      (3 + (if (15 : ℤ) ≤ 10 then G 10 100 15 2 2 3 else 0) +
        (if (6 : ℤ) ≤ 10 then G 10 100 (-1) 6 2 3 else 0) +
        (if (6 : ℤ) ≤ 10 then G 10 100 (-1) 2 6 3 else 0) +
        (if (3 : ℤ) ≤ 10 then G 10 100 (-1) 2 2 3 else 0) = 8) ∧
      (3 + (if (15 : ℤ) ≤ 100 then G 100 100 15 2 2 3 else 0) +
        (if (6 : ℤ) ≤ 100 then G 100 100 (-1) 6 2 3 else 0) +
        (if (6 : ℤ) ≤ 100 then G 100 100 (-1) 2 6 3 else 0) +
        (if (3 : ℤ) ≤ 100 then G 100 100 (-1) 2 2 3 else 0) = 168) ∧
      (3 + (if (15 : ℤ) ≤ 1000 then G 1000 100 15 2 2 3 else 0) +
        (if (6 : ℤ) ≤ 1000 then G 1000 100 (-1) 6 2 3 else 0) +
        (if (6 : ℤ) ≤ 1000 then G 1000 100 (-1) 2 6 3 else 0) +
        (if (3 : ℤ) ≤ 1000 then G 1000 100 (-1) 2 2 3 else 0) = 3328) := by
    refine ⟨fun n m => Nat.rec (motive := fun _ => ℤ → ℤ → ℤ → ℤ → ℕ)
      (fun _ _ _ _ => 10000)
      (fun _ f a b x y => 1 +
        (if a < 2 * (a + b + x + y) - 3 * a ∧ 2 * (a + b + x + y) - 3 * a ≤ n
          then f (2 * (a + b + x + y) - 3 * a) b x y else 0) +
        (if b < 2 * (a + b + x + y) - 3 * b ∧ 2 * (a + b + x + y) - 3 * b ≤ n
          then f a (2 * (a + b + x + y) - 3 * b) x y else 0) +
        (if x < 2 * (a + b + x + y) - 3 * x ∧ 2 * (a + b + x + y) - 3 * x ≤ n
          then f a b (2 * (a + b + x + y) - 3 * x) y else 0) +
        (if y < 2 * (a + b + x + y) - 3 * y ∧ 2 * (a + b + x + y) - 3 * y ≤ n
          then f a b x (2 * (a + b + x + y) - 3 * y) else 0)) m,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
  have e4 : List.finRange 4 = [0, 1, 2, 3] := by
    decide
  have fl : ∀ f : Fin 4 → List (ℤ × ℂ), ((List.finRange 4).flatMap f).length =
      (f 0).length + (f 1).length + (f 2).length + (f 3).length := by
    intro f
    rw [e4]
    simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil]
    omega
  have hom : ∀ (V B : Type) [AddCommGroup V] [CommRing B] (f : V →+ B) (q : Fin 4 → V)
      (i : Fin 4), f ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i) =
        2 * ∑ l, f (q l) - 3 * f (q i) := by
    intro V B _ _ f q i
    simp only [map_sub, map_zsmul, map_sum, zsmul_eq_mul, Int.cast_ofNat]
  have c1 : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4),
      ((2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i).1 = 2 * ∑ l, (q l).1 - 3 * (q i).1 := by
    intro q i
    have h := hom (ℤ × ℂ) ℤ (AddMonoidHom.fst ℤ ℂ) q i
    exact h
  have en : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4),
      σ q i i = (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i := fun q i =>
    (hσ q i i).trans (ite_eq_left rfl)
  have eo : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), j ≠ i → σ q i j = q j := fun q i j hj =>
    (hσ q i j).trans (ite_eq_right hj)
  have e1 : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4), (σ q i i).1 =
      2 * ((q 0).1 + (q 1).1 + (q 2).1 + (q 3).1) - 3 * (q i).1 := by
    intro q i
    rw [en, c1, Fin.sum_univ_four]
  have d0' := congrArg Prod.fst (hc 0)
  have d1' := congrArg Prod.fst (hc 1)
  have d2' := congrArg Prod.fst (hc 2)
  have d3' := congrArg Prod.fst (hc 3)
  have d0 : (c 0).1 = -1 := d0'
  have d1 : (c 1).1 = 2 := d1'
  have d2 : (c 2).1 = 2 := d2'
  have d3 : (c 3).1 = 3 := d3'
  clear d0' d1' d2' d3'
  have s0 : (σ c 0 0).1 = 15 := by
    have t := e1 c 0
    omega
  have s1 : (σ c 1 1).1 = 6 := by
    have t := e1 c 1
    omega
  have s2 : (σ c 2 2).1 = 6 := by
    have t := e1 c 2
    omega
  have s3 : (σ c 3 3).1 = 3 := by
    have t := e1 c 3
    omega
  have ch : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (L : List (ℤ × ℂ)) (g : ℕ),
      (P ↔ Q) → (g < 10000 → L.length = g) → (if Q then g else 0) < 10000 →
      (if P then L else []).length = if Q then g else 0 := by
    intro P Q _ _ L g hPQ hg hl
    by_cases hQ : Q
    · have hP : P := hPQ.mpr hQ
      rw [ite_eq_left hQ] at hl
      rw [ite_eq_left hQ, ite_eq_left hP]
      exact hg hl
    · have hP : ¬ P := fun h => hQ (hPQ.mp h)
      rw [ite_eq_right hQ, ite_eq_right hP]
      first
        | done
        | rfl
  have sp : ∀ x0 x1 x2 x3 : ℕ, 1 + x0 + x1 + x2 + x3 < 10000 →
      x0 < 10000 ∧ x1 < 10000 ∧ x2 < 10000 ∧ x3 < 10000 := by
    intro x0 x1 x2 x3 h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have sp2 : ∀ x0 x1 x2 x3 N : ℕ, 3 + x0 + x1 + x2 + x3 = N → N < 10000 →
      x0 < 10000 ∧ x1 < 10000 ∧ x2 < 10000 ∧ x3 < 10000 := by
    intro x0 x1 x2 x3 N h h'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have comb : ∀ y0 y1 y2 y3 x0 x1 x2 x3 : ℕ, y0 = x0 → y1 = x1 → y2 = x2 → y3 = x3 →
      y0 + y1 + y2 + y3 + 1 = 1 + x0 + x1 + x2 + x3 := by
    intro y0 y1 y2 y3 x0 x1 x2 x3 h0 h1 h2 h3
    omega
  have comb2 : ∀ y0 y1 y2 y3 x0 x1 x2 x3 : ℕ, y0 = x0 → y1 = x1 → y2 = x2 → y3 = x3 →
      3 + (y0 + y1 + y2 + y3) = 3 + x0 + x1 + x2 + x3 := by
    intro y0 y1 y2 y3 x0 x1 x2 x3 h0 h1 h2 h3
    omega
  have main : ∀ (n : ℤ) (N : ℕ),
      ((List.finRange 4).filter fun j =>
        0 < (![-1, 2, 2, 3] : Fin 4 → ℤ) j ∧ (![-1, 2, 2, 3] : Fin 4 → ℤ) j ≤ n).length = 3 →
      (3 + (if (15 : ℤ) ≤ n then G n 100 15 2 2 3 else 0) +
        (if (6 : ℤ) ≤ n then G n 100 (-1) 6 2 3 else 0) +
        (if (6 : ℤ) ≤ n then G n 100 (-1) 2 6 3 else 0) +
        (if (3 : ℤ) ≤ n then G n 100 (-1) 2 2 3 else 0) = N) → N < 10000 →
      Set.ncard {C : ℤ × ℂ |
        (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ n} = N := by
    intro n N flt hN hlt
    obtain ⟨R, hR⟩ := Descartes.run_exists n σ hσ
    obtain ⟨_, hk, _, hred⟩ := Descartes.ring_exists
    have len : ∀ (m : ℕ) (q : Fin 4 → ℤ × ℂ) (j : Fin 4),
        G n m (q 0).1 (q 1).1 (q 2).1 (q 3).1 < 10000 →
        (R q j).length = G n m (q 0).1 (q 1).1 (q 2).1 (q 3).1 := by
      intro m
      induction m with
      | zero =>
        intro q j h
        rw [G0] at h
        exact absurd h (lt_irrefl _)
      | succ m ih =>
        intro q j h
        have gs := GS n m (q 0).1 (q 1).1 (q 2).1 (q 3).1
        rw [gs] at h
        rw [gs]
        obtain ⟨h0, h1, h2, h3⟩ := sp _ _ _ _ h
        have i0 := ih (σ q 0) 0
        rw [e1 q 0, eo q 0 1 (by decide), eo q 0 2 (by decide), eo q 0 3 (by decide)] at i0
        have i1 := ih (σ q 1) 1
        rw [e1 q 1, eo q 1 0 (by decide), eo q 1 2 (by decide), eo q 1 3 (by decide)] at i1
        have i2 := ih (σ q 2) 2
        rw [e1 q 2, eo q 2 0 (by decide), eo q 2 1 (by decide), eo q 2 3 (by decide)] at i2
        have i3 := ih (σ q 3) 3
        rw [e1 q 3, eo q 3 0 (by decide), eo q 3 1 (by decide), eo q 3 2 (by decide)] at i3
        have a0 := ch ((q 0).1 < (σ q 0 0).1 ∧ (σ q 0 0).1 ≤ n) _ _ _
          (by rw [e1 q 0]) i0 h0
        have a1 := ch ((q 1).1 < (σ q 1 1).1 ∧ (σ q 1 1).1 ≤ n) _ _ _
          (by rw [e1 q 1]) i1 h1
        have a2 := ch ((q 2).1 < (σ q 2 2).1 ∧ (σ q 2 2).1 ≤ n) _ _ _
          (by rw [e1 q 2]) i2 h2
        have a3 := ch ((q 3).1 < (σ q 3 3).1 ∧ (σ q 3 3).1 ≤ n) _ _ _
          (by rw [e1 q 3]) i3 h3
        rw [hR q j, List.length_cons, fl]
        exact comb _ _ _ _ _ _ _ _ a0 a1 a2 a3
    obtain ⟨T, hT⟩ : ∃ T : List (ℤ × ℂ), T = ((List.finRange 4).filter fun j =>
        0 < (![-1, 2, 2, 3] : Fin 4 → ℤ) j ∧ (![-1, 2, 2, 3] : Fin 4 → ℤ) j ≤ n).map c ++
        (List.finRange 4).flatMap fun i => if (σ c i i).1 ≤ n then R (σ c i) i else [] :=
      ⟨_, rfl⟩
    obtain ⟨W1, W2⟩ := Descartes.walk (![-1, 2, 2, 3] : Fin 4 → ℤ) z c σ hk ht hred hc hσ
      n R T hR hT
    have hlen : T.length = N := by
      obtain ⟨h0, h1, h2, h3⟩ := sp2 _ _ _ _ _ hN hlt
      have i0 := len 100 (σ c 0) 0
      rw [s0, eo c 0 1 (by decide), eo c 0 2 (by decide), eo c 0 3 (by decide),
        d1, d2, d3] at i0
      have i1 := len 100 (σ c 1) 1
      rw [s1, eo c 1 0 (by decide), eo c 1 2 (by decide), eo c 1 3 (by decide),
        d0, d2, d3] at i1
      have i2 := len 100 (σ c 2) 2
      rw [s2, eo c 2 0 (by decide), eo c 2 1 (by decide), eo c 2 3 (by decide),
        d0, d1, d3] at i2
      have i3 := len 100 (σ c 3) 3
      rw [s3, eo c 3 0 (by decide), eo c 3 1 (by decide), eo c 3 2 (by decide),
        d0, d1, d2] at i3
      have a0 := ch ((σ c 0 0).1 ≤ n) _ _ _ (by rw [s0]) i0 h0
      have a1 := ch ((σ c 1 1).1 ≤ n) _ _ _ (by rw [s1]) i1 h1
      have a2 := ch ((σ c 2 2).1 ≤ n) _ _ _ (by rw [s2]) i2 h2
      have a3 := ch ((σ c 3 3).1 ≤ n) _ _ _ (by rw [s3]) i3 h3
      rw [hT, List.length_append, List.length_map, flt, fl]
      refine Eq.trans ?_ hN
      exact comb2 _ _ _ _ _ _ _ _ a0 a1 a2 a3
    classical
    have hset : {C : ℤ × ℂ |
        (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ n} =
        (↑(T.toFinset) : Set (ℤ × ℂ)) := by
      ext C
      rw [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
      exact (W2 C).symm
    rw [hset]
    have hcard : (T.toFinset).card = N := (List.toFinset_card_of_nodup W1).trans hlen
    rw [Set.ncard_coe_finset, hcard]
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact main 10 8 (by decide +kernel) C1 (by norm_num)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact main 100 168 (by decide +kernel) C2 (by norm_num)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact main 1000 3328 (by decide +kernel) C3 (by norm_num)
  simp at hp
