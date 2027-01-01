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
  sorry

/-- Descartes' rule. Four circles have the places `z`, which are their centres, and the bends `k`. A bend is
1 over the radius; a ring around the others has a negative one. No bend is 0, so there is no straight
line among them. Two circles touch when the distance of their places is `|1 / k i + 1 / k j|`: the sum of
the radii for two circles side by side, and the difference when one is a ring around the other. When each
of the four touches each other one, the square of the sum of the bends is twice the sum of their squares. -/
theorem Descartes.rule (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) :
    (∑ i, k i) ^ 2 = 2 * ∑ i, k i ^ 2 := by
  sorry

/-- The same rule for the places: it holds for each bend times its place, as complex numbers. -/
theorem Descartes.rule_places (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) :
    (∑ i, k i * z i) ^ 2 = 2 * ∑ i, (k i * z i) ^ 2 := by
  sorry

/-- `Descartes.rule` and `Descartes.rule_places` without `hk`: where Lean reads `1 / 0` as 0, two points
between two circles would count as circles. -/
theorem Descartes.rule_flat :
    (¬ ∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) →
      (∑ i, k i) ^ 2 = 2 * ∑ i, k i ^ 2) ∧
    ¬ ∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) →
      (∑ i, k i * z i) ^ 2 = 2 * ∑ i, (k i * z i) ^ 2 := by
  sorry

/-- The same two without `ht`: four circles of bend 1, all at the place 1. -/
theorem Descartes.rule_apart :
    (¬ ∀ (k : Fin 4 → ℝ) (_ : Fin 4 → ℂ), (∀ i, k i ≠ 0) → (∑ i, k i) ^ 2 = 2 * ∑ i, k i ^ 2) ∧
    ¬ ∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i, k i ≠ 0) →
      (∑ i, k i * z i) ^ 2 = 2 * ∑ i, (k i * z i) ^ 2 := by
  sorry

/-- The fourth bend is the sum of the three others, plus or minus twice a square root. -/
theorem Descartes.two_answers (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) :
    (k 3 - (k 0 + k 1 + k 2)) ^ 2 = 4 * (k 0 * k 1 + k 1 * k 2 + k 2 * k 0) := by
  sorry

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
  sorry

/-- `Descartes.other_circle` without `hk`: again two points would count as circles. -/
theorem Descartes.other_flat :
    ¬ ∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) →
      ∀ (i : Fin 4) (l : ℝ) (w : ℂ), (∀ j, j ≠ i → ‖w - z j‖ = |1 / l + 1 / k j|) ↔
        (l = k i ∧ w = z i) ∨
          (l = 2 * ∑ j, k j - 3 * k i ∧ l * w = 2 * ∑ j, k j * z j - 3 * (k i * z i)) := by
  sorry

/-- `Descartes.other_circle` without `ht`: four circles of bend 1 at one place. -/
theorem Descartes.other_apart :
    ¬ ∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i, k i ≠ 0) →
      ∀ (i : Fin 4) (l : ℝ) (w : ℂ), (∀ j, j ≠ i → ‖w - z j‖ = |1 / l + 1 / k j|) ↔
        (l = k i ∧ w = z i) ∨
          (l = 2 * ∑ j, k j - 3 * k i ∧ l * w = 2 * ∑ j, k j * z j - 3 * (k i * z i)) := by
  sorry

/-- Bends 1, 1, 4 and 12 touch each other, and the swap of the 12 gives bend 0: there is no other circle
then. -/
theorem Descartes.other_line :
    ∃ z : Fin 4 → ℂ,
      (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (![1, 1, 4, 12] : Fin 4 → ℝ) i + 1 / (![1, 1, 4, 12] : Fin 4 → ℝ) j|) ∧
      ∀ (l : ℝ) (w : ℂ), (∀ j, j ≠ 3 → ‖w - z j‖ = |1 / l + 1 / (![1, 1, 4, 12] : Fin 4 → ℝ) j|) →
        l = 12 ∧ w = z 3 := by
  sorry

/-- A first ring that is reduced, which means that no swap lowers its largest bend, has exactly one negative
bend. The programs ask for that, and it follows. -/
theorem Descartes.neg_one (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|)
    (hred : ∀ m, (∀ j, k j ≤ k m) → k m ≤ 2 * ∑ j, k j - 3 * k m) :
    ∃ m, k m < 0 ∧ ∀ j, j ≠ m → 0 < k j := by
  sorry

/-- The programs take four whole numbers and never see a place. Four whole numbers that pass their test,
Descartes' rule and exactly one negative bend, are always the bends of four circles that touch each
other. -/
theorem Descartes.every_ring (k : Fin 4 → ℤ)
    (hr : (∑ j, k j) ^ 2 = 2 * ∑ j, k j ^ 2) (hn : ∃ m, k m < 0 ∧ ∀ j, j ≠ m → 0 < k j) :
    ∃ z : Fin 4 → ℂ, ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)| := by
  sorry

/-- Swapping the same circle twice changes nothing. -/
theorem Descartes.back {V : Type*} [AddCommGroup V] (σ : (Fin 4 → V) → Fin 4 → Fin 4 → V)
    (hσ : ∀ (q : Fin 4 → V) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (q : Fin 4 → V) (i : Fin 4) : σ (σ q i) i = q := by
  sorry

/-- Take a row of swaps `i :: w` in which no swap is undone at once. Written in the first four, the circle
that comes in last has a negative number at `i`, where the row began, and none anywhere else. -/
theorem Descartes.first_step {V : Type*} [AddCommGroup V] (σ : (Fin 4 → V) → Fin 4 → Fin 4 → V)
    (hσ : ∀ (q : Fin 4 → V) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (q : Fin 4 → V) (i : Fin 4) (w : List (Fin 4)) (hw : List.IsChain (· ≠ ·) (i :: w)) :
    ∃ a : Fin 4 → ℤ, (i :: w).foldl σ q ((i :: w).getLast (by simp)) = ∑ l, a l • q l ∧
      a i < 0 ∧ ∀ l, l ≠ i → 0 ≤ a l := by
  sorry

/-- So two different rows of swaps never bring in the same circle, as long as no swap is undone at once and
the first four are independent: only zeros add up to nothing. -/
theorem Descartes.two_paths {V : Type*} [AddCommGroup V] (σ : (Fin 4 → V) → Fin 4 → Fin 4 → V)
    (hσ : ∀ (q : Fin 4 → V) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (q : Fin 4 → V) (hq : ∀ a : Fin 4 → ℤ, ∑ l, a l • q l = 0 → a = 0)
    (i i' : Fin 4) (w w' : List (Fin 4)) (hw : List.IsChain (· ≠ ·) (i :: w)) (hw' : List.IsChain (· ≠ ·) (i' :: w'))
    (h : (i :: w).foldl σ q ((i :: w).getLast (by simp)) = (i' :: w').foldl σ q ((i' :: w').getLast (by simp))) :
    i :: w = i' :: w' := by
  sorry

/-- Four circles that touch each other are independent, once each also carries the bend of the circle turned
over in the unit circle. -/
theorem Descartes.independent (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|)
    (a : Fin 4 → ℝ) (h1 : ∑ j, a j * k j = 0) (h2 : ∑ j, (a j : ℂ) * (k j * z j) = 0)
    (h3 : ∑ j, a j * (k j * ‖z j‖ ^ 2 - 1 / k j) = 0) : a = 0 := by
  sorry

/-- Whatever swaps are made, each circle at hand is one of the first four, or the one that came in last by a
row of swaps in which no swap is undone at once. -/
theorem Descartes.words {V : Type*} [AddCommGroup V] (σ : (Fin 4 → V) → Fin 4 → Fin 4 → V)
    (hσ : ∀ (q : Fin 4 → V) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (q : Fin 4 → V) (w : List (Fin 4)) (l : Fin 4) :
    (∃ j, w.foldl σ q l = q j) ∨ ∃ (i : Fin 4) (v : List (Fin 4)), List.IsChain (· ≠ ·) (i :: v) ∧
      w.foldl σ q l = (i :: v).foldl σ q ((i :: v).getLast (by simp)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- The walk exists, for every limit. -/
theorem Descartes.run_exists (n : ℤ) (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) :
    ∃ R : (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ),
      ∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
        if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then R (σ q i) i else [] := by
  sorry

/-- A real ring: bends -1, 2, 2 and 3, with the ring of radius 1 around the middle. It meets every condition
of `Descartes.walk`, so that theorem and `Descartes.counts` are about something. -/
theorem Descartes.ring_exists :
    ∃ z : Fin 4 → ℂ,
      (∀ i, (![-1, 2, 2, 3] : Fin 4 → ℤ) i ≠ 0) ∧
      (∀ i j, i ≠ j →
        ‖z i - z j‖ = |1 / ((![-1, 2, 2, 3] i : ℤ) : ℝ) + 1 / ((![-1, 2, 2, 3] j : ℤ) : ℝ)|) ∧
      ∀ m, (∀ j, (![-1, 2, 2, 3] : Fin 4 → ℤ) j ≤ ![-1, 2, 2, 3] m) →
        (![-1, 2, 2, 3] : Fin 4 → ℤ) m ≤ 2 * ∑ j, (![-1, 2, 2, 3] : Fin 4 → ℤ) j - 3 * ![-1, 2, 2, 3] m := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry
