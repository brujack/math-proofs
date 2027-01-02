import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.List.FinRange
import Mathlib.Data.Set.Card

/-- Descartes' rule. Four circles have the places `z`, which are their centres, and the bends `k`. A bend is
1 over the radius; a ring around the others has a negative one. No bend is 0, so there is no straight
line among them. Two circles touch when the distance of their places is `|1 / k i + 1 / k j|`: the sum of
the radii for two circles side by side, and the difference when one is a ring around the other. When each
of the four touches each other one, the square of the sum of the bends is twice the sum of their squares. -/
theorem Descartes.rule (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) :
    (∑ i, k i) ^ 2 = 2 * ∑ i, k i ^ 2 :=
  sorry

/-- The same rule for the places: it holds for each bend times its place, as complex numbers. -/
theorem Descartes.rule_places (k : Fin 4 → ℝ) (z : Fin 4 → ℂ) (hk : ∀ i, k i ≠ 0)
    (ht : ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) :
    (∑ i, k i * z i) ^ 2 = 2 * ∑ i, (k i * z i) ^ 2 :=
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
        (l = 2 * ∑ j, k j - 3 * k i ∧ l * w = 2 * ∑ j, k j * z j - 3 * (k i * z i)) :=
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
      ∀ C, C ∈ T ↔ (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ n :=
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
      ∀ i j, i ≠ j → ‖z' i - z' j‖ = |1 / ((w.foldl σ c i).1 : ℝ) + 1 / ((w.foldl σ c j).1 : ℝ)| :=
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
        (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ p.1} = p.2 :=
  sorry
