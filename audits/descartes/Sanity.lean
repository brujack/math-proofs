import DescartesChallenge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Sanity theorems for the audit of `descartes`. Each `_unfold` theorem is a hand restatement of a
-- challenge statement, so a change in the audited text cannot pass silently. Each `_applied` theorem
-- takes a challenge statement as its hypothesis and puts numbers in: it would have no proof if the
-- statement were empty. The others check what touching means and that the conditions can hold together.
-- None of them cites the sorry-bodied challenge theorems as proofs.

-- Two circles side by side, with the radii r and s: their bends are 1/r and 1/s, and the statements'
-- distance is the sum of the radii.
theorem side_by_side (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    |1 / (1 / r) + 1 / (1 / s)| = r + s := by
  rw [one_div_one_div, one_div_one_div, abs_of_pos (add_pos hr hs)]

-- A ring of radius r around a circle of radius s: the bend of the ring is -1/r, and the statements'
-- distance is the difference of the radii.
theorem one_inside (r s : ℝ) (h : s ≤ r) : |1 / (-1 / r) + 1 / (1 / s)| = r - s := by
  have e : 1 / (-1 / r) + 1 / (1 / s) = -(r - s) := by
    rw [one_div_one_div, one_div_div]
    ring
  rw [e, abs_neg, abs_of_nonneg (sub_nonneg.2 h)]

-- A complex number has the length r when the squares of its two parts add up to r squared.
theorem length_is (w : ℂ) (r : ℝ) (h : w.re * w.re + w.im * w.im = r * r) : ‖w‖ = |r| := by
  rw [← Real.sqrt_sq_eq_abs, sq, ← h, ← Complex.normSq_apply, Complex.norm_def]

-- Four real circles: a ring of radius 1 around 0, two circles of radius 1/2 at 1/2 and -1/2, and one of
-- radius 1/3 at 2/3 i. Each touches each other one.
theorem ring_touches (i j : Fin 4) (h : i ≠ j) :
    ‖(![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] : Fin 4 → ℂ) i -
        (![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] : Fin 4 → ℂ) j‖ =
      |1 / ((![-1, 2, 2, 3] i : ℤ) : ℝ) + 1 / ((![-1, 2, 2, 3] j : ℤ) : ℝ)| := by
  apply length_is
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (norm_num)

-- No swap makes the largest bend of this ring smaller, so it is a ring that `Descartes.walk` is about.
theorem ring_reduced (m : Fin 4)
    (_ : ∀ j, (![-1, 2, 2, 3] : Fin 4 → ℤ) j ≤ (![-1, 2, 2, 3] : Fin 4 → ℤ) m) :
    (![-1, 2, 2, 3] : Fin 4 → ℤ) m ≤
      2 * ∑ j, (![-1, 2, 2, 3] : Fin 4 → ℤ) j - 3 * (![-1, 2, 2, 3] : Fin 4 → ℤ) m := by
  revert m
  decide

-- Descartes' rule for this ring, in numbers: 6 squared is 36, twice 1 + 4 + 4 + 9. For the bends 1, 1, 1
-- and 1 the two sides are 16 and 8, so the rule is not true of any four numbers.
theorem rule_numbers :
    ((-1 : ℤ) + 2 + 2 + 3) ^ 2 = 2 * ((-1) ^ 2 + 2 ^ 2 + 2 ^ 2 + 3 ^ 2) ∧
      ((1 : ℤ) + 1 + 1 + 1) ^ 2 ≠ 2 * (1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2) := by
  decide

-- The circle of bend 15 at 4/15 i touches the circles of bend 2, 2 and 3 of the ring: it is the other one.
theorem other_numbers (j : Fin 4) (h : j ≠ 0) :
    ‖4 / 15 * Complex.I - (![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] : Fin 4 → ℂ) j‖ =
      |1 / (15 : ℝ) + 1 / ((![-1, 2, 2, 3] j : ℤ) : ℝ)| := by
  apply length_is
  fin_cases j <;> first | exact absurd rfl h | (norm_num)

-- Descartes' rule has the hand-written type.
theorem rule_unfold :
    (type_of% @Descartes.rule) =
      (∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i, k i ≠ 0) →
        (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) →
        (∑ i, k i) ^ 2 = 2 * ∑ i, k i ^ 2) :=
  rfl

-- The rule for the places has the hand-written type.
theorem rule_places_unfold :
    (type_of% @Descartes.rule_places) =
      (∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i, k i ≠ 0) →
        (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) →
        (∑ i, (k i : ℂ) * z i) ^ 2 = 2 * ∑ i, ((k i : ℂ) * z i) ^ 2) :=
  rfl

-- The statement about the other circle has the hand-written type.
theorem other_circle_unfold :
    (type_of% @Descartes.other_circle) =
      (∀ (k : Fin 4 → ℝ) (z : Fin 4 → ℂ), (∀ i, k i ≠ 0) →
        (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / k i + 1 / k j|) →
        ∀ (i : Fin 4) (l : ℝ) (w : ℂ),
          (∀ j, j ≠ i → ‖w - z j‖ = |1 / l + 1 / k j|) ↔
            (l = k i ∧ w = z i) ∨
              (l = 2 * ∑ j, k j - 3 * k i ∧
                (l : ℂ) * w = 2 * ∑ j, (k j : ℂ) * z j - 3 * ((k i : ℂ) * z i))) :=
  rfl

-- The statement about the walk has the hand-written type.
theorem walk_unfold :
    (type_of% @Descartes.walk) =
      (∀ (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
        (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ),
        (∀ i, k i ≠ 0) →
        (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|) →
        (∀ m, (∀ j, k j ≤ k m) → k m ≤ 2 * ∑ j, k j - 3 * k m) →
        (∀ j, c j = (k j, (k j : ℂ) * z j)) →
        (∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
          if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
        ∀ (n : ℤ) (R : (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ)) (T : List (ℤ × ℂ)),
          (∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
            if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then R (σ q i) i else []) →
          (T = ((List.finRange 4).filter fun j => 0 < k j ∧ k j ≤ n).map c ++
            (List.finRange 4).flatMap fun i => if (σ c i i).1 ≤ n then R (σ c i) i else []) →
          T.Nodup ∧
            ∀ C, C ∈ T ↔
              (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ n) :=
  rfl

-- The statement about whole numbers has the hand-written type.
theorem whole_unfold :
    (type_of% @Descartes.whole) =
      (∀ (k : Fin 4 → ℤ) (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
        (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ),
        (∃ m, k m < 0 ∧ ∀ j, j ≠ m → 0 < k j) →
        (∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (k i : ℝ) + 1 / (k j : ℝ)|) →
        (∀ j, c j = (k j, (k j : ℂ) * z j)) →
        (∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
          if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
        ∀ w : List (Fin 4),
          ∃ z' : Fin 4 → ℂ, (∀ i, (w.foldl σ c i).1 ≠ 0) ∧
            (∀ i, (w.foldl σ c i).2 = ((w.foldl σ c i).1 : ℂ) * z' i) ∧
            ∀ i j, i ≠ j →
              ‖z' i - z' j‖ = |1 / ((w.foldl σ c i).1 : ℝ) + 1 / ((w.foldl σ c j).1 : ℝ)|) :=
  rfl

-- The statement about the three counts has the hand-written type.
theorem counts_unfold :
    (type_of% @Descartes.counts) =
      (∀ (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ) (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ),
        (∀ i j, i ≠ j →
          ‖z i - z j‖ = |1 / ((![-1, 2, 2, 3] i : ℤ) : ℝ) + 1 / ((![-1, 2, 2, 3] j : ℤ) : ℝ)|) →
        (∀ j, c j = (![-1, 2, 2, 3] j, ((![-1, 2, 2, 3] j : ℤ) : ℂ) * z j)) →
        (∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
          if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) →
        ∀ p ∈ ([(10, 8), (100, 168), (1000, 3328)] : List (ℤ × ℕ)),
          Set.ncard {C : ℤ × ℂ |
            (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ p.1} = p.2) :=
  rfl

-- With Descartes' rule: four circles of radius 1 in the plane cannot all touch each other.
theorem rule_applied (h : type_of% @Descartes.rule) :
    ¬ ∃ z : Fin 4 → ℂ, ∀ i j, i ≠ j → ‖z i - z j‖ = |1 / (1 : ℝ) + 1 / 1| := by
  rintro ⟨z, hz⟩
  have := h (fun _ => 1) z (fun _ => one_ne_zero) hz
  norm_num at this

-- With the rule for the places: a circle of bend 3 that touches the ring of radius 1 around 0 and the two
-- circles of bend 2 in it has its centre at 2/3 i or at -2/3 i.
theorem rule_places_applied (h : type_of% @Descartes.rule_places) (w : ℂ)
    (hw : ∀ i j, i ≠ j →
      ‖(![0, 1 / 2, -(1 / 2), w] : Fin 4 → ℂ) i - (![0, 1 / 2, -(1 / 2), w] : Fin 4 → ℂ) j‖ =
        |1 / (![-1, 2, 2, 3] : Fin 4 → ℝ) i + 1 / (![-1, 2, 2, 3] : Fin 4 → ℝ) j|) :
    w = 2 / 3 * Complex.I ∨ w = -(2 / 3 * Complex.I) := by
  have e := h ![-1, 2, 2, 3] ![0, 1 / 2, -(1 / 2), w]
    (by intro i; fin_cases i <;> norm_num) hw
  simp [Fin.sum_univ_four] at e
  have f : (w - 2 / 3 * Complex.I) * (w + 2 / 3 * Complex.I) = 0 := by
    linear_combination (-1 / 9 : ℂ) * e - 4 / 9 * Complex.I_sq
  rcases mul_eq_zero.1 f with f | f
  · exact Or.inl (sub_eq_zero.1 f)
  · exact Or.inr (eq_neg_of_add_eq_zero_left f)

-- With the statement about the other circle: exactly two circles touch the three circles of bend 2, 2 and 3,
-- the ring of radius 1 around 0, and the circle of bend 15 at 4/15 i.
theorem other_circle_applied (h : type_of% @Descartes.other_circle) (l : ℝ) (w : ℂ) :
    (∀ j : Fin 4, j ≠ 0 → ‖w - (![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] : Fin 4 → ℂ) j‖ =
        |1 / l + 1 / ((![-1, 2, 2, 3] j : ℤ) : ℝ)|) ↔
      (l = -1 ∧ w = 0) ∨ (l = 15 ∧ w = 4 / 15 * Complex.I) := by
  rw [h (fun j => ((![-1, 2, 2, 3] j : ℤ) : ℝ)) ![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I]
    (by intro i; fin_cases i <;> norm_num) ring_touches 0 l w]
  have e₁ : 2 * ∑ j : Fin 4, ((![-1, 2, 2, 3] j : ℤ) : ℝ) - 3 * ((![-1, 2, 2, 3] 0 : ℤ) : ℝ) = 15 := by
    simp [Fin.sum_univ_four]
    norm_num
  have e₂ : 2 * ∑ j : Fin 4, (((![-1, 2, 2, 3] j : ℤ) : ℝ) : ℂ) *
        (![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] : Fin 4 → ℂ) j -
      3 * ((((![-1, 2, 2, 3] 0 : ℤ) : ℝ) : ℂ) *
        (![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] : Fin 4 → ℂ) 0) = 4 * Complex.I := by
    simp [Fin.sum_univ_four]
    ring
  rw [e₁, e₂]
  refine or_congr (by simp) (and_congr_right fun hl => ?_)
  rw [hl]
  constructor
  · intro g
    push_cast at g
    linear_combination (1 / 15 : ℂ) * g
  · rintro rfl
    push_cast
    ring

-- With the statement about whole numbers: after the swap of the ring of radius 1, the circle at hand in its
-- stead is the one of bend 15 at 4/15 i, and the four circles at hand touch each other.
theorem whole_applied (h : type_of% @Descartes.whole) :
    ∃ z' : Fin 4 → ℂ, z' 0 = 4 / 15 * Complex.I ∧ ∀ i j, i ≠ j →
      ‖z' i - z' j‖ = |1 / ((![15, 2, 2, 3] i : ℤ) : ℝ) + 1 / ((![15, 2, 2, 3] j : ℤ) : ℝ)| := by
  obtain ⟨z', -, h₂, h₃⟩ := h ![-1, 2, 2, 3] ![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I]
    (fun j => (![-1, 2, 2, 3] j, ((![-1, 2, 2, 3] j : ℤ) : ℂ) *
      (![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] : Fin 4 → ℂ) j))
    (fun q i j => if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    ⟨0, by decide, by decide⟩ ring_touches (fun _ => rfl) (fun _ _ _ => rfl) [0]
  have b : ∀ i : Fin 4, (([0] : List (Fin 4)).foldl
      (fun (q : Fin 4 → ℤ × ℂ) i j => if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
      (fun j => (![-1, 2, 2, 3] j, ((![-1, 2, 2, 3] j : ℤ) : ℂ) *
        (![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] : Fin 4 → ℂ) j)) i).1 =
        (![15, 2, 2, 3] : Fin 4 → ℤ) i := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four]
  refine ⟨z', ?_, fun i j hij => ?_⟩
  · have g := h₂ 0
    rw [b 0] at g
    simp [Fin.sum_univ_four] at g
    linear_combination (-1 / 15 : ℂ) * g
  · rw [h₃ i j hij, b i, b j]

-- The walk exists for every limit: some `R` keeps the equation in `Descartes.walk`.
theorem walk_can_run (n : ℤ) (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) :
    ∃ R : (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ),
      ∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
        if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then R (σ q i) i else [] := by
  have hM : ∀ (q : Fin 4 → ℤ × ℂ) (i : Fin 4), (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n →
      ∑ l, (n - (σ q i l).1).toNat < ∑ l, (n - (q l).1).toNat := by
    intro q i h
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ i, by omega⟩
    by_cases hl : l = i
    · rw [hl]
      omega
    · rw [hσ q i l, ite_eq_right hl]
  let w := (measure fun q : Fin 4 → ℤ × ℂ => ∑ l, (n - (q l).1).toNat).wf
  let F : (q : Fin 4 → ℤ × ℂ) → ((p : Fin 4 → ℤ × ℂ) →
      ∑ l, (n - (p l).1).toNat < ∑ l, (n - (q l).1).toNat → Fin 4 → List (ℤ × ℂ)) →
      Fin 4 → List (ℤ × ℂ) :=
    fun q f j => q j :: (List.finRange 4).flatMap fun i =>
      if h : (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then f (σ q i) (hM q i h) i else []
  refine ⟨w.fix F, fun q j => ?_⟩
  have e : w.fix F q j = F q (fun p _ => w.fix F p) j := congrFun (w.fix_eq F q) j
  rw [e]
  simp only [F, dite_eq_ite]

-- How many circles the walk takes after the one that came in last, from the four bends alone.
-- `m` bounds the number of steps.
def more (n : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → ℕ
  | 0, _, _, _, _ => 0
  | m + 1, a, b, c, d =>
    (if a < 2 * (b + c + d) - a ∧ 2 * (b + c + d) - a ≤ n then
      1 + more n m (2 * (b + c + d) - a) b c d else 0) +
    (if b < 2 * (a + c + d) - b ∧ 2 * (a + c + d) - b ≤ n then
      1 + more n m a (2 * (a + c + d) - b) c d else 0) +
    (if c < 2 * (a + b + d) - c ∧ 2 * (a + b + d) - c ≤ n then
      1 + more n m a b (2 * (a + b + d) - c) d else 0) +
    (if d < 2 * (a + b + c) - d ∧ 2 * (a + b + c) - d ≤ n then
      1 + more n m a b c (2 * (a + b + c) - d) else 0)

-- `more` counts what the walk of the statement takes.
theorem walk_length (n : ℤ) (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (R : (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ))
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (hR : ∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
      if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then R (σ q i) i else []) :
    ∀ (m : ℕ) (q : Fin 4 → ℤ × ℂ) (j : Fin 4),
      (n - (q 0).1).toNat + (n - (q 1).1).toNat + (n - (q 2).1).toNat + (n - (q 3).1).toNat < m →
      (R q j).length = 1 + more n m (q 0).1 (q 1).1 (q 2).1 (q 3).1 := by
  intro m
  induction m with
  | zero => intro q j h; omega
  | succ m ih =>
    intro q j h
    have s₀ : (σ q 0 0).1 = 2 * ((q 1).1 + (q 2).1 + (q 3).1) - (q 0).1 := by
      rw [hσ]; simp [Fin.sum_univ_four]; ring
    have s₁ : (σ q 1 1).1 = 2 * ((q 0).1 + (q 2).1 + (q 3).1) - (q 1).1 := by
      rw [hσ]; simp [Fin.sum_univ_four]; ring
    have s₂ : (σ q 2 2).1 = 2 * ((q 0).1 + (q 1).1 + (q 3).1) - (q 2).1 := by
      rw [hσ]; simp [Fin.sum_univ_four]; ring
    have s₃ : (σ q 3 3).1 = 2 * ((q 0).1 + (q 1).1 + (q 2).1) - (q 3).1 := by
      rw [hσ]; simp [Fin.sum_univ_four]; ring
    have o : ∀ i l : Fin 4, l ≠ i → σ q i l = q l := fun i l hl => by rw [hσ, ite_eq_right hl]
    have t : (List.finRange 4) = [0, 1, 2, 3] := by decide
    rw [hR, t]
    simp only [List.length_cons, List.flatMap_cons, List.flatMap_nil, List.length_append,
      List.append_nil, more, apply_ite List.length, List.length_nil]
    have r₀ : (q 0).1 < (σ q 0 0).1 ∧ (σ q 0 0).1 ≤ n → (R (σ q 0) 0).length =
        1 + more n m (σ q 0 0).1 (q 1).1 (q 2).1 (q 3).1 := fun g => by
      rw [ih (σ q 0) 0 (by rw [o 0 1 (by decide), o 0 2 (by decide), o 0 3 (by decide)]; omega),
        o 0 1 (by decide), o 0 2 (by decide), o 0 3 (by decide)]
    have r₁ : (q 1).1 < (σ q 1 1).1 ∧ (σ q 1 1).1 ≤ n → (R (σ q 1) 1).length =
        1 + more n m (q 0).1 (σ q 1 1).1 (q 2).1 (q 3).1 := fun g => by
      rw [ih (σ q 1) 1 (by rw [o 1 0 (by decide), o 1 2 (by decide), o 1 3 (by decide)]; omega),
        o 1 0 (by decide), o 1 2 (by decide), o 1 3 (by decide)]
    have r₂ : (q 2).1 < (σ q 2 2).1 ∧ (σ q 2 2).1 ≤ n → (R (σ q 2) 2).length =
        1 + more n m (q 0).1 (q 1).1 (σ q 2 2).1 (q 3).1 := fun g => by
      rw [ih (σ q 2) 2 (by rw [o 2 0 (by decide), o 2 1 (by decide), o 2 3 (by decide)]; omega),
        o 2 0 (by decide), o 2 1 (by decide), o 2 3 (by decide)]
    have r₃ : (q 3).1 < (σ q 3 3).1 ∧ (σ q 3 3).1 ≤ n → (R (σ q 3) 3).length =
        1 + more n m (q 0).1 (q 1).1 (q 2).1 (σ q 3 3).1 := fun g => by
      rw [ih (σ q 3) 3 (by rw [o 3 0 (by decide), o 3 1 (by decide), o 3 2 (by decide)]; omega),
        o 3 0 (by decide), o 3 1 (by decide), o 3 2 (by decide)]
    rw [ite_congr rfl r₀ fun _ => (rfl : 0 = 0), ite_congr rfl r₁ fun _ => (rfl : 0 = 0),
      ite_congr rfl r₂ fun _ => (rfl : 0 = 0), ite_congr rfl r₃ fun _ => (rfl : 0 = 0), s₀, s₁, s₂, s₃]
    omega

-- The whole list `T` of `Descartes.walk`, run from the bends -1, 2, 2 and 3, holds 8 circles for the limit
-- 10 and 168 for the limit 100. This is a calculation, and uses none of the headline statements.
theorem walk_numbers (z : Fin 4 → ℂ) (c : Fin 4 → ℤ × ℂ)
    (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (hc : ∀ j, c j = (![-1, 2, 2, 3] j, ((![-1, 2, 2, 3] j : ℤ) : ℂ) * z j))
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (n : ℤ) (hn : n = 10 ∨ n = 100) (R : (Fin 4 → ℤ × ℂ) → Fin 4 → List (ℤ × ℂ))
    (hR : ∀ q j, R q j = q j :: (List.finRange 4).flatMap fun i =>
      if (q i).1 < (σ q i i).1 ∧ (σ q i i).1 ≤ n then R (σ q i) i else []) :
    (((List.finRange 4).filter fun j =>
        0 < (![-1, 2, 2, 3] : Fin 4 → ℤ) j ∧ (![-1, 2, 2, 3] : Fin 4 → ℤ) j ≤ n).map c ++
      (List.finRange 4).flatMap fun i =>
        if (σ c i i).1 ≤ n then R (σ c i) i else []).length = if n = 10 then 8 else 168 := by
  have b : ∀ i j, (σ c i j).1 =
      if j = i then 2 * ∑ l, (![-1, 2, 2, 3] : Fin 4 → ℤ) l - 3 * (![-1, 2, 2, 3] : Fin 4 → ℤ) i
      else (![-1, 2, 2, 3] : Fin 4 → ℤ) j := by
    intro i j
    rw [hσ]
    split_ifs <;> simp [Fin.sum_univ_four, hc]
  have L : ∀ i, (R (σ c i) i).length =
      1 + more n 500 (σ c i 0).1 (σ c i 1).1 (σ c i 2).1 (σ c i 3).1 := by
    intro i
    refine walk_length n σ R hσ hR 500 (σ c i) i ?_
    simp only [b]
    rcases hn with rfl | rfl <;> revert i <;> decide
  have t : (List.finRange 4) = [0, 1, 2, 3] := by decide
  rw [List.length_append, List.length_map, t]
  simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.append_nil,
    apply_ite List.length, List.length_nil, L, b]
  rcases hn with rfl | rfl <;> decide +kernel

-- With the statement about the walk: swaps reach exactly 8 circles with a positive bend up to 10 from the
-- four real circles above, and exactly 168 up to 100. These are the numbers of `Descartes.counts`, got
-- here without it.
theorem walk_applied (h : type_of% @Descartes.walk) (c : Fin 4 → ℤ × ℂ)
    (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (hc : ∀ j, c j = (![-1, 2, 2, 3] j, ((![-1, 2, 2, 3] j : ℤ) : ℂ) *
      (![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] : Fin 4 → ℂ) j))
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j)
    (n : ℤ) (hn : n = 10 ∨ n = 100) :
    Set.ncard {C : ℤ × ℂ |
      (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ n} =
        if n = 10 then 8 else 168 := by
  classical
  obtain ⟨R, hR⟩ := walk_can_run n σ hσ
  obtain ⟨d, m⟩ := h ![-1, 2, 2, 3] ![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] c σ (by decide)
    ring_touches ring_reduced hc hσ n R _ hR rfl
  rw [← walk_numbers _ c σ hc hσ n hn R hR, ← List.toFinset_card_of_nodup d, ← Set.ncard_coe_finset]
  congr 1
  ext C
  rw [Set.mem_ofPred_eq, ← m C, Finset.mem_coe, List.mem_toFinset]

-- With the statement about the three counts, for the four real circles above: 3,328 circles have a positive
-- bend up to 1,000, and 3,160 of them have a bend above 100.
theorem counts_applied (h : type_of% @Descartes.counts) (c : Fin 4 → ℤ × ℂ)
    (σ : (Fin 4 → ℤ × ℂ) → Fin 4 → Fin 4 → ℤ × ℂ)
    (hc : ∀ j, c j = (![-1, 2, 2, 3] j, ((![-1, 2, 2, 3] j : ℤ) : ℂ) *
      (![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] : Fin 4 → ℂ) j))
    (hσ : ∀ (q : Fin 4 → ℤ × ℂ) (i j : Fin 4), σ q i j =
      if j = i then (2 : ℤ) • ∑ l, q l - (3 : ℤ) • q i else q j) :
    Set.ncard {C : ℤ × ℂ |
        (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ 1000} = 3328 ∧
      Set.ncard {C : ℤ × ℂ |
        (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 100 < C.1 ∧ C.1 ≤ 1000} = 3160 := by
  have g := h ![0, 1 / 2, -(1 / 2), 2 / 3 * Complex.I] c σ ring_touches hc hσ
  have a := g (100, 168) (by decide)
  have b := g (1000, 3328) (by decide)
  refine ⟨b, ?_⟩
  have e : {C : ℤ × ℂ |
        (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 100 < C.1 ∧ C.1 ≤ 1000} =
      {C : ℤ × ℂ | (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ 1000} \
      {C : ℤ × ℂ | (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ 100} := by
    ext C
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, h₁, h₂⟩
      exact ⟨⟨r, by omega, h₂⟩, fun k => by omega⟩
    · rintro ⟨⟨r, h₁, h₂⟩, k⟩
      exact ⟨r, not_le.1 fun q => k ⟨r, h₁, q⟩, h₂⟩
  have i : {C : ℤ × ℂ |
        (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ 100} ⊆
      {C : ℤ × ℂ | (∃ (w : List (Fin 4)) (i : Fin 4), C = w.foldl σ c i) ∧ 0 < C.1 ∧ C.1 ≤ 1000} := by
    rintro C ⟨r, h₁, h₂⟩
    exact ⟨r, h₁, h₂.trans (by decide)⟩
  rw [e, Set.ncard_sdiff i (Set.finite_of_ncard_ne_zero (by rw [a]; decide)), a, b]
  rfl

#print axioms side_by_side
#print axioms one_inside
#print axioms length_is
#print axioms ring_touches
#print axioms ring_reduced
#print axioms rule_numbers
#print axioms other_numbers
#print axioms rule_unfold
#print axioms rule_places_unfold
#print axioms other_circle_unfold
#print axioms walk_unfold
#print axioms whole_unfold
#print axioms counts_unfold
#print axioms rule_applied
#print axioms rule_places_applied
#print axioms other_circle_applied
#print axioms whole_applied
#print axioms walk_can_run
#print axioms walk_length
#print axioms walk_numbers
#print axioms walk_applied
#print axioms counts_applied
