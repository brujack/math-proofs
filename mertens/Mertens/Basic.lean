module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The Mertens function

The walk of the Möbius scores: the line for `y`, the fast way to M(x), the two sieves, the search for the
places nearest to the fences, and the fast way in pieces. Small checks show that the statements mean what
they claim and that their conditions are needed.
-/

public section

/-- The scores of the divisors of `n` add up to 1 for `n = 1` and to 0 for every larger `n`. -/
theorem Mertens.divisor_sum (n : ℕ) :
    ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

/-- Numbers that have the divisor sums 1, 0, 0, ... up to `N` are the scores up to `N`. So a written table
of scores can be checked by adding alone. -/
theorem Mertens.unique (N : ℕ) (f : ℕ → ℤ)
    (h : ∀ n, 1 ≤ n → n ≤ N → ∑ d ∈ n.divisors, f d = if n = 1 then 1 else 0) (n : ℕ)
    (h1 : 1 ≤ n) (hn : n ≤ N) : f n = ArithmeticFunction.moebius n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp h1
    have hnot : n ∉ n.properDivisors := by
      intro hmem
      exact lt_irrefl n (Nat.mem_properDivisors.mp hmem).2
    have e1 := h n h1 hn
    have e2 := Mertens.divisor_sum n
    rw [← Nat.insert_self_properDivisors hn0, Finset.sum_insert hnot] at e1 e2
    have e3 : ∑ d ∈ n.properDivisors, f d =
        ∑ d ∈ n.properDivisors, ArithmeticFunction.moebius d := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Nat.mem_properDivisors.mp hd
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 h1
      exact ih d hd'.2 hpos (le_trans hd'.2.le hn)
    rw [e3] at e1
    exact add_right_cancel (e1.trans e2.symm)

/-- The pairs `(i, k)` with `i * k` up to `N` are the pairs of a number `m` up to `N` and a divisor `i` of
it. -/
theorem Mertens.swap (N : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / i), f i (i * k) =
      ∑ m ∈ Finset.Icc 1 N, ∑ i ∈ m.divisors, f i m := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Sigma (fun _ : ℕ => ℕ) => (⟨p.1 * p.2, p.1⟩ : Sigma (fun _ : ℕ => ℕ)))
    (fun p : Sigma (fun _ : ℕ => ℕ) => (⟨p.2, p.1 / p.2⟩ : Sigma (fun _ : ℕ => ℕ)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hi, hiN⟩, hk, hkN⟩ := h
    have h1 : i * k ≤ N :=
      le_trans (Nat.mul_le_mul_left i hkN) (Nat.mul_div_le N i)
    have h2 : 0 < i * k := Nat.mul_pos hi hk
    exact ⟨⟨h2, h1⟩, Dvd.intro k rfl, h2.ne'⟩
  · rintro ⟨m, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hm, hmN⟩, hd, h0⟩ := h
    have hi : 0 < i := Nat.pos_of_dvd_of_pos hd hm
    have hle : i ≤ m := Nat.le_of_dvd hm hd
    exact ⟨⟨hi, hle.trans hmN⟩, Nat.div_pos hle hi, Nat.div_le_div_right hmN⟩
  · rintro ⟨i, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    obtain ⟨⟨hi, hiN⟩, hk, hkN⟩ := h
    have e : i * k / i = k := Nat.mul_div_cancel_left k hi
    show (⟨i, i * k / i⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨i, k⟩
    rw [e]
  · rintro ⟨m, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
    obtain ⟨⟨hm, hmN⟩, hd, h0⟩ := h
    have e : i * (m / i) = m := Nat.mul_div_cancel' hd
    show (⟨i * (m / i), i⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨m, i⟩
    rw [e]
  · rintro ⟨i, k⟩ _
    rfl

/-- The line for `y`: the places of the walker after `y / 1`, `y / 2`, ..., `y / y` steps, each rounded
down, add up to 1. -/
theorem Mertens.line (y : ℕ) (hy : 1 ≤ y) :
    ∑ k ∈ Finset.Icc 1 y, ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n = 1 := by
  have h := Mertens.swap y (fun i m => ArithmeticFunction.moebius (m / i))
  have e1 : ∑ k ∈ Finset.Icc 1 y, ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n =
      ∑ i ∈ Finset.Icc 1 y, ∑ k ∈ Finset.Icc 1 (y / i),
        ArithmeticFunction.moebius (i * k / i) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro k _
    have hi' : 0 < i := (Finset.mem_Icc.mp hi).1
    rw [Nat.mul_div_cancel_left k hi']
  have e2 : ∑ m ∈ Finset.Icc 1 y, ∑ i ∈ m.divisors, ArithmeticFunction.moebius (m / i) =
      ∑ m ∈ Finset.Icc 1 y, (if m = 1 then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro m _
    exact (Nat.sum_div_divisors m (fun d => ArithmeticFunction.moebius d)).trans
      (Mertens.divisor_sum m)
  have e3 : ∑ m ∈ Finset.Icc 1 y, (if m = 1 then (1 : ℤ) else 0) =
      (if (1 : ℕ) = 1 then (1 : ℤ) else 0) := by
    apply Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hy⟩)
    intro m _ hm
    simp [hm]
  have e4 : (if (1 : ℕ) = 1 then (1 : ℤ) else 0) = 1 := by simp
  exact e1.trans (h.trans (e2.trans (e3.trans e4)))

/-- The line needs `1 ≤ y`: for 0 there is nothing to add. -/
theorem Mertens.line_zero :
    ∑ k ∈ Finset.Icc 1 0, ∑ n ∈ Finset.Icc 1 (0 / k), ArithmeticFunction.moebius n ≠ 1 := by
  rw [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
  exact zero_ne_one

/-- Turning the lines around: for `u` below `x`, take the terms `F (x / i / k)` with `x / i / k` above `u`,
for each `i` as often as its score says. Only `F x` is left. -/
theorem Mertens.cancel (x u : ℕ) (hux : u < x) (F : ℕ → ℤ) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), ArithmeticFunction.moebius i *
      ∑ k ∈ Finset.Icc 1 (x / i / (u + 1)), F (x / i / k) = F x := by
  have hN : 1 ≤ x / (u + 1) := Nat.div_pos hux (Nat.succ_pos u)
  have h := Mertens.swap (x / (u + 1)) (fun i m => ArithmeticFunction.moebius i * F (x / m))
  have e1 : ∑ i ∈ Finset.Icc 1 (x / (u + 1)), ArithmeticFunction.moebius i *
      ∑ k ∈ Finset.Icc 1 (x / i / (u + 1)), F (x / i / k) =
      ∑ i ∈ Finset.Icc 1 (x / (u + 1)), ∑ k ∈ Finset.Icc 1 (x / (u + 1) / i),
        ArithmeticFunction.moebius i * F (x / (i * k)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hd : x / i / (u + 1) = x / (u + 1) / i := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [hd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.div_div_eq_div_mul]
  have e2 : ∑ m ∈ Finset.Icc 1 (x / (u + 1)), ∑ i ∈ m.divisors,
      ArithmeticFunction.moebius i * F (x / m) = F x := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)]
    · simp
    · intro m _ hm
      rw [← Finset.sum_mul, Mertens.divisor_sum]
      simp [hm]
  exact e1.trans (h.trans e2)

/-- The number of `k` with `y / k = q` is `y / q - y / (q + 1)`. This is the weight that the programs use.
-/
theorem Mertens.same_quotient (y q : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 y).filter fun k => y / k = q).card = y / q - y / (q + 1) := by
  have hq' : 0 < q := hq
  have h : ((Finset.Icc 1 y).filter fun k => y / k = q) =
      Finset.Ioc (y / (q + 1)) (y / q) := by
    ext k
    have hq1 : 0 < q + 1 := by omega
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      Nat.div_lt_iff_lt_mul hq1, Nat.le_div_iff_mul_le hq']
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      have hk : 0 < k := h1
      have a : q ≤ y / k := h3.ge
      have b : y / k < q + 1 := Nat.lt_succ_of_le h3.le
      rw [Nat.le_div_iff_mul_le hk] at a
      rw [Nat.div_lt_iff_lt_mul hk] at b
      constructor
      · rw [Nat.mul_comm k (q + 1)]
        exact b
      · rw [Nat.mul_comm k q]
        exact a
    · rintro ⟨h1, h2⟩
      have hk : 0 < k := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [h0, Nat.zero_mul] at h1
        exact Nat.not_lt_zero _ h1
      have hky : k ≤ y := by
        calc k = k * 1 := (Nat.mul_one k).symm
          _ ≤ k * q := Nat.mul_le_mul_left k hq
          _ ≤ y := h2
      have a : q ≤ y / k := by
        rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm q k]
        exact h2
      have b : y / k < q + 1 := by
        rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm (q + 1) k]
        exact h1
      exact ⟨⟨hk, hky⟩, Nat.le_antisymm (Nat.le_of_lt_succ b) a⟩
  rw [h, Nat.card_Ioc]

/-- A `k` is above the root of `y` exactly when its quotient is among those that the programs take by
weight. So no term is taken twice and none is left out. -/
theorem Mertens.root_split (y k : ℕ) (hk : 1 ≤ k) :
    Nat.sqrt y < k ↔ y / k ≤ y / (Nat.sqrt y + 1) := by
  have key : ∀ q s : ℕ, s * s ≤ y → q * (s + 1) ≤ y → y < (q + 1) * s → False := by
    intro q s h1 h2 h4
    have h5 : q < s := by
      have h : q * (s + 1) < (q + 1) * s := lt_of_le_of_lt h2 h4
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at h
      exact Nat.lt_of_add_lt_add_left h
    have h6 : (q + 1) * s ≤ s * s := Nat.mul_le_mul_right s h5
    exact absurd h4 (Nat.not_lt.mpr (h6.trans h1))
  have hk' : 0 < k := hk
  constructor
  · intro h
    exact Nat.div_le_div_left (Nat.succ_le_of_lt h) (Nat.succ_pos _)
  · intro h
    by_contra hn
    have hks : k ≤ Nat.sqrt y := Nat.le_of_not_lt hn
    have h3 : y < (y / (Nat.sqrt y + 1) + 1) * k :=
      (Nat.div_lt_iff_lt_mul hk').mp (Nat.lt_succ_of_le h)
    exact key (y / (Nat.sqrt y + 1)) (Nat.sqrt y) (Nat.sqrt_le y)
      (Nat.div_mul_le_self _ _)
      (lt_of_lt_of_le h3 (Nat.mul_le_mul_left _ hks))

/-- The terms of the line for `y` whose quotient lies from `a` to `z`: some `k` one by one up to the root,
and the others by their quotient, each with its weight. With any `F` in the place of M. -/
theorem Mertens.one_piece (y a z : ℕ) (ha : 1 ≤ a) (F : ℕ → ℤ) :
    ∑ k ∈ (Finset.Icc 1 y).filter (fun k => a ≤ y / k ∧ y / k ≤ z), F (y / k) =
      ∑ k ∈ Finset.Icc (y / (z + 1) + 1) (min (y / a) (Nat.sqrt y)), F (y / k) +
        ∑ q ∈ Finset.Icc a (min z (y / (Nat.sqrt y + 1))),
          ((y / q - y / (q + 1) : ℕ) : ℤ) * F q := by
  have hL : ∀ k, 1 ≤ k → (a ≤ y / k ↔ k ≤ y / a) := by
    intro k hk
    have hk' : 0 < k := hk
    have ha' : 0 < a := ha
    have h1 : a ≤ y / k ↔ a * k ≤ y := Nat.le_div_iff_mul_le hk'
    have h2 : k ≤ y / a ↔ k * a ≤ y := Nat.le_div_iff_mul_le ha'
    rw [Nat.mul_comm k a] at h2
    exact h1.trans h2.symm
  have hU : ∀ k, 1 ≤ k → (y / k ≤ z ↔ y / (z + 1) < k) := by
    intro k hk
    have hk' : 0 < k := hk
    have hz' : 0 < z + 1 := Nat.succ_pos z
    have h1 : y / k < z + 1 ↔ y < (z + 1) * k := Nat.div_lt_iff_lt_mul hk'
    have h2 : y / (z + 1) < k ↔ y < k * (z + 1) := Nat.div_lt_iff_lt_mul hz'
    rw [Nat.mul_comm k (z + 1)] at h2
    exact ⟨fun h => h2.mpr (h1.mp (Nat.lt_succ_of_le h)),
      fun h => Nat.le_of_lt_succ (h1.mpr (h2.mp h))⟩
  have split := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 y).filter (fun k => a ≤ y / k ∧ y / k ≤ z))
    (fun k => k ≤ Nat.sqrt y) (fun k => F (y / k))
  have e1 : ∑ k ∈ ((Finset.Icc 1 y).filter (fun k => a ≤ y / k ∧ y / k ≤ z)).filter
      (fun k => k ≤ Nat.sqrt y), F (y / k) =
      ∑ k ∈ Finset.Icc (y / (z + 1) + 1) (min (y / a) (Nat.sqrt y)), F (y / k) := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨Nat.succ_le_of_lt ((hU k h1).mp h4), (hL k h1).mp h3, h5⟩
    · rintro ⟨h1, h2, h3⟩
      have h1' : y / (z + 1) < k := h1
      have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h1')
      exact ⟨⟨⟨hk, le_trans h3 (Nat.sqrt_le_self y)⟩, (hL k hk).mpr h2, (hU k hk).mpr h1'⟩, h3⟩
  have e2 : ∑ k ∈ ((Finset.Icc 1 y).filter (fun k => a ≤ y / k ∧ y / k ≤ z)).filter
      (fun k => ¬ k ≤ Nat.sqrt y), F (y / k) =
      ∑ q ∈ Finset.Icc a (min z (y / (Nat.sqrt y + 1))),
        ((y / q - y / (q + 1) : ℕ) : ℤ) * F q := by
    have hmaps : ∀ k ∈ ((Finset.Icc 1 y).filter (fun k => a ≤ y / k ∧ y / k ≤ z)).filter
        (fun k => ¬ k ≤ Nat.sqrt y),
        y / k ∈ Finset.Icc a (min z (y / (Nat.sqrt y + 1))) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hk
      exact Finset.mem_Icc.mpr
        ⟨h3, le_min h4 ((Mertens.root_split y k h1).mp (lt_of_not_ge h5))⟩
    refine (Finset.sum_fiberwise_of_maps_to (g := fun k => y / k) hmaps
      (fun k => F (y / k))).symm.trans ?_
    refine Finset.sum_congr rfl ?_
    intro q hq
    have hq' := Finset.mem_Icc.mp hq
    have hzq := le_min_iff.mp hq'.2
    have hset : (((Finset.Icc 1 y).filter (fun k => a ≤ y / k ∧ y / k ≤ z)).filter
        (fun k => ¬ k ≤ Nat.sqrt y)).filter (fun k => y / k = q) =
        (Finset.Icc 1 y).filter (fun k => y / k = q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, _⟩, h6⟩
        exact ⟨h1, h6⟩
      · rintro ⟨h1, h6⟩
        have h3 : a ≤ y / k := by
          rw [h6]
          exact hq'.1
        have h4 : y / k ≤ z := by
          rw [h6]
          exact hzq.1
        have h7 : y / k ≤ y / (Nat.sqrt y + 1) := by
          rw [h6]
          exact hzq.2
        have h5 : Nat.sqrt y < k := (Mertens.root_split y k h1.1).mpr h7
        exact ⟨⟨⟨h1, h3, h4⟩, not_le_of_gt h5⟩, h6⟩
    have hc : ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k = q), F (y / k) =
        ((y / q - y / (q + 1) : ℕ) : ℤ) * F q := by
      have h8 : ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k = q), F (y / k) =
          ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k = q), F q := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        have h9 : y / k = q := (Finset.mem_filter.mp hk).2
        rw [h9]
      rw [h8, Finset.sum_const, nsmul_eq_mul,
        Mertens.same_quotient y q (le_trans ha hq'.1)]
    exact (Finset.sum_congr hset (fun _ _ => rfl)).trans hc
  exact split.symm.trans (congrArg₂ (fun u v : ℤ => u + v) e1 e2)

/-- The two sums of the Python function `_rest` are the terms with `y / k` up to `u`. For one line this
needs only `y < (u + 1) * (u + 2)`, a little less than `u` being at least the root of `y`. -/
theorem Mertens.small_terms (y u : ℕ) (hu : y < (u + 1) * (u + 2)) (F : ℕ → ℤ) :
    ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ u), F (y / k) =
      ∑ k ∈ Finset.Icc (y / (u + 1) + 1) (Nat.sqrt y), F (y / k) +
        ∑ q ∈ Finset.Icc 1 (y / (Nat.sqrt y + 1)), ((y / q - y / (q + 1) : ℕ) : ℤ) * F q := by
  have h := Mertens.one_piece y 1 u le_rfl F
  have e1 : min (y / 1) (Nat.sqrt y) = Nat.sqrt y := by
    rw [Nat.div_one]
    exact min_eq_right (Nat.sqrt_le_self y)
  have key : y < (u + 1) * (Nat.sqrt y + 1) := by
    rcases Nat.lt_or_ge u (Nat.sqrt y) with hs | hs
    · have h1 : u + 2 ≤ Nat.sqrt y + 1 := by omega
      exact lt_of_lt_of_le hu (Nat.mul_le_mul_left (u + 1) h1)
    · have h1 : Nat.sqrt y + 1 ≤ u + 1 := by omega
      have h2 : y < (Nat.sqrt y + 1) * (Nat.sqrt y + 1) := Nat.lt_succ_sqrt y
      exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right (Nat.sqrt y + 1) h1)
  have e2 : y / (Nat.sqrt y + 1) ≤ u :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr key)
  rw [e1, min_eq_right e2] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  exact ⟨fun h3 => ⟨Nat.div_pos hk'.2 hk'.1, h3⟩, fun h3 => h3.2⟩

/-- 1 minus the small terms of the line for `y` is the sum of its large terms. -/
theorem Mertens.large_terms (y u : ℕ) (hy : 1 ≤ y) :
    1 - ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ u),
        ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n =
      ∑ k ∈ Finset.Icc 1 (y / (u + 1)),
        ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n := by
  have split := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 y) (fun k => y / k ≤ u)
    (fun k => ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n)
  have hset : (Finset.Icc 1 y).filter (fun k => ¬ y / k ≤ u) =
      Finset.Icc 1 (y / (u + 1)) := by
    have hu' : 0 < u + 1 := Nat.succ_pos u
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      have hk : 0 < k := h1
      have h4 : u + 1 ≤ y / k := Nat.succ_le_of_lt (lt_of_not_ge h3)
      have h5 : (u + 1) * k ≤ y := (Nat.le_div_iff_mul_le hk).mp h4
      have h6 : k * (u + 1) ≤ y := (Nat.mul_comm k (u + 1)).le.trans h5
      exact ⟨h1, (Nat.le_div_iff_mul_le hu').mpr h6⟩
    · rintro ⟨h1, h2⟩
      have hk : 0 < k := h1
      have h5 : k * (u + 1) ≤ y := (Nat.le_div_iff_mul_le hu').mp h2
      have h6 : (u + 1) * k ≤ y := (Nat.mul_comm (u + 1) k).le.trans h5
      have h4 : u + 1 ≤ y / k := (Nat.le_div_iff_mul_le hk).mpr h6
      exact ⟨⟨h1, h2.trans (Nat.div_le_self _ _)⟩, not_le_of_gt (Nat.lt_of_succ_le h4)⟩
  rw [hset] at split
  have hl := Mertens.line y hy
  exact sub_eq_of_eq_add' (hl.symm.trans split.symm)

/-- The largest `i` of the fast way lies inside the table of scores exactly when `u` is at least the root of
`x`. So the condition of `Mertens.fast` is the exact one for the program. -/
theorem Mertens.table_enough (x u : ℕ) : x / (u + 1) ≤ u ↔ Nat.sqrt x ≤ u := by
  have h1 : x / (u + 1) < u + 1 ↔ x < (u + 1) * (u + 1) :=
    Nat.div_lt_iff_lt_mul (Nat.succ_pos u)
  have h2 : Nat.sqrt x < u + 1 ↔ x < (u + 1) * (u + 1) := Nat.sqrt_lt
  exact ⟨fun h => Nat.le_of_lt_succ (h2.mpr (h1.mp (Nat.lt_succ_of_le h))),
    fun h => Nat.le_of_lt_succ (h1.mpr (h2.mp (Nat.lt_succ_of_le h)))⟩

/-- The fast way before the small terms are grouped. This step holds for every `u` below `x`. -/
theorem Mertens.cut (x u : ℕ) (hux : u < x) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), ArithmeticFunction.moebius i *
      (1 - ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => x / i / k ≤ u),
        ∑ n ∈ Finset.Icc 1 (x / i / k), ArithmeticFunction.moebius n) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n := by
  refine Eq.trans ?_ (Mertens.cancel x u hux
    (fun y => ∑ n ∈ Finset.Icc 1 y, ArithmeticFunction.moebius n))
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Finset.mem_Icc.mp hi
  have h1 : 1 ≤ x / i := Nat.div_pos (hi'.2.trans (Nat.div_le_self _ _)) hi'.1
  exact congrArg (fun v : ℤ => ArithmeticFunction.moebius i * v)
    (Mertens.large_terms (x / i) u h1)

/-- The fast way, as `mertens` in Python computes it. `s` is the table of scores and `T` the table of their
running totals, both known only up to `u`. `S y` is 1, less `T (y / k)` for the `k` from `y / (u + 1) + 1`
to the root of `y`, less `T q` by weight for the `q` from 1 to `y / (root + 1)`. Then the sum of `s i * S (x
/ i)` over the `i` up to `x / (u + 1)` is M(x), for every `u` from the root of `x` up to `x - 1`. -/
theorem Mertens.fast (x u : ℕ) (hu : Nat.sqrt x ≤ u) (hux : u < x) (s T S : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ u → s n = ArithmeticFunction.moebius n)
    (hT : ∀ q, q ≤ u → T q = ∑ n ∈ Finset.Icc 1 q, s n)
    (hS : ∀ y, S y = 1 - ∑ k ∈ Finset.Icc (y / (u + 1) + 1) (Nat.sqrt y), T (y / k)
      - ∑ q ∈ Finset.Icc 1 (y / (Nat.sqrt y + 1)), ((y / q - y / (q + 1) : ℕ) : ℤ) * T q) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i * S (x / i) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n := by
  have hTM : ∀ q, q ≤ u → T q = ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n := by
    intro q hq
    rw [hT q hq]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    exact hs n hn'.1 (hn'.2.trans hq)
  have hx1 : x < (u + 1) * (u + 1) := Nat.sqrt_lt.mp (Nat.lt_succ_of_le hu)
  have hx2 : x < (u + 1) * (u + 2) :=
    lt_of_lt_of_le hx1 (Nat.mul_le_mul_left (u + 1) (Nat.le_succ (u + 1)))
  refine Eq.trans ?_ (Mertens.cut x u hux)
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Finset.mem_Icc.mp hi
  have hiu : i ≤ u := hi'.2.trans ((Mertens.table_enough x u).mpr hu)
  have hy : x / i < (u + 1) * (u + 2) := lt_of_le_of_lt (Nat.div_le_self x i) hx2
  have h := Mertens.small_terms (x / i) u hy T
  have hM : S (x / i) = 1 - ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => x / i / k ≤ u),
      ∑ n ∈ Finset.Icc 1 (x / i / k), ArithmeticFunction.moebius n := by
    have h3 : ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => x / i / k ≤ u), T (x / i / k) =
        ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => x / i / k ≤ u),
          ∑ n ∈ Finset.Icc 1 (x / i / k), ArithmeticFunction.moebius n := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      exact hTM _ (Finset.mem_filter.mp hk).2
    rw [← h3, h, hS (x / i), sub_sub]
  rw [hs i hi'.1 hiu, hM]

/-- The score as the README gives it: 0 when the square of a prime divides `n`, and otherwise 1 for an even
and -1 for an odd number of primes. -/
theorem Mertens.score (n : ℕ) (hn : 1 ≤ n) :
    ((∃ p, p.Prime ∧ p * p ∣ n) → ArithmeticFunction.moebius n = 0) ∧
      ((¬ ∃ p, p.Prime ∧ p * p ∣ n) →
        ArithmeticFunction.moebius n = (-1) ^ n.primeFactors.card) := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  constructor
  · rintro ⟨p, hp, hd⟩
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hs
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hs p hd))
  · intro h
    have hs : Squarefree n := by
      intro d hd
      by_contra hu
      have hd1 : d ≠ 1 := fun e => hu (Nat.isUnit_iff.mpr e)
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      exact h ⟨p, hp, (mul_dvd_mul hpd hpd).trans hd⟩
    have hc : n.primeFactors.card = n.primeFactorsList.length :=
      List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList hn0).mp hs)
    rw [ArithmeticFunction.moebius_apply_of_squarefree hs,
      ArithmeticFunction.cardFactors_apply, hc]

/-- The score as a product over the primes of `n`: 0 for a prime whose square divides `n`, and -1 for every
other. -/
theorem Mertens.as_product (n : ℕ) (hn : 1 ≤ n) :
    ArithmeticFunction.moebius n = ∏ p ∈ n.primeFactors, if p * p ∣ n then (0 : ℤ) else -1 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  by_cases h : ∃ p, p.Prime ∧ p * p ∣ n
  · rw [(Mertens.score n hn).1 h]
    obtain ⟨p, hp, hd⟩ := h
    have hm : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans hd, hn0⟩
    symm
    refine Finset.prod_eq_zero hm ?_
    simp [hd]
  · rw [(Mertens.score n hn).2 h]
    have e : (∏ p ∈ n.primeFactors, if p * p ∣ n then (0 : ℤ) else -1) =
        ∏ p ∈ n.primeFactors, (-1 : ℤ) := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      have hnd : ¬ p * p ∣ n := fun hd => h ⟨p, Nat.prime_of_mem_primeFactors hp, hd⟩
      simp [hnd]
    rw [e, Finset.prod_const]

/-- A number `m` up to the limit is a prime exactly when no smaller prime `p` up to the root of the limit
has `p * p ≤ m` and divides `m`. -/
theorem Mertens.unmarked (limit m : ℕ) (hm : 2 ≤ m) (hl : m ≤ limit) :
    m.Prime ↔ ¬ ∃ p, p.Prime ∧ p < m ∧ p ≤ Nat.sqrt limit ∧ p * p ≤ m ∧ p ∣ m := by
  constructor
  · rintro h ⟨p, hp, hlt, _, _, hd⟩
    rcases (Nat.dvd_prime h).mp hd with h1 | h1
    · exact hp.one_lt.ne' h1
    · exact hlt.ne h1
  · intro h
    by_contra hn
    have hm1 : m ≠ 1 := by omega
    have hm0 : 0 < m := by omega
    have hp : (Nat.minFac m).Prime := Nat.minFac_prime hm1
    have hsq : Nat.minFac m * Nat.minFac m ≤ m := by
      have h2 := Nat.minFac_sq_le_self hm0 hn
      rw [pow_two] at h2
      exact h2
    have h2 : 2 ≤ Nat.minFac m := hp.two_le
    have h3 : 2 * Nat.minFac m ≤ Nat.minFac m * Nat.minFac m :=
      Nat.mul_le_mul_right (Nat.minFac m) h2
    have hlt : Nat.minFac m < m := by linarith
    exact h ⟨Nat.minFac m, hp, hlt, Nat.le_sqrt.mpr (hsq.trans hl), hsq, Nat.minFac_dvd m⟩

/-- What the marks of the sieve mean after `j` steps, that is after the numbers 2 to `j + 1`. -/
theorem Mertens.marks (limit : ℕ) (c : ℕ → ℕ → Bool) (hc₀ : ∀ n, c 0 n = false)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n) (j n : ℕ) :
    c j n = true ↔ ∃ p, p.Prime ∧ p < j + 2 ∧ p ≤ Nat.sqrt limit ∧ p * p ≤ n ∧ p ∣ n := by
  induction j generalizing n with
  | zero =>
    constructor
    · intro h
      exact absurd ((hc₀ n).symm.trans h) (by decide)
    · rintro ⟨p, hp, hlt, _⟩
      have h2 := hp.two_le
      omega
  | succ j ih =>
    have hprime : j + 2 ≤ Nat.sqrt limit → (c j (j + 2) = false ↔ (j + 2).Prime) := by
      intro hle
      have hl : j + 2 ≤ limit := hle.trans (Nat.sqrt_le_self limit)
      have h2 := Mertens.unmarked limit (j + 2) (by omega) hl
      have h3 := ih (j + 2)
      rw [h2, ← h3]
      simp
    rw [hc j n]
    by_cases hcond : c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n
    · rw [ite_eq_left hcond]
      obtain ⟨h1, h2, h3, h4⟩ := hcond
      exact ⟨fun _ => ⟨j + 2, (hprime h2).mp h1, by omega, h2, h3, h4⟩, fun _ => rfl⟩
    · rw [ite_eq_right hcond, ih n]
      constructor
      · rintro ⟨p, hp, hlt, h⟩
        exact ⟨p, hp, by omega, h⟩
      · rintro ⟨p, hp, hlt, h2, h3, h4⟩
        rcases Nat.lt_or_ge p (j + 2) with h | h
        · exact ⟨p, hp, h, h2, h3, h4⟩
        · have e : p = j + 2 := by omega
          subst e
          exact (hcond ⟨(hprime h2).mpr hp, h2, h3, h4⟩).elim

/-- When the sieve comes to `j + 2`, it finds it unmarked exactly when it is a prime. -/
theorem Mertens.marks_prime (limit : ℕ) (c : ℕ → ℕ → Bool) (hc₀ : ∀ n, c 0 n = false)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n) (j : ℕ) (hj : j + 2 ≤ limit) :
    c j (j + 2) = false ↔ (j + 2).Prime := by
  have h2 := Mertens.unmarked limit (j + 2) (by omega) hj
  have h3 := Mertens.marks limit c hc₀ hc j (j + 2)
  have h4 : c j (j + 2) = false ↔ ¬ c j (j + 2) = true := by simp
  exact h4.trans ((not_congr h3).trans h2.symm)

/-- The entry of `n` after `j` steps: the product over the primes of `n` that have been visited, 0 for a
prime whose square divides `n` and -1 for every other. -/
theorem Mertens.sieve_step (limit : ℕ) (c : ℕ → ℕ → Bool) (s : ℕ → ℕ → ℤ)
    (hc₀ : ∀ n, c 0 n = false) (hs₀ : ∀ n, s 0 n = if n = 0 then 0 else 1)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n)
    (hs : ∀ j n, s (j + 1) n = if c j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n then 0 else -s j n) else s j n)
    (j n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ limit) :
    s j n = ∏ p ∈ n.primeFactors.filter (fun p => p < j + 2),
      if p * p ∣ n then (0 : ℤ) else -1 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp h1
  have ip : ∀ (P : Prop) (i : Decidable P) (a b : ℤ), P → @ite ℤ P i a b = a := by
    intro P i a b h
    simp [h]
  have iN : ∀ (P : Prop) (i : Decidable P) (a b : ℤ), ¬ P → @ite ℤ P i a b = b := by
    intro P i a b h
    simp [h]
  induction j with
  | zero =>
    have e : s 0 n = 1 := by
      rw [hs₀ n]
      exact iN _ _ _ _ hn0
    rw [e]
    symm
    apply Finset.prod_eq_one
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have h2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp'.1).two_le
    have h3 : p < 0 + 2 := hp'.2
    exact absurd h3 (by omega)
  | succ j ih =>
    rw [hs j n]
    by_cases hd : (j + 2).Prime ∧ j + 2 ∣ n
    · obtain ⟨hp, hd⟩ := hd
      have hle : j + 2 ≤ limit := (Nat.le_of_dvd h1 hd).trans hn
      have hcf : c j (j + 2) = false :=
        (Mertens.marks_prime limit c hc₀ hc j hle).mpr hp
      have hset : n.primeFactors.filter (fun p => p < j + 1 + 2) =
          insert (j + 2) (n.primeFactors.filter (fun p => p < j + 2)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h, h'⟩
          rcases Nat.lt_or_ge p (j + 2) with h3 | h3
          · exact Or.inr ⟨h, h3⟩
          · exact Or.inl (by omega)
        · rintro (h | ⟨h, h'⟩)
          · subst h
            exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩, by omega⟩
          · exact ⟨h, by omega⟩
      have hnot : j + 2 ∉ n.primeFactors.filter (fun p => p < j + 2) := by
        intro h
        exact absurd (Finset.mem_filter.mp h).2 (lt_irrefl _)
      rw [hset, Finset.prod_insert hnot, ← ih]
      have hcond : c j (j + 2) = false ∧ j + 2 ∣ n := ⟨hcf, hd⟩
      by_cases hq : (j + 2) * (j + 2) ∣ n
      · have hr : j + 2 ≤ Nat.sqrt limit :=
          Nat.le_sqrt.mpr ((Nat.le_of_dvd h1 hq).trans hn)
        have hrq : j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n := ⟨hr, hq⟩
        rw [ip _ _ _ _ hcond, ip _ _ _ _ hrq, ip _ _ _ _ hq, zero_mul]
      · have hrq : ¬ (j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n) := fun h => hq h.2
        rw [ip _ _ _ _ hcond, iN _ _ _ _ hrq, iN _ _ _ _ hq, neg_one_mul]
    · have hcond : ¬ (c j (j + 2) = false ∧ j + 2 ∣ n) := by
        rintro ⟨h, hd'⟩
        have hle : j + 2 ≤ limit := (Nat.le_of_dvd h1 hd').trans hn
        exact hd ⟨(Mertens.marks_prime limit c hc₀ hc j hle).mp h, hd'⟩
      rw [iN _ _ _ _ hcond, ih]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨h, by omega⟩
      · rintro ⟨h, h'⟩
        have hne : p ≠ j + 2 := by
          intro e
          subst e
          exact hd ⟨Nat.prime_of_mem_primeFactors h, Nat.dvd_of_mem_primeFactors h⟩
        exact ⟨h, by omega⟩

/-- The sieve, as `mobius` in Python does it. Step `j` takes the number `j + 2`. If it is not marked, the
entry of each multiple changes its sign; and if it is at most the root of the limit, the multiples of its
square become 0 and are marked from the square on. After the last step the entry of every `n` up to the
limit is its score, and the entry of 0 is 0. -/
theorem Mertens.sieve (limit : ℕ) (c : ℕ → ℕ → Bool) (s : ℕ → ℕ → ℤ)
    (hc₀ : ∀ n, c 0 n = false) (hs₀ : ∀ n, s 0 n = if n = 0 then 0 else 1)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n)
    (hs : ∀ j n, s (j + 1) n = if c j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n then 0 else -s j n) else s j n)
    (n : ℕ) (hn : n ≤ limit) :
    s (limit - 1) n = ArithmeticFunction.moebius n := by
  rcases Nat.eq_zero_or_pos n with h0 | h1
  · subst h0
    have h : ∀ j, s j 0 = 0 := by
      intro j
      induction j with
      | zero => simp [hs₀]
      | succ j ih => simpa [ih] using hs j 0
    simp [h]
  · rw [Mertens.sieve_step limit c s hc₀ hs₀ hc hs (limit - 1) n h1 hn,
      Mertens.as_product n h1]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    apply Finset.filter_true_of_mem
    intro p hp
    have h2 : p ≤ n := Nat.le_of_mem_primeFactors hp
    show p < limit - 1 + 2
    omega

/-- For every limit there is a run of the sieve, so `Mertens.sieve` is not an empty statement. -/
theorem Mertens.sieve_exists (limit : ℕ) : ∃ (c : ℕ → ℕ → Bool) (s : ℕ → ℕ → ℤ),
    (∀ n, c 0 n = false) ∧ (∀ n, s 0 n = if n = 0 then 0 else 1) ∧
    (∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n) ∧
    ∀ j n, s (j + 1) n = if c j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n then 0 else -s j n) else s j n := by
  have rec_ex : ∀ (α : Type) (a : α) (F : ℕ → α → α),
      ∃ f : ℕ → α, f 0 = a ∧ ∀ j, f (j + 1) = F j (f j) := by
    intro α a F
    exact ⟨fun j => Nat.rec (motive := fun _ => α) a F j, rfl, fun _ => rfl⟩
  obtain ⟨c, hc0, hc⟩ := rec_ex (ℕ → Bool) (fun _ => false)
    (fun (j : ℕ) (f : ℕ → Bool) (n : ℕ) =>
      if f (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
        (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else f n)
  obtain ⟨s, hs0, hs⟩ := rec_ex (ℕ → ℤ) (fun (n : ℕ) => if n = 0 then (0 : ℤ) else 1)
    (fun (j : ℕ) (g : ℕ → ℤ) (n : ℕ) =>
      if c j (j + 2) = false ∧ j + 2 ∣ n then
        (if j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n then (0 : ℤ) else -g n)
      else g n)
  exact ⟨c, s, fun n => congrFun hc0 n, fun n => congrFun hs0 n,
    fun j n => congrFun (hc j) n, fun j n => congrFun (hs j) n⟩

/-- `Mertens.sieve` needs `n ≤ limit`: with limit 1 the entry of 2 is still 1, and its score is -1. -/
theorem Mertens.sieve_beyond (s : ℕ → ℕ → ℤ)
    (hs₀ : ∀ n, s 0 n = if n = 0 then 0 else 1) :
    s (1 - 1) 2 ≠ ArithmeticFunction.moebius 2 := by
  have h : s (1 - 1) 2 = 1 := by
    have h2 := hs₀ 2
    simpa using h2
  rw [h, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num

/-- A number up to `hi` has at most one prime above the root of `hi`. -/
theorem Mertens.one_large (hi n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ hi) :
    (n.primeFactors.filter fun p => Nat.sqrt hi < p).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  by_contra hne
  have hpa : a.Prime := Nat.prime_of_mem_primeFactors ha'.1
  have hpb : b.Prime := Nat.prime_of_mem_primeFactors hb'.1
  have hda : a ∣ n := Nat.dvd_of_mem_primeFactors ha'.1
  have hdb : b ∣ n := Nat.dvd_of_mem_primeFactors hb'.1
  have hco : Nat.Coprime a b := (Nat.coprime_primes hpa hpb).mpr hne
  have hd : a * b ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hco hda hdb
  have hle : a * b ≤ hi := (Nat.le_of_dvd h1 hd).trans hn
  have h2 : hi < (Nat.sqrt hi + 1) * (Nat.sqrt hi + 1) := Nat.lt_succ_sqrt hi
  have h3 : (Nat.sqrt hi + 1) * (Nat.sqrt hi + 1) ≤ a * b :=
    Nat.mul_le_mul (Nat.succ_le_of_lt ha'.2) (Nat.succ_le_of_lt hb'.2)
  exact absurd (lt_of_lt_of_le h2 (h3.trans hle)) (lt_irrefl hi)

/-- The sieve of a piece, as `scores_into` and `score` in Rust do it. `P` is the product for `n` over the
primes up to the root of the last number `hi` of the piece: `-p` for a prime that divides `n`, and 0 when
its square does. If the product without its sign is below `n`, one large prime is missing and the sign is
turned. The result is the score. -/
theorem Mertens.scores (hi n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ hi) (P : ℤ)
    (hP : P = ∏ p ∈ (Finset.Icc 1 (Nat.sqrt hi)).filter Nat.Prime,
      if p * p ∣ n then (0 : ℤ) else if p ∣ n then -(p : ℤ) else 1) :
    (if P.natAbs < n then -P.sign else P.sign) = ArithmeticFunction.moebius n := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp h1
  by_cases h : ∃ p, p.Prime ∧ p * p ∣ n
  · rw [(Mertens.score n h1).1 h]
    obtain ⟨p, hp, hd⟩ := h
    have hle : p ≤ Nat.sqrt hi := Nat.le_sqrt.mpr ((Nat.le_of_dvd h1 hd).trans hn)
    have hP0 : P = 0 := by
      rw [hP]
      refine Finset.prod_eq_zero
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hle⟩, hp⟩) ?_
      simp [hd]
    rw [hP0]
    simp
  · rw [(Mertens.score n h1).2 h]
    have hs : Squarefree n := by
      intro d hd
      by_contra hu
      have hd1 : d ≠ 1 := fun e => hu (Nat.isUnit_iff.mpr e)
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      exact h ⟨p, hp, (mul_dvd_mul hpd hpd).trans hd⟩
    have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hs
    have key : ∀ A : Finset ℕ, ∏ p ∈ A, (-(p : ℤ)) =
        (-1) ^ A.card * ((∏ p ∈ A, p : ℕ) : ℤ) := by
      intro A
      have e : ∏ p ∈ A, (-(p : ℤ)) = ∏ p ∈ A, ((-1 : ℤ) * (p : ℤ)) :=
        Finset.prod_congr rfl (fun p _ => (neg_one_mul (p : ℤ)).symm)
      rw [e, Finset.prod_mul_distrib, Finset.prod_const, Nat.cast_prod]
    have sgn : ∀ (k a : ℕ), 0 < a → ((-1 : ℤ) ^ k * (a : ℤ)).natAbs = a ∧
        ((-1 : ℤ) ^ k * (a : ℤ)).sign = (-1) ^ k := by
      intro k a ha
      have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
      rcases neg_one_pow_eq_or ℤ k with e | e
      · rw [e, one_mul]
        exact ⟨by simp, Int.sign_eq_one_of_pos ha'⟩
      · rw [e, neg_one_mul]
        exact ⟨by simp, by rw [Int.sign_neg, Int.sign_eq_one_of_pos ha']⟩
    obtain ⟨A, hA⟩ : ∃ A, A = n.primeFactors.filter (fun p => p ≤ Nat.sqrt hi) := ⟨_, rfl⟩
    have memA : ∀ p, p ∈ A ↔ p ∈ n.primeFactors ∧ p ≤ Nat.sqrt hi := by
      intro p
      rw [hA, Finset.mem_filter]
    have hAs : A ⊆ n.primeFactors := fun p hp => ((memA p).mp hp).1
    have hPA : P = ∏ p ∈ A, (-(p : ℤ)) := by
      rw [hP]
      symm
      have hsub : A ⊆ (Finset.Icc 1 (Nat.sqrt hi)).filter Nat.Prime := by
        intro p hp
        have hp' := (memA p).mp hp
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hp'.2⟩, hpr⟩
      have e1 : ∏ p ∈ A, (-(p : ℤ)) =
          ∏ p ∈ A, (if p * p ∣ n then (0 : ℤ) else if p ∣ n then -(p : ℤ) else 1) := by
        refine Finset.prod_congr rfl ?_
        intro p hp
        have hp' := (memA p).mp hp
        have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp'.1
        have hnd : ¬ p * p ∣ n :=
          fun hd' => h ⟨p, Nat.prime_of_mem_primeFactors hp'.1, hd'⟩
        simp [hnd, hd]
      refine e1.trans (Finset.prod_subset hsub ?_)
      intro p hp hnp
      have hp' := Finset.mem_filter.mp hp
      have hle := (Finset.mem_Icc.mp hp'.1).2
      have hd : ¬ p ∣ n := fun hd =>
        hnp ((memA p).mpr ⟨Nat.mem_primeFactors.mpr ⟨hp'.2, hd, hn0⟩, hle⟩)
      have hnd : ¬ p * p ∣ n := fun hd' => h ⟨p, hp'.2, hd'⟩
      simp [hnd, hd]
    have hB : (n.primeFactors \ A).card ≤ 1 := by
      refine le_trans (Finset.card_le_card ?_) (Mertens.one_large hi n h1 hn)
      intro p hp
      have hp' := Finset.mem_sdiff.mp hp
      exact Finset.mem_filter.mpr ⟨hp'.1,
        Nat.lt_of_not_le fun hle => hp'.2 ((memA p).mpr ⟨hp'.1, hle⟩)⟩
    have hm : (∏ p ∈ n.primeFactors \ A, p) * ∏ p ∈ A, p = n :=
      (Finset.prod_sdiff hAs).trans hprod
    have hsgn : (-1 : ℤ) ^ (n.primeFactors \ A).card * (-1) ^ A.card =
        (-1) ^ n.primeFactors.card := by
      have h2 : (∏ _p ∈ n.primeFactors \ A, (-1 : ℤ)) * ∏ _p ∈ A, (-1 : ℤ) =
          ∏ _p ∈ n.primeFactors, (-1 : ℤ) := Finset.prod_sdiff hAs
      simpa only [Finset.prod_const] using h2
    have hapos : 0 < ∏ p ∈ A, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hAs hp)).pos
    obtain ⟨e1, e2⟩ := sgn A.card (∏ p ∈ A, p) hapos
    rw [hPA, key A, e1, e2, ← hsgn]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB with h0 | h0
    · have hBe := Finset.card_eq_zero.mp h0
      rw [hBe, Finset.prod_empty, one_mul] at hm
      rw [h0, hm]
      simp
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h0
      have hqm : q ∈ n.primeFactors \ A := by
        rw [hq]
        exact Finset.mem_singleton_self q
      have hq2 : 2 ≤ q :=
        (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hqm).1).two_le
      rw [hq, Finset.prod_singleton] at hm
      have hlt : ∏ p ∈ A, p < n := by
        have h3 := Nat.mul_le_mul_right (∏ p ∈ A, p) hq2
        rw [hm] at h3
        omega
      rw [h0]
      simp [hlt]

/-- `Mertens.scores` needs `1 ≤ n`: for 0 in a piece that ends before 4 the product is empty, so the rule
gives 1, and the score is 0. -/
theorem Mertens.scores_zero :
    (if (1 : ℤ).natAbs < 0 then -(1 : ℤ).sign else (1 : ℤ).sign) ≠ ArithmeticFunction.moebius 0 := by
  have h : ArithmeticFunction.moebius 0 = 0 := by simp
  rw [h]
  decide

/-- `Mertens.scores` needs `n ≤ hi`: with the primes up to the root of 3 the rule gives -1 for 6, and its
score is 1. -/
theorem Mertens.scores_short : (∏ p ∈ (Finset.Icc 1 (Nat.sqrt 3)).filter Nat.Prime,
      if p * p ∣ 6 then (0 : ℤ) else if p ∣ 6 then -(p : ℤ) else 1) = 1 ∧
    (if (1 : ℤ).natAbs < 6 then -(1 : ℤ).sign else (1 : ℤ).sign) ≠ ArithmeticFunction.moebius 6 := by
  have hs3 : Nat.sqrt 3 ≤ 1 :=
    Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by norm_num))
  have hco : Nat.Coprime 2 3 :=
    (Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)
  have h6 : ArithmeticFunction.moebius 6 = 1 := by
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hco
    have e2 : ((-1 : ℤ) * -1) = 1 := by norm_num
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three, e2] at h
    exact h
  constructor
  · apply Finset.prod_eq_one
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have h2 : 2 ≤ p := hp'.2.two_le
    have h3 : p ≤ Nat.sqrt 3 := (Finset.mem_Icc.mp hp'.1).2
    have h4 : p ≤ 1 := h3.trans hs3
    exact absurd h4 (by omega)
  · rw [h6]
    decide

/-- Without its sign no product of the Rust sieve, at any step, is above `n`. So 64 bits are enough for `n`
below 2 ^ 63. -/
theorem Mertens.fits (n m : ℕ) (h1 : 1 ≤ n) :
    (∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime, if p ∣ n then -(p : ℤ) else 1).natAbs ≤ n := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp h1
  have key : ∀ A : Finset ℕ, (∏ p ∈ A, if p ∣ n then -(p : ℤ) else 1).natAbs =
      ∏ p ∈ A, if p ∣ n then p else 1 := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have e : (if a ∣ n then -(a : ℤ) else 1).natAbs = if a ∣ n then a else 1 := by
        by_cases h : a ∣ n <;> simp [h]
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih, e]
  have hsub : ((Finset.Icc 1 m).filter Nat.Prime).filter (fun p => p ∣ n) ⊆ n.primeFactors := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp'.1
    exact Nat.mem_primeFactors.mpr ⟨hp2.2, hp'.2, hn0⟩
  have h2 : ∏ p ∈ ((Finset.Icc 1 m).filter Nat.Prime).filter (fun p => p ∣ n), p ∣
      ∏ p ∈ n.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h3 : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
  have h4 : (∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime, if p ∣ n then p else 1) =
      ∏ p ∈ ((Finset.Icc 1 m).filter Nat.Prime).filter (fun p => p ∣ n), p :=
    (Finset.prod_filter (fun p => p ∣ n) (fun p => p)).symm
  rw [key, h4]
  exact Nat.le_of_dvd h1 (h2.trans h3)

/-- The cube root in Python. `t` is the exact cube root of `n`, and `root` is a whole number less than 1
away from it, as a rounded float is that is off by less than a half. One step down when `root ^ 3` is above
`n` gives the exact whole cube root. -/
theorem Mertens.icbrt (n root : ℕ) (t : ℝ) (ht : t ^ 3 = n) (h : |(root : ℝ) - t| < 1) :
    (root - if n < root ^ 3 then 1 else 0) ^ 3 ≤ n ∧
      n < (root - (if n < root ^ 3 then 1 else 0) + 1) ^ 3 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ht0 : 0 ≤ t := by
    by_contra hneg
    have hneg' : t < 0 := lt_of_not_ge hneg
    have h1 : 0 < (-t) ^ 3 := pow_pos (by linarith) 3
    have h2 : (-t) ^ 3 = -(t ^ 3) := by ring
    rw [h2, ht] at h1
    linarith
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  by_cases hc : n < root ^ 3
  · obtain ⟨k, hk⟩ : ∃ k, root = k + 1 := by
      cases root with
      | zero => simp at hc
      | succ k => exact ⟨k, rfl⟩
    subst hk
    have e : (if n < (k + 1) ^ 3 then 1 else 0 : ℕ) = 1 := by simp [hc]
    rw [e, Nat.add_sub_cancel]
    refine ⟨?_, hc⟩
    push_cast at hr
    have h3 : (k : ℝ) ^ 3 ≤ t ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) 3
    rw [ht] at h3
    exact_mod_cast h3
  · have e : (if n < root ^ 3 then 1 else 0 : ℕ) = 0 := by simp [hc]
    rw [e, Nat.sub_zero]
    refine ⟨Nat.le_of_not_lt hc, ?_⟩
    have h3 : t ^ 3 < ((root : ℝ) + 1) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) ht0 (by norm_num)
    rw [ht] at h3
    exact_mod_cast h3

/-- `Mertens.icbrt` needs a distance below 1: from 1, which is exactly 1 away from the cube root 2 of 8, the
rule gives 1. -/
theorem Mertens.icbrt_far : ¬ 8 < (1 - (if 8 < 1 ^ 3 then 1 else 0) + 1) ^ 3 ∧
    (2 : ℝ) ^ 3 = (8 : ℕ) ∧ |((1 : ℕ) : ℝ) - 2| = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · have h : ((1 : ℕ) : ℝ) - 2 = -1 := by
      rw [Nat.cast_one]
      norm_num
    rw [h, abs_neg, abs_one]

/-- The cube root in Rust, which tries the bits 42 down to 0, is exact for every `n` below 2 ^ 129. -/
theorem Mertens.icbrt_bits (n : ℕ) (hn : n < 2 ^ 129) (R : ℕ → ℕ) (h₀ : R 0 = 0)
    (hR : ∀ j, j < 43 → R (j + 1) =
      if (R j + 2 ^ (42 - j)) ^ 3 ≤ n then R j + 2 ^ (42 - j) else R j) :
    R 43 ^ 3 ≤ n ∧ n < (R 43 + 1) ^ 3 := by
  have key : ∀ j, j ≤ 43 → R j ^ 3 ≤ n ∧ n < (R j + 2 ^ (43 - j)) ^ 3 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [h₀]
      refine ⟨by simp, ?_⟩
      have e : ((0 : ℕ) + 2 ^ (43 - 0)) ^ 3 = 2 ^ 129 := by norm_num
      rw [e]
      exact hn
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have e1 : 43 - j = (42 - j) + 1 := by omega
      have e2 : 43 - (j + 1) = 42 - j := by omega
      have e3 : (2 : ℕ) ^ (43 - j) = 2 ^ (42 - j) + 2 ^ (42 - j) := by
        rw [e1, pow_succ, mul_two]
      rw [e3, ← add_assoc] at h2
      have hR' := hR j (by omega)
      rw [e2]
      split_ifs at hR' with hc
      · rw [hR']
        exact ⟨hc, h2⟩
      · rw [hR']
        exact ⟨h1, Nat.lt_of_not_le hc⟩
  have h := key 43 le_rfl
  simpa using h

/-- For `x` from 2 on, the whole cube root `u` of `x ^ 2` is at least the root of `x` and below `x`, as the
fast way needs. -/
theorem Mertens.sieve_limit (x u : ℕ) (hx : 2 ≤ x) (h1 : u ^ 3 ≤ x ^ 2) (h2 : x ^ 2 < (u + 1) ^ 3) :
    Nat.sqrt x ≤ u ∧ u < x := by
  constructor
  · by_contra hn
    have h3 : u + 1 ≤ Nat.sqrt x := Nat.succ_le_of_lt (Nat.lt_of_not_le hn)
    have h4 : (u + 1) ^ 3 ≤ (Nat.sqrt x) ^ 3 := Nat.pow_le_pow_left h3 3
    have h5 : (Nat.sqrt x) ^ 3 ≤ (Nat.sqrt x) ^ 4 :=
      Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (Nat.succ_pos u) h3) (by decide)
    have h6 : (Nat.sqrt x) ^ 4 = (Nat.sqrt x * Nat.sqrt x) ^ 2 := by ring
    have h7 : (Nat.sqrt x * Nat.sqrt x) ^ 2 ≤ x ^ 2 :=
      Nat.pow_le_pow_left (Nat.sqrt_le x) 2
    exact absurd h2 (Nat.not_lt.mpr (h4.trans (h5.trans (h6.le.trans h7))))
  · by_contra hn
    have h3 : x ≤ u := Nat.le_of_not_lt hn
    have h4 : x ^ 3 ≤ x ^ 2 := (Nat.pow_le_pow_left h3 3).trans h1
    have h5 : x ^ 2 < x ^ 3 := Nat.pow_lt_pow_right hx (by decide)
    exact absurd h5 (Nat.not_lt.mpr h4)

/-- `Mertens.sieve_limit` needs `2 ≤ x`: for 1 the limit is 1 itself. Both programs return M(1) before they
come to this. -/
theorem Mertens.sieve_limit_one : 1 ^ 3 ≤ 1 ^ 2 ∧ 1 ^ 2 < (1 + 1) ^ 3 ∧ ¬ 1 < 1 := by
  norm_num

/-- The comparison of both programs, which uses whole numbers only, orders the ratios M(n) / root(n)
exactly. -/
theorem Mertens.compare (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (a b : ℤ) :
    b * |b| * m < a * |a| * n ↔ (b : ℝ) / √n < (a : ℝ) / √m := by
  have key : ∀ x y : ℝ, x < y → x * |x| < y * |y| := by
    intro x y h
    rcases le_or_gt 0 x with hx | hx
    · have hy : 0 < y := lt_of_le_of_lt hx h
      rw [abs_of_nonneg hx, abs_of_pos hy]
      have h2 : 0 < y + x := by linarith
      nlinarith [mul_pos (sub_pos.mpr h) h2]
    · rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_neg hx, abs_of_nonneg hy]
        nlinarith [mul_pos_of_neg_of_neg hx hx, mul_nonneg hy hy]
      · rw [abs_of_neg hx, abs_of_neg hy]
        have h2 : 0 < -(x + y) := by linarith
        nlinarith [mul_pos (sub_pos.mpr h) h2]
  have kiff : ∀ x y : ℝ, x * |x| < y * |y| ↔ x < y := by
    intro x y
    constructor
    · intro h
      by_contra hn
      rcases lt_or_eq_of_le (not_lt.mp hn) with h1 | h1
      · exact lt_asymm h (key _ _ h1)
      · rw [h1] at h
        exact lt_irrefl _ h
    · exact key x y
  have spos : ∀ k : ℕ, 1 ≤ k → 0 < Real.sqrt (k : ℝ) := by
    intro k hk
    have hk' : 0 < k := hk
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk')
  have e : ∀ (k : ℕ) (c : ℤ), 1 ≤ k →
      ((c : ℝ) * Real.sqrt (k : ℝ)) * |(c : ℝ) * Real.sqrt (k : ℝ)| =
        ((c * |c| * (k : ℤ) : ℤ) : ℝ) := by
    intro k c hk
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg k)
    rw [abs_mul, abs_of_pos (spos k hk)]
    have h1 : (c : ℝ) * Real.sqrt (k : ℝ) * (|(c : ℝ)| * Real.sqrt (k : ℝ)) =
        (c : ℝ) * |(c : ℝ)| * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
    rw [h1, hsq]
    push_cast
    rfl
  rw [div_lt_div_iff₀ (spos n hn) (spos m hm),
    ← kiff ((b : ℝ) * Real.sqrt (m : ℝ)) ((a : ℝ) * Real.sqrt (n : ℝ)),
    e m b hm, e n a hn]
  exact Int.cast_lt.symm

/-- `Mertens.compare` needs steps from 1 on. -/
theorem Mertens.compare_zero : ¬ ((1 : ℤ) * |1| * (0 : ℕ) < 1 * |1| * (1 : ℕ) ↔
    ((1 : ℤ) : ℝ) / √(1 : ℕ) < ((1 : ℤ) : ℝ) / √(0 : ℕ)) := by
  intro h
  have h1 := h.mp (by norm_num)
  norm_num at h1

/-- The rule of `may_be_higher`: no later `n` with a total that is no larger has a higher ratio than a
record that is not below 0. -/
theorem Mertens.skip (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (a b : ℤ) (hab : a ≤ b) (hb : 0 ≤ b) :
    (a : ℝ) / √n ≤ (b : ℝ) / √m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have h : 0 < m := hm
    exact_mod_cast h
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hm0 hmn'
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hs : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hmn'
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hb' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ hsn hsm]
  exact mul_le_mul hab' hs hsm.le hb'

/-- `Mertens.skip` needs a record that is not below 0: the total -1 has a higher ratio at step 2 than at
step 1. -/
theorem Mertens.skip_below : (-1 : ℤ) * |-1| * (2 : ℕ) < -1 * |-1| * (1 : ℕ) := by
  norm_num

/-- `Mertens.skip` needs the later step: the total 1 has a higher ratio at step 1 than at step 2. -/
theorem Mertens.skip_earlier : (1 : ℤ) * |1| * (1 : ℕ) < 1 * |1| * (2 : ℕ) := by
  norm_num

/-- The bound of `may_hold_higher` in Rust: no ratio in a piece is above the one of its highest total at the
first number of the piece, or at the last number when that total is below 0. -/
theorem Mertens.top_of_piece (t : ℕ → ℤ) (a z n : ℕ) (T : ℤ) (ha : 1 ≤ a) (han : a ≤ n) (hnz : n ≤ z)
    (hT : t n ≤ T) : (t n : ℝ) / √n ≤ (T : ℝ) / √((if 0 ≤ T then a else z : ℕ) : ℝ) := by
  split_ifs with h
  · exact Mertens.skip a n ha han (t n) T hT h
  · have hT0 : (T : ℝ) ≤ 0 := by
      have h1 : T ≤ 0 := by omega
      exact_mod_cast h1
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have h1 : 0 < n := by omega
      exact_mod_cast h1
    have hnz' : (n : ℝ) ≤ (z : ℝ) := by exact_mod_cast hnz
    have hz0 : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le hn0 hnz'
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have hsz : 0 < Real.sqrt (z : ℝ) := Real.sqrt_pos.mpr hz0
    have hs : Real.sqrt (n : ℝ) ≤ Real.sqrt (z : ℝ) := Real.sqrt_le_sqrt hnz'
    have hT' : (t n : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    rw [div_le_div_iff₀ hsn hsz]
    have h1 : (t n : ℝ) * Real.sqrt (z : ℝ) ≤ (T : ℝ) * Real.sqrt (z : ℝ) :=
      mul_le_mul_of_nonneg_right hT' hsz.le
    have h2 : (T : ℝ) * Real.sqrt (z : ℝ) ≤ (T : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonpos_left hs hT0
    exact h1.trans h2

/-- One look at the numbers `a` to `a + len - 1` from the record `b`: the record stays when none of them is
higher, and otherwise it becomes the first of the highest among them. -/
theorem Mertens.scan (t : ℕ → ℤ) (b a len : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ a) (r : ℕ)
    (hr : r = (List.range' a len).foldl
      (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) b) :
    (r = b ∧ ∀ n, a ≤ n → n < a + len → (t n : ℝ) / √n ≤ (t b : ℝ) / √b) ∨
      ((a ≤ r ∧ r < a + len) ∧ (t b : ℝ) / √b < (t r : ℝ) / √r ∧
        (∀ n, a ≤ n → n < a + len → (t n : ℝ) / √n ≤ (t r : ℝ) / √r) ∧
        ∀ n, a ≤ n → n < r → (t n : ℝ) / √n < (t r : ℝ) / √r) := by
  induction len generalizing r with
  | zero =>
    left
    refine ⟨by simpa using hr, ?_⟩
    intro n h1 h2
    exact absurd h2 (by omega)
  | succ len ih =>
    have e : List.range' a (len + 1) = List.range' a len ++ [a + len] := by
      exact List.range'_1_concat
    rw [e, List.foldl_append] at hr
    obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ, r0 = (List.range' a len).foldl
      (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) b := ⟨_, rfl⟩
    rw [← hr0] at hr
    have hstep : r = if t r0 * |t r0| * ((a + len : ℕ) : ℤ) <
        t (a + len) * |t (a + len)| * (r0 : ℤ) then a + len else r0 := hr
    have hr01 : 1 ≤ r0 := by
      rcases ih r0 hr0 with ⟨h, _⟩ | ⟨⟨h, _⟩, _⟩
      · omega
      · omega
    have hall : ∀ n, a ≤ n → n < a + len → (t n : ℝ) / √n ≤ (t r0 : ℝ) / √r0 := by
      rcases ih r0 hr0 with ⟨h, h'⟩ | ⟨_, _, h', _⟩
      · rw [h]
        exact h'
      · exact h'
    have hbr : (t b : ℝ) / √b ≤ (t r0 : ℝ) / √r0 := by
      rcases ih r0 hr0 with ⟨h, _⟩ | ⟨_, h', _, _⟩
      · clear hstep hr hall ih
        subst h
        exact le_rfl
      · exact h'.le
    have hc := Mertens.compare (a + len) r0 (by omega) hr01 (t (a + len)) (t r0)
    split_ifs at hstep with h
    · have hlt := hc.mp h
      rw [hstep]
      right
      refine ⟨⟨by omega, by omega⟩, lt_of_le_of_lt hbr hlt, ?_, ?_⟩
      · intro n h1 h2
        rcases Nat.lt_or_ge n (a + len) with h3 | h3
        · exact (hall n h1 h3).trans hlt.le
        · have h4 : n = a + len := by omega
          rw [h4]
      · intro n h1 h2
        exact lt_of_le_of_lt (hall n h1 h2) hlt
    · have hge := not_lt.mp (fun h' => h (hc.mpr h'))
      have hall' : ∀ n, a ≤ n → n < a + (len + 1) →
          (t n : ℝ) / √n ≤ (t r0 : ℝ) / √r0 := by
        intro n h1 h2
        rcases Nat.lt_or_ge n (a + len) with h3 | h3
        · exact hall n h1 h3
        · have h4 : n = a + len := by omega
          rw [h4]
          exact hge
      rw [hstep]
      rcases ih r0 hr0 with ⟨h1, _⟩ | ⟨⟨h1, h2⟩, h3, _, h5⟩
      · left
        refine ⟨h1, ?_⟩
        rw [← h1]
        exact hall'
      · right
        exact ⟨⟨h1, by omega⟩, h3, hall', h5⟩

/-- The walk in blocks of `w` numbers, as in Python. `t n` is the total at step `n`. A block is looked at
only when it holds a total above the one of the record, or when the record is below 0. At the end the record
`m` is the first place from `lo` to `hi` where `t n / √n` is highest. -/
theorem Mertens.walk (t : ℕ → ℤ) (lo hi w : ℕ) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hw : 1 ≤ w) (b : ℕ → ℕ)
    (hb₀ : b 0 = lo)
    (hb : ∀ j, b (j + 1) =
      if (∃ n ∈ Finset.Ico (lo + j * w) (min (lo + j * w + w) (hi + 1)), t (b j) < t n) ∨ t (b j) < 0 then
        (List.range' (lo + j * w) (min (lo + j * w + w) (hi + 1) - (lo + j * w))).foldl
          (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j)
      else b j)
    (m : ℕ) (hm : m = b ((hi - lo) / w + 1)) :
    (lo ≤ m ∧ m ≤ hi) ∧ (∀ n, lo ≤ n → n ≤ hi → (t n : ℝ) / √n ≤ (t m : ℝ) / √m) ∧
      ∀ n, lo ≤ n → n < m → (t n : ℝ) / √n < (t m : ℝ) / √m := by
  have hw' : 0 < w := hw
  have ip : ∀ (P : Prop) (i : Decidable P) (c d : ℕ), P → @ite ℕ P i c d = c := by
    intro P i c d h
    simp [h]
  have iN : ∀ (P : Prop) (i : Decidable P) (c d : ℕ), ¬ P → @ite ℕ P i c d = d := by
    intro P i c d h
    simp [h]
  have key : ∀ j : ℕ, (lo ≤ b j ∧ b j ≤ hi) ∧ b j ≤ lo + j * w ∧
      (∀ n : ℕ, lo ≤ n → n < lo + j * w → n ≤ hi →
        (t n : ℝ) / √n ≤ (t (b j) : ℝ) / √(b j)) ∧
      ∀ n : ℕ, lo ≤ n → n < b j → (t n : ℝ) / √n < (t (b j) : ℝ) / √(b j) := by
    intro j
    induction j with
    | zero =>
      rw [hb₀]
      refine ⟨⟨le_rfl, hlh⟩, Nat.le_add_right _ _, ?_, ?_⟩
      · intro n h1 h2 _
        rw [Nat.zero_mul] at h2
        exact absurd h2 (by omega)
      · intro n h1 h2
        exact absurd h2 (by omega)
    | succ j ih =>
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := ih
      have hjw : (j + 1) * w = j * w + w := by ring
      have hbj := hb j
      obtain ⟨A, hA⟩ : ∃ A, A = lo + j * w := ⟨_, rfl⟩
      have hA' : lo + (j + 1) * w = A + w := by
        rw [hA, hjw, Nat.add_assoc]
      have hloA : lo ≤ A := by
        rw [hA]
        exact Nat.le_add_right _ _
      have hA1 : 1 ≤ A := hlo.trans hloA
      have hb1 : 1 ≤ b j := hlo.trans h1
      rw [← hA] at hbj h3 h4
      rw [hA']
      clear hA' hjw hA
      by_cases hc : (∃ n ∈ Finset.Ico A (min (A + w) (hi + 1)), t (b j) < t n) ∨ t (b j) < 0
      · have hr := hbj.trans (ip _ _ _ _ hc)
        rcases Mertens.scan t (b j) A (min (A + w) (hi + 1) - A) hb1 hA1 (b (j + 1)) hr with
          ⟨e, h6⟩ | ⟨⟨h6, h7⟩, h8, h9, h10⟩
        · rw [e]
          refine ⟨⟨h1, h2⟩, by omega, ?_, h5⟩
          intro n g1 g2 g3
          rcases Nat.lt_or_ge n A with g4 | g4
          · exact h4 n g1 g4 g3
          · exact h6 n g4 (by omega)
        · refine ⟨⟨by omega, by omega⟩, by omega, ?_, ?_⟩
          · intro n g1 g2 g3
            rcases Nat.lt_or_ge n A with g4 | g4
            · exact (h4 n g1 g4 g3).trans h8.le
            · exact h9 n g4 (by omega)
          · intro n g1 g2
            rcases Nat.lt_or_ge n A with g4 | g4
            · exact lt_of_le_of_lt (h4 n g1 g4 (by omega)) h8
            · exact h10 n g4 g2
      · have e : b (j + 1) = b j := hbj.trans (iN _ _ _ _ hc)
        rw [e]
        refine ⟨⟨h1, h2⟩, by omega, ?_, h5⟩
        intro n g1 g2 g3
        rcases Nat.lt_or_ge n A with g4 | g4
        · exact h4 n g1 g4 g3
        · have g5 : t n ≤ t (b j) := by
            by_contra g
            exact hc (Or.inl ⟨n, Finset.mem_Ico.mpr ⟨g4, by omega⟩, not_le.mp g⟩)
          have g6 : 0 ≤ t (b j) := not_lt.mp fun g => hc (Or.inr g)
          exact Mertens.skip (b j) n hb1 (h3.trans g4) (t n) (t (b j)) g5 g6
  have hk := key ((hi - lo) / w + 1)
  rw [← hm] at hk
  have hlt : hi - lo < ((hi - lo) / w + 1) * w :=
    (Nat.div_lt_iff_lt_mul hw').mp (Nat.lt_succ_self _)
  obtain ⟨k1, _, k3, k4⟩ := hk
  exact ⟨k1, fun n g1 g2 => k3 n g1 (by omega) g2, k4⟩

/-- The same walk on the turned totals finds the first place of the lowest ratio, as the Python program uses
it. -/
theorem Mertens.walk_lowest (t : ℕ → ℤ) (lo hi w : ℕ) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hw : 1 ≤ w)
    (b : ℕ → ℕ) (hb₀ : b 0 = lo)
    (hb : ∀ j, b (j + 1) =
      if (∃ n ∈ Finset.Ico (lo + j * w) (min (lo + j * w + w) (hi + 1)), -t (b j) < -t n) ∨
          -t (b j) < 0 then
        (List.range' (lo + j * w) (min (lo + j * w + w) (hi + 1) - (lo + j * w))).foldl
          (fun m n => if -t m * |-t m| * n < -t n * |-t n| * m then n else m) (b j)
      else b j)
    (m : ℕ) (hm : m = b ((hi - lo) / w + 1)) :
    (lo ≤ m ∧ m ≤ hi) ∧ (∀ n, lo ≤ n → n ≤ hi → (t m : ℝ) / √m ≤ (t n : ℝ) / √n) ∧
      ∀ n, lo ≤ n → n < m → (t m : ℝ) / √m < (t n : ℝ) / √n := by
  have h := Mertens.walk (fun n => -t n) lo hi w hlo hlh hw b hb₀ hb m hm
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · intro n g1 g2
    have h4 : ((-t n : ℤ) : ℝ) / √n ≤ ((-t m : ℤ) : ℝ) / √m := h2 n g1 g2
    have e1 : ((-t n : ℤ) : ℝ) / √n = -((t n : ℝ) / √n) := by
      rw [Int.cast_neg, neg_div]
    have e2 : ((-t m : ℤ) : ℝ) / √m = -((t m : ℝ) / √m) := by
      rw [Int.cast_neg, neg_div]
    rw [e1, e2] at h4
    exact neg_le_neg_iff.mp h4
  · intro n g1 g2
    have h4 : ((-t n : ℤ) : ℝ) / √n < ((-t m : ℤ) : ℝ) / √m := h3 n g1 g2
    have e1 : ((-t n : ℤ) : ℝ) / √n = -((t n : ℝ) / √n) := by
      rw [Int.cast_neg, neg_div]
    have e2 : ((-t m : ℤ) : ℝ) / √m = -((t m : ℝ) / √m) := by
      rw [Int.cast_neg, neg_div]
    rw [e1, e2] at h4
    exact neg_lt_neg_iff.mp h4

/-- The walk of the Rust program for one of its two ends. Piece `p` goes from `a p` to `z p`, and `T p` is
its highest total. In batch `j`, which has `v` pieces, every piece is judged by the record `b j` from before
the batch; it is looked at again when it may hold a higher ratio or when the other end asks for it. The
results `q j p` are joined in order, and a tie keeps the earlier one. The last record is the first place of
the highest ratio. -/
theorem Mertens.walk_pieces (t : ℕ → ℤ) (lo hi w v : ℕ) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hw : 1 ≤ w)
    (hv : 1 ≤ v) (a z : ℕ → ℕ) (ha : ∀ p, a p = lo + p * w) (hz : ∀ p, z p = min (a p + w - 1) hi)
    (T : ℕ → ℤ) (hT : ∀ p, a p ≤ hi → IsGreatest (t '' Set.Icc (a p) (z p)) (T p))
    (other : ℕ → Bool) (b : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (q : ℕ → ℕ → ℕ)
    (hq : ∀ j p, q j p = (List.range' (a p) (z p + 1 - a p)).foldl
      (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j))
    (hb₀ : b 0 = lo) (hg₀ : ∀ j, g j 0 = b j) (hb : ∀ j, b (j + 1) = g j v)
    (hg : ∀ j i, g j (i + 1) =
      if a (j * v + i) ≤ hi ∧ (t (b j) * |t (b j)| *
          ((if 0 ≤ T (j * v + i) then a (j * v + i) else z (j * v + i) : ℕ) : ℤ) <
          T (j * v + i) * |T (j * v + i)| * b j ∨ other (j * v + i) = true) then
        (if t (g j i) * |t (g j i)| * q j (j * v + i) <
            t (q j (j * v + i)) * |t (q j (j * v + i))| * g j i then q j (j * v + i) else g j i)
      else g j i)
    (m : ℕ) (hm : m = b ((hi - lo) / (w * v) + 1)) :
    (lo ≤ m ∧ m ≤ hi) ∧ (∀ n, lo ≤ n → n ≤ hi → (t n : ℝ) / √n ≤ (t m : ℝ) / √m) ∧
      ∀ n, lo ≤ n → n < m → (t n : ℝ) / √n < (t m : ℝ) / √m := by
  have ic : ∀ (P : Prop) (i : Decidable P) (c d x : ℕ), x = @ite ℕ P i c d →
      (P ∧ x = c) ∨ (¬ P ∧ x = d) := by
    intro P i c d x h
    by_cases hP : P
    · left
      refine ⟨hP, ?_⟩
      rw [h]
      simp [hP]
    · right
      refine ⟨hP, ?_⟩
      rw [h]
      simp [hP]
  obtain ⟨Inv, hInv⟩ : ∃ Inv : ℕ → ℕ → Prop, ∀ c A : ℕ, Inv c A ↔
      ((lo ≤ c ∧ c ≤ hi) ∧ c ≤ A ∧
        (∀ n : ℕ, lo ≤ n → n < A → n ≤ hi → (t n : ℝ) / √n ≤ (t c : ℝ) / √c) ∧
        ∀ n : ℕ, lo ≤ n → n < c → (t n : ℝ) / √n < (t c : ℝ) / √c) :=
    ⟨fun c A => ((lo ≤ c ∧ c ≤ hi) ∧ c ≤ A ∧
        (∀ n : ℕ, lo ≤ n → n < A → n ≤ hi → (t n : ℝ) / √n ≤ (t c : ℝ) / √c) ∧
        ∀ n : ℕ, lo ≤ n → n < c → (t n : ℝ) / √n < (t c : ℝ) / √c), fun _ _ => Iff.rfl⟩
  have inner : ∀ j : ℕ, Inv (b j) (lo + j * v * w) → ∀ i : ℕ,
      Inv (g j i) (lo + (j * v + i) * w) ∧
        (t (b j) : ℝ) / √(b j) ≤ (t (g j i) : ℝ) / √(g j i) := by
    intro j hj i
    have hj' := (hInv _ _).mp hj
    obtain ⟨⟨b1, b2⟩, _⟩ := hj'
    have hb1 : 1 ≤ b j := hlo.trans b1
    induction i with
    | zero =>
      have e0 : j * v + 0 = j * v := Nat.add_zero _
      rw [hg₀ j, e0]
      exact ⟨hj, le_rfl⟩
    | succ i ih =>
      obtain ⟨hI, hR⟩ := ih
      obtain ⟨p, hp⟩ : ∃ p, p = j * v + i := ⟨_, rfl⟩
      have hA : lo + (j * v + (i + 1)) * w = a p + w := by
        rw [ha p, hp]
        ring
      have hA0 : lo + (j * v + i) * w = a p := by
        rw [ha p, hp]
      rw [hA]
      rw [hA0] at hI
      have hI' := (hInv _ _).mp hI
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hI'
      have hzp := hz p
      have haE : lo ≤ a p := by
        rw [ha p]
        exact Nat.le_add_right _ _
      have ha1 : 1 ≤ a p := hlo.trans haE
      have hc1 : 1 ≤ g j i := hlo.trans h1
      have hza : a p ≤ hi → a p ≤ z p := by
        intro hh
        omega
      have hE : a p ≤ hi → 1 ≤ (if 0 ≤ T p then a p else z p : ℕ) := by
        intro hh
        have hza' := hza hh
        split_ifs
        · exact ha1
        · exact ha1.trans hza'
      have hcmp := fun (hh : a p ≤ hi) =>
        Mertens.compare _ (b j) (hE hh) hb1 (T p) (t (b j))
      have hqp := hq j (j * v + i)
      have hgi := hg j i
      rw [← hp] at hgi hqp
      have hscan := Mertens.scan t (b j) (a p) (z p + 1 - a p) hb1 ha1 (q j p) hqp
      clear hqp
      rcases ic _ _ _ _ _ hgi with ⟨⟨k0, k1⟩, e⟩ | ⟨k1, e⟩
      · clear hgi k1
        have hza' := hza k0
        have hr1 : 1 ≤ q j p := by
          clear e
          rcases hscan with ⟨h, _⟩ | ⟨⟨h, _⟩, _⟩
          · rw [h]
            exact hb1
          · exact ha1.trans h
        have hcq := Mertens.compare (q j p) (g j i) hr1 hc1 (t (q j p)) (t (g j i))
        rcases ic _ _ _ _ _ e with ⟨y, e'⟩ | ⟨y, e'⟩
        · have hlt := hcq.mp y
          clear y e hcq
          rw [e']
          rcases hscan with ⟨hq1, _⟩ | ⟨⟨s1, s2⟩, s3, s4, s5⟩
          · exfalso
            rw [hq1] at hlt
            exact absurd hlt (not_lt.mpr hR)
          · refine ⟨(hInv _ _).mpr ⟨⟨by omega, by omega⟩, by omega, ?_, ?_⟩, s3.le⟩
            · intro n g1 g2 g3
              rcases Nat.lt_or_ge n (a p) with g4 | g4
              · exact (h4 n g1 g4 g3).trans hlt.le
              · exact s4 n g4 (by omega)
            · intro n g1 g2
              rcases Nat.lt_or_ge n (a p) with g4 | g4
              · exact lt_of_le_of_lt (h4 n g1 g4 (by omega)) hlt
              · exact s5 n g4 g2
        · have hnl := mt hcq.mpr y
          have hge := not_lt.mp hnl
          clear y e hcq
          rw [e']
          refine ⟨(hInv _ _).mpr ⟨⟨h1, h2⟩, by omega, ?_, h5⟩, hR⟩
          intro n g1 g2 g3
          rcases Nat.lt_or_ge n (a p) with g4 | g4
          · exact h4 n g1 g4 g3
          · have g5 : n < a p + (z p + 1 - a p) := by omega
            rcases hscan with ⟨_, s4⟩ | ⟨_, _, s4, _⟩
            · exact (s4 n g4 g5).trans hR
            · exact (s4 n g4 g5).trans hge
      · clear hgi
        rw [e]
        have h3' : g j i ≤ a p + w := h3.trans (Nat.le_add_right _ _)
        refine ⟨(hInv _ _).mpr ⟨⟨h1, h2⟩, h3', ?_, h5⟩, hR⟩
        intro n g1 g2 g3
        rcases Nat.lt_or_ge n (a p) with g4 | g4
        · exact h4 n g1 g4 g3
        · have hh : a p ≤ hi := le_trans g4 g3
          have hnz : n ≤ z p := by
            clear k1 e hcmp hE hscan
            omega
          have hTn : t n ≤ T p :=
            mem_upperBounds.mp (hT p hh).2 (t n)
              (Set.mem_image_of_mem t (Set.mem_Icc.mpr ⟨g4, hnz⟩))
          have htop := Mertens.top_of_piece t (a p) (z p) n (T p) ha1 g4 hnz hTn
          have hnl := mt (hcmp hh).mpr (fun h => k1 ⟨hh, Or.inl h⟩)
          have hle := not_lt.mp hnl
          exact (htop.trans hle).trans hR
  have outer : ∀ j : ℕ, Inv (b j) (lo + j * v * w) := by
    intro j
    induction j with
    | zero =>
      rw [hb₀, hInv]
      refine ⟨⟨le_rfl, hlh⟩, Nat.le_add_right _ _, ?_, ?_⟩
      · intro n h1 h2 _
        rw [Nat.zero_mul, Nat.zero_mul] at h2
        exact absurd h2 (by omega)
      · intro n h1 h2
        exact absurd h2 (by omega)
    | succ j ih =>
      have h := (inner j ih v).1
      have e : (j + 1) * v = j * v + v := by ring
      rw [hb j, e]
      exact h
  have hk := outer ((hi - lo) / (w * v) + 1)
  rw [← hm] at hk
  have e : ∀ X : ℕ, X * v * w = X * (w * v) := by
    intro X
    ring
  rw [e, hInv] at hk
  have hwv : 0 < w * v := Nat.mul_pos hw hv
  have hlt : hi - lo < ((hi - lo) / (w * v) + 1) * (w * v) :=
    (Nat.div_lt_iff_lt_mul hwv).mp (Nat.lt_succ_self _)
  obtain ⟨k1, _, k3, k4⟩ := hk
  exact ⟨k1, fun n g1 g2 => k3 n g1 (by omega) g2, k4⟩

/-- The total before the walk and the scores from `lo` on add up to M(n). -/
theorem Mertens.place (lo n : ℕ) (hlo : 1 ≤ lo) (hn : lo ≤ n + 1) :
    ∑ i ∈ Finset.Icc 1 (lo - 1), ArithmeticFunction.moebius i +
      ∑ i ∈ Finset.Icc lo n, ArithmeticFunction.moebius i =
      ∑ i ∈ Finset.Icc 1 n, ArithmeticFunction.moebius i := by
  have hd : Disjoint (Finset.Icc 1 (lo - 1)) (Finset.Icc lo n) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have h1' := Finset.mem_Icc.mp h1
    have h2' := Finset.mem_Icc.mp h2
    omega
  have hu : Finset.Icc 1 n = Finset.Icc 1 (lo - 1) ∪ Finset.Icc lo n := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc]
    constructor
    · intro h
      omega
    · intro h
      omega
  rw [hu, Finset.sum_union hd]

/-- The weights of the quotients `a` to `e` add up to `y / a - y / (e + 1)`, where a difference below 0
counts as 0. So Rust can count them with one subtraction. -/
theorem Mertens.weights (y a e : ℕ) (ha : 1 ≤ a) :
    ∑ q ∈ Finset.Icc a e, ((y / q - y / (q + 1) : ℕ) : ℤ) = ((y / a - y / (e + 1) : ℕ) : ℤ) := by
  have hanti : ∀ m n : ℕ, 1 ≤ m → m ≤ n → y / n ≤ y / m :=
    fun m n hm hmn => Nat.div_le_div_left hmn hm
  have key : ∀ p q r : ℕ, q ≤ p → r ≤ q → p - q + (q - r) = p - r := by
    intro p q r h1 h2
    omega
  induction e with
  | zero =>
    have h1 : y / a ≤ y / (0 + 1) := hanti (0 + 1) a (by omega) (by omega)
    have h2 : y / a - y / (0 + 1) = 0 := Nat.sub_eq_zero_of_le h1
    have h0 : ¬ a ≤ 0 := by omega
    have h3 : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty h0
    rw [h3, h2, Finset.sum_empty, Nat.cast_zero]
  | succ e ih =>
    by_cases h : a ≤ e + 1
    · have h1 : y / (e + 1) ≤ y / a := hanti a (e + 1) ha h
      have h2 : y / (e + 1 + 1) ≤ y / (e + 1) :=
        hanti (e + 1) (e + 1 + 1) (by omega) (by omega)
      rw [Finset.sum_Icc_succ_top h, ih, ← Nat.cast_add, key _ _ _ h1 h2]
    · have h1 : y / a ≤ y / (e + 1 + 1) := hanti (e + 1 + 1) a (by omega) (by omega)
      have h2 : y / a - y / (e + 1 + 1) = 0 := Nat.sub_eq_zero_of_le h1
      have h3 : Finset.Icc a (e + 1) = ∅ := Finset.Icc_eq_empty h
      rw [h3, h2, Finset.sum_empty, Nat.cast_zero]

/-- For one `i`: the quotients `x / i / k` from `a` to `z` belong to the `k` from `x / (z + 1) / i + 1` to
`x / a / i`. -/
theorem Mertens.pairs_of_piece (x i a z : ℕ) (ha : 1 ≤ a) (F : ℕ → ℤ) :
    ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => a ≤ x / i / k ∧ x / i / k ≤ z), F (x / i / k) =
      ∑ k ∈ Finset.Icc (x / (z + 1) / i + 1) (x / a / i), F (x / (i * k)) := by
  have hd : ∀ c : ℕ, x / c / i = x / i / c := by
    intro c
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have ha' : 0 < a := ha
  have hz' : 0 < z + 1 := Nat.succ_pos z
  rw [hd (z + 1), hd a]
  refine Finset.sum_congr ?_ ?_
  · ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3, h4⟩
      have hk : 0 < k := h1
      have h5 : x / i < (z + 1) * k :=
        (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_of_le h4)
      have h6 : a * k ≤ x / i := (Nat.le_div_iff_mul_le hk).mp h3
      have h5' : x / i < k * (z + 1) := lt_of_lt_of_le h5 (Nat.mul_comm (z + 1) k).le
      have h6' : k * a ≤ x / i := (Nat.mul_comm k a).le.trans h6
      have h7 : x / i / (z + 1) < k := (Nat.div_lt_iff_lt_mul hz').mpr h5'
      exact ⟨Nat.succ_le_of_lt h7, (Nat.le_div_iff_mul_le ha').mpr h6'⟩
    · rintro ⟨h1, h2⟩
      have hk : 0 < k := Nat.lt_of_lt_of_le (Nat.succ_pos _) h1
      have h7 : x / i / (z + 1) < k := h1
      have h5' : x / i < k * (z + 1) := (Nat.div_lt_iff_lt_mul hz').mp h7
      have h6' : k * a ≤ x / i := (Nat.le_div_iff_mul_le ha').mp h2
      have h5 : x / i < (z + 1) * k := lt_of_lt_of_le h5' (Nat.mul_comm k (z + 1)).le
      have h6 : a * k ≤ x / i := (Nat.mul_comm a k).le.trans h6'
      have h8 : x / i / k < z + 1 := (Nat.div_lt_iff_lt_mul hk).mpr h5
      exact ⟨⟨hk, h2.trans (Nat.div_le_self _ _)⟩,
        (Nat.le_div_iff_mul_le hk).mpr h6, Nat.le_of_lt_succ h8⟩
  · intro k _
    rw [Nat.div_div_eq_div_mul]

/-- The two loops of `by_pairs` in Rust go through every pair once: each `i` up to `r` with its `k`, and
then each `k` from 2 on with its `i` above `r`. -/
theorem Mertens.two_loops (top below L r : ℕ) (hr : r ≤ L) (hL : L ≤ below) (F : ℕ → ℕ → ℤ) :
    ∑ i ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Icc (below / i + 1) (top / i), F i k =
      ∑ i ∈ Finset.Icc 1 r, ∑ k ∈ Finset.Icc (below / i + 1) (top / i), F i k +
        ∑ k ∈ Finset.Icc 2 (top / (r + 1)),
          ∑ i ∈ Finset.Icc (max (below / k + 1) (r + 1)) (min (top / k) L), F i k := by
  have hu : Finset.Icc 1 L = Finset.Icc 1 r ∪ Finset.Icc (r + 1) L := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc]
    constructor
    · intro h
      omega
    · intro h
      omega
  have hd : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) L) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have h1' := Finset.mem_Icc.mp h1
    have h2' := Finset.mem_Icc.mp h2
    omega
  rw [hu, Finset.sum_union hd, add_right_inj]
  apply Finset.sum_comm'
  intro i k
  simp only [Finset.mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hi : 0 < i := Nat.lt_of_lt_of_le (Nat.succ_pos r) h1
    have hb : 1 ≤ below / i := Nat.div_pos (h2.trans hL) hi
    have hk : 2 ≤ k := le_trans (Nat.succ_le_succ hb) h3
    have hk' : 0 < k := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hk
    have h5 : k * i ≤ top := (Nat.le_div_iff_mul_le hi).mp h4
    have h6 : below < k * i := (Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_of_succ_le h3)
    have h7 : i * k ≤ top := (Nat.mul_comm i k).le.trans h5
    have h8 : below < i * k := lt_of_lt_of_le h6 (Nat.mul_comm k i).le
    exact ⟨⟨⟨Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hk').mpr h8), h1⟩,
      (Nat.le_div_iff_mul_le hk').mpr h7, h2⟩, hk,
      h4.trans (Nat.div_le_div_left h1 (Nat.succ_pos r))⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
    have hi : 0 < i := Nat.lt_of_lt_of_le (Nat.succ_pos r) h2
    have hk' : 0 < k := Nat.lt_of_lt_of_le (Nat.succ_pos 1) h5
    have h7 : i * k ≤ top := (Nat.le_div_iff_mul_le hk').mp h3
    have h8 : below < i * k := (Nat.div_lt_iff_lt_mul hk').mp (Nat.lt_of_succ_le h1)
    have h9 : k * i ≤ top := (Nat.mul_comm k i).le.trans h7
    have h10 : below < k * i := lt_of_lt_of_le h8 (Nat.mul_comm i k).le
    exact ⟨⟨h2, h4⟩, Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hi).mpr h10),
      (Nat.le_div_iff_mul_le hi).mpr h9⟩

/-- `Mertens.two_loops` needs `r ≤ L`: otherwise the first loop takes an `i` that is not asked for. -/
theorem Mertens.two_loops_beyond :
    ∑ i ∈ Finset.Icc 1 1, ∑ _k ∈ Finset.Icc (1 / i + 1) (2 / i), (1 : ℤ) ≠
      ∑ i ∈ Finset.Icc 1 2, ∑ _k ∈ Finset.Icc (1 / i + 1) (2 / i), (1 : ℤ) +
        ∑ k ∈ Finset.Icc 2 (2 / (2 + 1)),
          ∑ _i ∈ Finset.Icc (max (1 / k + 1) (2 + 1)) (min (2 / k) 1), (1 : ℤ) := by
  have e : ∀ i : ℕ, ∑ _k ∈ Finset.Icc (1 / i + 1) (2 / i), (1 : ℤ) =
      ((2 / i + 1 - (1 / i + 1) : ℕ) : ℤ) := by
    intro i
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have e1 : ∑ _k ∈ Finset.Icc (1 / 1 + 1) (2 / 1), (1 : ℤ) = 1 := by
    rw [e 1]
    norm_num
  have h1 : Finset.Icc (1 : ℕ) 1 = {1} := Finset.Icc_self 1
  have h2 : Finset.Icc (2 : ℕ) (2 / (2 + 1)) = ∅ :=
    Finset.Icc_eq_empty (by norm_num)
  have h3 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hne : (1 : ℕ) ≠ 2 := by decide
  rw [h2, Finset.sum_empty, add_zero, h3, Finset.sum_pair hne, h1, Finset.sum_singleton, e1,
    Finset.sum_singleton]
  norm_num

/-- `Mertens.two_loops` needs `L ≤ below`: otherwise a pair with `k = 1` is missed. -/
theorem Mertens.two_loops_one :
    ∑ i ∈ Finset.Icc 1 1, ∑ _k ∈ Finset.Icc (0 / i + 1) (1 / i), (1 : ℤ) ≠
      ∑ i ∈ Finset.Icc 1 0, ∑ _k ∈ Finset.Icc (0 / i + 1) (1 / i), (1 : ℤ) +
        ∑ k ∈ Finset.Icc 2 (1 / (0 + 1)),
          ∑ _i ∈ Finset.Icc (max (0 / k + 1) (0 + 1)) (min (1 / k) 1), (1 : ℤ) := by
  have e : ∀ i : ℕ, ∑ _k ∈ Finset.Icc (0 / i + 1) (1 / i), (1 : ℤ) =
      ((1 / i + 1 - (0 / i + 1) : ℕ) : ℤ) := by
    intro i
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have e1 : ∑ _k ∈ Finset.Icc (0 / 1 + 1) (1 / 1), (1 : ℤ) = 1 := by
    rw [e 1]
    norm_num
  have h1 : Finset.Icc (1 : ℕ) 1 = {1} := Finset.Icc_self 1
  have h2 : Finset.Icc (2 : ℕ) (1 / (0 + 1)) = ∅ :=
    Finset.Icc_eq_empty (by norm_num)
  have h3 : Finset.Icc (1 : ℕ) 0 = ∅ :=
    Finset.Icc_eq_empty (by norm_num)
  rw [h2, Finset.sum_empty, add_zero, h3, Finset.sum_empty, h1, Finset.sum_singleton, e1]
  exact one_ne_zero

/-- Splitting the `i` over `T` tasks, each with every `T`-th one, leaves the sum as it is. -/
theorem Mertens.tasks (T L : ℕ) (hT : 1 ≤ T) (F : ℕ → ℤ) :
    ∑ t ∈ Finset.range T, ∑ i ∈ (Finset.Icc 1 L).filter (fun i => (i - 1) % T = t), F i =
      ∑ i ∈ Finset.Icc 1 L, F i := by
  have hT' : 0 < T := hT
  have hmaps : ∀ i ∈ Finset.Icc 1 L, (i - 1) % T ∈ Finset.range T := by
    intro i _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hT')
  exact Finset.sum_fiberwise_of_maps_to (g := fun i => (i - 1) % T) hmaps F

/-- Every `q` from 1 to `u` lies in exactly one piece. -/
theorem Mertens.each_once (u w q : ℕ) (hw : 1 ≤ w) (h1 : 1 ≤ q) (hq : q ≤ u) :
    ((Finset.range ((u - 1) / w + 1)).filter fun j =>
      1 + j * w ≤ q ∧ q ≤ min (1 + j * w + w - 1) u).card = 1 := by
  have hw' : 0 < w := hw
  rw [Finset.card_eq_one]
  refine ⟨(q - 1) / w, ?_⟩
  have e1 : (q - 1) / w * w ≤ q - 1 := Nat.div_mul_le_self _ _
  have e2 : q - 1 < ((q - 1) / w + 1) * w :=
    (Nat.div_lt_iff_lt_mul hw').mp (Nat.lt_succ_self _)
  rw [Nat.add_mul, Nat.one_mul] at e2
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, le_min_iff]
  constructor
  · rintro ⟨_, h2, h3, _⟩
    have a : j ≤ (q - 1) / w := (Nat.le_div_iff_mul_le hw').mpr (by omega)
    have b : (q - 1) / w < j + 1 :=
      (Nat.div_lt_iff_lt_mul hw').mpr (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)
    exact Nat.le_antisymm a (Nat.le_of_lt_succ b)
  · intro h
    subst h
    have e3 : (q - 1) / w ≤ (u - 1) / w := Nat.div_le_div_right (by omega)
    exact ⟨Nat.lt_succ_of_le e3, by omega, by omega, hq⟩

/-- The start of piece `j`, added up from the pieces before it, is the sum of the scores before the piece.
-/
theorem Mertens.before (u w : ℕ) (hw : 1 ≤ w) (s : ℕ → ℤ) (B : ℕ → ℤ) (hB₀ : B 0 = 0)
    (hB : ∀ j, B (j + 1) = B j + ∑ n ∈ Finset.Icc (1 + j * w) (min (1 + j * w + w - 1) u), s n) (j : ℕ) :
    B j = ∑ n ∈ Finset.Icc 1 (min (j * w) u), s n := by
  induction j with
  | zero =>
    have h : Finset.Icc 1 (min (0 * w) u) = ∅ := by
      apply Finset.Icc_eq_empty
      rw [Nat.zero_mul]
      omega
    rw [hB₀, h, Finset.sum_empty]
  | succ j ih =>
    have e : (j + 1) * w = j * w + w := by ring
    rw [hB j, ih, e]
    generalize j * w = A
    have hu : Finset.Icc 1 (min (A + w) u) =
        Finset.Icc 1 (min A u) ∪ Finset.Icc (1 + A) (min (1 + A + w - 1) u) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Icc]
      constructor
      · intro h
        omega
      · intro h
        omega
    have hd : Disjoint (Finset.Icc 1 (min A u))
        (Finset.Icc (1 + A) (min (1 + A + w - 1) u)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have h1' := Finset.mem_Icc.mp h1
      have h2' := Finset.mem_Icc.mp h2
      omega
    rw [hu, Finset.sum_union hd]

/-- The fast way without a table, as in Rust. The scores `s` must be right up to `u`, where the pieces end,
and up to `x / (u + 1)`, the largest `i`; the program sieves the two parts apart. Piece `j` goes from `a j`
to `z j`, and `t j q` counts from 0 at its start. `I j` is what the piece adds with its own counts, and `A
j` how often its start `B j` is missing. A piece that starts up to the root of `x` goes through every `i`; a
later one goes through the pairs `(i, k)` in two loops, split at any `r j`. Joined as `I j + B j * A j`, the
pieces give M(x), for every `u` below `x`. -/
theorem Mertens.pieces (x u w : ℕ) (hux : u < x) (hw : 1 ≤ w) (s : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ max u (x / (u + 1)) → s n = ArithmeticFunction.moebius n)
    (a z : ℕ → ℕ) (ha : ∀ j, a j = 1 + j * w) (hz : ∀ j, z j = min (a j + w - 1) u)
    (t : ℕ → ℕ → ℤ) (ht : ∀ j q, t j q = ∑ n ∈ Finset.Icc (a j) q, s n)
    (B : ℕ → ℤ) (hB₀ : B 0 = 0) (hB : ∀ j, B (j + 1) = B j + t j (z j))
    (r : ℕ → ℕ) (hr : ∀ j, r j ≤ x / (u + 1)) (I A : ℕ → ℤ)
    (hI : ∀ j, a j ≤ Nat.sqrt x → I j = ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
      (∑ k ∈ Finset.Icc (x / i / (z j + 1) + 1) (min (x / i / a j) (Nat.sqrt (x / i))), t j (x / i / k) +
        ∑ q ∈ Finset.Icc (a j) (min (z j) (x / i / (Nat.sqrt (x / i) + 1))),
          ((x / i / q - x / i / (q + 1) : ℕ) : ℤ) * t j q))
    (hA : ∀ j, a j ≤ Nat.sqrt x → A j = ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
      (∑ _k ∈ Finset.Icc (x / i / (z j + 1) + 1) (min (x / i / a j) (Nat.sqrt (x / i))), 1 +
        ((x / i / a j - x / i / (min (z j) (x / i / (Nat.sqrt (x / i) + 1)) + 1) : ℕ) : ℤ)))
    (hI' : ∀ j, Nat.sqrt x < a j → I j =
      ∑ i ∈ Finset.Icc 1 (r j), ∑ k ∈ Finset.Icc (x / (z j + 1) / i + 1) (x / a j / i),
          s i * t j (x / (i * k)) +
        ∑ k ∈ Finset.Icc 2 (x / a j / (r j + 1)),
          ∑ i ∈ Finset.Icc (max (x / (z j + 1) / k + 1) (r j + 1)) (min (x / a j / k) (x / (u + 1))),
            s i * t j (x / (i * k)))
    (hA' : ∀ j, Nat.sqrt x < a j → A j =
      ∑ i ∈ Finset.Icc 1 (r j), ∑ _k ∈ Finset.Icc (x / (z j + 1) / i + 1) (x / a j / i), s i +
        ∑ k ∈ Finset.Icc 2 (x / a j / (r j + 1)),
          ∑ i ∈ Finset.Icc (max (x / (z j + 1) / k + 1) (r j + 1)) (min (x / a j / k) (x / (u + 1))),
            s i) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i -
        ∑ j ∈ Finset.range ((u - 1) / w + 1), (I j + B j * A j) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n := by
  have ha1 : ∀ j, 1 ≤ a j := by
    intro j
    rw [ha j]
    exact Nat.le_add_right _ _
  have hzu : ∀ j, z j ≤ u := by
    intro j
    rw [hz j]
    exact min_le_right _ _
  have hI2 : ∀ j, I j = ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
      ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => a j ≤ x / i / k ∧ x / i / k ≤ z j),
        t j (x / i / k) := by
    intro j
    rcases Nat.lt_or_ge (Nat.sqrt x) (a j) with h | h
    · refine (hI' j h).trans ((Mertens.two_loops (x / a j) (x / (z j + 1)) (x / (u + 1)) (r j)
        (hr j) (Nat.div_le_div_left (Nat.succ_le_succ (hzu j)) (Nat.succ_pos _))
        (fun i k => s i * t j (x / (i * k)))).symm.trans ?_)
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Mertens.pairs_of_piece x i (a j) (z j) (ha1 j) (t j), Finset.mul_sum]
    · rw [hI j h]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Mertens.one_piece (x / i) (a j) (z j) (ha1 j) (t j)]
  have hA2 : ∀ j, A j = ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
      ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => a j ≤ x / i / k ∧ x / i / k ≤ z j),
        (1 : ℤ) := by
    intro j
    rcases Nat.lt_or_ge (Nat.sqrt x) (a j) with h | h
    · refine (hA' j h).trans ((Mertens.two_loops (x / a j) (x / (z j + 1)) (x / (u + 1)) (r j)
        (hr j) (Nat.div_le_div_left (Nat.succ_le_succ (hzu j)) (Nat.succ_pos _))
        (fun i _ => s i)).symm.trans ?_)
      refine Finset.sum_congr rfl ?_
      intro i _
      have h2 : ∑ k ∈ (Finset.Icc 1 (x / i)).filter
          (fun k => a j ≤ x / i / k ∧ x / i / k ≤ z j), (1 : ℤ) =
          ∑ _k ∈ Finset.Icc (x / (z j + 1) / i + 1) (x / a j / i), (1 : ℤ) :=
        Mertens.pairs_of_piece x i (a j) (z j) (ha1 j) (fun _ => (1 : ℤ))
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => (mul_one _).symm)
    · rw [hA j h]
      refine Finset.sum_congr rfl ?_
      intro i _
      have h1 := Mertens.one_piece (x / i) (a j) (z j) (ha1 j) (fun _ => (1 : ℤ))
      have h2 := Mertens.weights (x / i) (a j)
        (min (z j) (x / i / (Nat.sqrt (x / i) + 1))) (ha1 j)
      simp only [mul_one] at h1
      rw [h2] at h1
      rw [h1]
  have hBt : ∀ j, B (j + 1) =
      B j + ∑ n ∈ Finset.Icc (1 + j * w) (min (1 + j * w + w - 1) u), s n := by
    intro j
    rw [hB j, ht, hz, ha]
  have hT : ∀ j q, a j ≤ q → q ≤ z j → ∑ n ∈ Finset.Icc 1 q, s n = B j + t j q := by
    intro j q h1 h2
    have hu1 := hzu j
    have ha1' := ha1 j
    have h3 : min (j * w) u = a j - 1 := by
      rw [ha j] at h1 ⊢
      omega
    have hu : Finset.Icc 1 q = Finset.Icc 1 (a j - 1) ∪ Finset.Icc (a j) q := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Icc]
      constructor
      · intro h
        omega
      · intro h
        omega
    have hd : Disjoint (Finset.Icc 1 (a j - 1)) (Finset.Icc (a j) q) := by
      rw [Finset.disjoint_left]
      intro i g1 g2
      have g1' := Finset.mem_Icc.mp g1
      have g2' := Finset.mem_Icc.mp g2
      omega
    rw [Mertens.before u w hw s B hB₀ hBt j, h3, ht j q, hu, Finset.sum_union hd]
  have hj : ∀ j, I j + B j * A j = ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
      ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => a j ≤ x / i / k ∧ x / i / k ≤ z j),
        ∑ n ∈ Finset.Icc 1 (x / i / k), s n := by
    intro j
    rw [hI2 j, hA2 j, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    have e : ∑ k ∈ (Finset.Icc 1 (x / i)).filter
          (fun k => a j ≤ x / i / k ∧ x / i / k ≤ z j), ∑ n ∈ Finset.Icc 1 (x / i / k), s n =
        B j * ∑ k ∈ (Finset.Icc 1 (x / i)).filter
          (fun k => a j ≤ x / i / k ∧ x / i / k ≤ z j), (1 : ℤ) +
        ∑ k ∈ (Finset.Icc 1 (x / i)).filter
          (fun k => a j ≤ x / i / k ∧ x / i / k ≤ z j), t j (x / i / k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      rw [hT j (x / i / k) hk'.1 hk'.2, mul_one]
    rw [e]
    ring
  have hjoin : ∀ (y : ℕ) (G : ℕ → ℤ), ∑ j ∈ Finset.range ((u - 1) / w + 1),
      ∑ k ∈ (Finset.Icc 1 y).filter (fun k => a j ≤ y / k ∧ y / k ≤ z j), G (y / k) =
      ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ u), G (y / k) := by
    intro y G
    have e1 : ∀ j ∈ Finset.range ((u - 1) / w + 1),
        ∑ k ∈ (Finset.Icc 1 y).filter (fun k => a j ≤ y / k ∧ y / k ≤ z j), G (y / k) =
        ∑ k ∈ Finset.Icc 1 y, if a j ≤ y / k ∧ y / k ≤ z j then G (y / k) else 0 :=
      fun j _ => Finset.sum_filter _ _
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hq1 : 1 ≤ y / k := Nat.div_pos hk'.2 hk'.1
    have e2 : ∑ j ∈ Finset.range ((u - 1) / w + 1),
        (if a j ≤ y / k ∧ y / k ≤ z j then G (y / k) else 0) =
        ∑ j ∈ (Finset.range ((u - 1) / w + 1)).filter
          (fun j => a j ≤ y / k ∧ y / k ≤ z j), G (y / k) :=
      (Finset.sum_filter _ _).symm
    rw [e2, Finset.sum_const, nsmul_eq_mul]
    split_ifs with h
    · have hc := Mertens.each_once u w (y / k) hw hq1 h
      have hset : (Finset.range ((u - 1) / w + 1)).filter
          (fun j => a j ≤ y / k ∧ y / k ≤ z j) =
          (Finset.range ((u - 1) / w + 1)).filter
          (fun j => 1 + j * w ≤ y / k ∧ y / k ≤ min (1 + j * w + w - 1) u) := by
        refine Finset.filter_congr ?_
        intro j _
        simp only [hz, ha]
      rw [hset, hc, Nat.cast_one, one_mul]
    · have hset : (Finset.range ((u - 1) / w + 1)).filter
          (fun j => a j ≤ y / k ∧ y / k ≤ z j) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr ?_
        intro j _ hh
        exact h (hh.2.trans (hzu j))
      rw [hset, Finset.card_empty, Nat.cast_zero, zero_mul]
  have hsum : ∑ j ∈ Finset.range ((u - 1) / w + 1), (I j + B j * A j) =
      ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
        ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => x / i / k ≤ u),
          ∑ n ∈ Finset.Icc 1 (x / i / k), s n := by
    refine (Finset.sum_congr rfl (fun j _ => hj j)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.mul_sum]
    exact congrArg (fun v : ℤ => s i * v)
      (hjoin (x / i) (fun q => ∑ n ∈ Finset.Icc 1 q, s n))
  rw [hsum, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (Mertens.cut x u hux)
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Finset.mem_Icc.mp hi
  have hsi := hs i hi'.1 (hi'.2.trans (le_max_right _ _))
  have e : ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => x / i / k ≤ u),
        ∑ n ∈ Finset.Icc 1 (x / i / k), s n =
      ∑ k ∈ (Finset.Icc 1 (x / i)).filter (fun k => x / i / k ≤ u),
        ∑ n ∈ Finset.Icc 1 (x / i / k), ArithmeticFunction.moebius n := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk' : x / i / k ≤ u := (Finset.mem_filter.mp hk).2
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    exact hs n hn'.1 ((hn'.2.trans hk').trans (le_max_left _ _))
  rw [e, hsi]
  ring

/-- The whole Python program for `x` from 2 on: the limit `u` from the corrected cube root of `x * x`, the
sieve up to `u`, the running totals and the sum of the `S`. The result is M(x). -/
theorem Mertens.python (x root : ℕ) (hx : 2 ≤ x) (v : ℝ) (hv : v ^ 3 = ((x * x : ℕ) : ℝ))
    (hroot : |(root : ℝ) - v| < 1) (u : ℕ) (hu : u = root - if x * x < root ^ 3 then 1 else 0)
    (c : ℕ → ℕ → Bool) (s : ℕ → ℕ → ℤ)
    (hc₀ : ∀ n, c 0 n = false) (hs₀ : ∀ n, s 0 n = if n = 0 then 0 else 1)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt u ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n)
    (hs : ∀ j n, s (j + 1) n = if c j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ Nat.sqrt u ∧ (j + 2) * (j + 2) ∣ n then 0 else -s j n) else s j n)
    (T S : ℕ → ℤ) (hT : ∀ q, q ≤ u → T q = ∑ n ∈ Finset.Icc 1 q, s (u - 1) n)
    (hS : ∀ y, S y = 1 - ∑ k ∈ Finset.Icc (y / (u + 1) + 1) (Nat.sqrt y), T (y / k)
      - ∑ q ∈ Finset.Icc 1 (y / (Nat.sqrt y + 1)), ((y / q - y / (q + 1) : ℕ) : ℤ) * T q) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s (u - 1) i * S (x / i) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n := by
  have h := Mertens.icbrt (x * x) root v hv hroot
  obtain ⟨h1, h2⟩ := h
  have h1' : u ^ 3 ≤ x ^ 2 := by
    rw [hu, pow_two x]
    exact h1
  have h2' : x ^ 2 < (u + 1) ^ 3 := by
    rw [hu, pow_two x]
    exact h2
  have h5 := Mertens.sieve_limit x u hx h1' h2'
  exact Mertens.fast x u h5.1 h5.2 (s (u - 1)) T S
    (fun n _ hn => Mertens.sieve u c s hc₀ hs₀ hc hs n hn) hT hS

/-- The places of the walker after 1 to 10 steps, as in the README. So M(10) = -1. -/
theorem Mertens.first_ten :
    (List.range' 1 10).map (fun x => ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n) =
      [1, 0, -1, -1, -2, -1, -2, -2, -2, -1] := by
  have h1 : ArithmeticFunction.moebius 1 = 1 := by simp
  have h2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have h3 : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have h4 : ArithmeticFunction.moebius 4 = 0 :=
    (Mertens.score 4 (by norm_num)).1 ⟨2, Nat.prime_two, by norm_num⟩
  have h5 : ArithmeticFunction.moebius 5 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by norm_num)
  have e2 : ((-1 : ℤ) * -1) = 1 := by norm_num
  have h6 : ArithmeticFunction.moebius 6 = 1 := by
    have hco : Nat.Coprime 2 3 :=
      (Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hco
    rw [h2, h3, e2] at h
    exact h
  have h7 : ArithmeticFunction.moebius 7 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by norm_num)
  have h8 : ArithmeticFunction.moebius 8 = 0 :=
    (Mertens.score 8 (by norm_num)).1 ⟨2, Nat.prime_two, by norm_num⟩
  have h9 : ArithmeticFunction.moebius 9 = 0 :=
    (Mertens.score 9 (by norm_num)).1 ⟨3, Nat.prime_three, by norm_num⟩
  have h10 : ArithmeticFunction.moebius 10 = 1 := by
    have hp5 : Nat.Prime 5 := by norm_num
    have hco : Nat.Coprime 2 5 :=
      (Nat.coprime_primes Nat.prime_two hp5).mpr (by decide)
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hco
    rw [h2, h5, e2] at h
    exact h
  have step : ∀ (n m : ℕ) (a b c : ℤ), m = n + 1 →
      ∑ i ∈ Finset.Icc 1 n, ArithmeticFunction.moebius i = a →
      ArithmeticFunction.moebius m = b → a + b = c →
      ∑ i ∈ Finset.Icc 1 m, ArithmeticFunction.moebius i = c := by
    intro n m a b c hm g1 g2 hc
    subst hm
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), g1, g2, hc]
  have s1 : ∑ i ∈ Finset.Icc 1 1, ArithmeticFunction.moebius i = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton, h1]
  have s2 : ∑ i ∈ Finset.Icc 1 2, ArithmeticFunction.moebius i = 0 :=
    step 1 2 1 (-1) 0 (by norm_num) s1 h2 (by norm_num)
  have s3 : ∑ i ∈ Finset.Icc 1 3, ArithmeticFunction.moebius i = -1 :=
    step 2 3 0 (-1) (-1) (by norm_num) s2 h3 (by norm_num)
  have s4 : ∑ i ∈ Finset.Icc 1 4, ArithmeticFunction.moebius i = -1 :=
    step 3 4 (-1) 0 (-1) (by norm_num) s3 h4 (by norm_num)
  have s5 : ∑ i ∈ Finset.Icc 1 5, ArithmeticFunction.moebius i = -2 :=
    step 4 5 (-1) (-1) (-2) (by norm_num) s4 h5 (by norm_num)
  have s6 : ∑ i ∈ Finset.Icc 1 6, ArithmeticFunction.moebius i = -1 :=
    step 5 6 (-2) 1 (-1) (by norm_num) s5 h6 (by norm_num)
  have s7 : ∑ i ∈ Finset.Icc 1 7, ArithmeticFunction.moebius i = -2 :=
    step 6 7 (-1) (-1) (-2) (by norm_num) s6 h7 (by norm_num)
  have s8 : ∑ i ∈ Finset.Icc 1 8, ArithmeticFunction.moebius i = -2 :=
    step 7 8 (-2) 0 (-2) (by norm_num) s7 h8 (by norm_num)
  have s9 : ∑ i ∈ Finset.Icc 1 9, ArithmeticFunction.moebius i = -2 :=
    step 8 9 (-2) 0 (-2) (by norm_num) s8 h9 (by norm_num)
  have s10 : ∑ i ∈ Finset.Icc 1 10, ArithmeticFunction.moebius i = -1 :=
    step 9 10 (-2) 1 (-1) (by norm_num) s9 h10 (by norm_num)
  have e : List.range' 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
  rw [e]
  simp only [List.map_cons, List.map_nil, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

/-- What the README works out by hand: with a sieve up to 9 the short lines for 40, 20, 13 and 10 give -7,
-4, -3 and -1. -/
theorem Mertens.short_lines_for_forty :
    [40, 20, 13, 10].map (fun y => 1 - ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 9),
      ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n) = [-7, -4, -3, -1] := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ, ∀ q, F q =
      ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n :=
    ⟨fun q => ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n, fun _ => rfl⟩
  have un : ∀ f : ℕ → ℤ, (List.range' 1 10).map f =
      [1, 0, -1, -1, -2, -1, -2, -2, -2, -1] →
      f 1 = 1 ∧ f 2 = 0 ∧ f 3 = -1 ∧ f 4 = -1 ∧ f 5 = -2 ∧ f 6 = -1 ∧ f 7 = -2 ∧
        f 8 = -2 ∧ f 9 = -2 ∧ f 10 = -1 := by
    intro f h
    have e : List.range' 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
    rw [e] at h
    simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using h
  have hF' : F = fun q => ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n := funext hF
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := un F (by
    rw [hF']
    exact Mertens.first_ten)
  have top : ∀ (G : ℕ → ℤ) (a b c : ℕ), c = b + 1 → a ≤ c →
      ∑ k ∈ Finset.Icc a c, G k = ∑ k ∈ Finset.Icc a b, G k + G c := by
    intro G a b c h1 h2
    subst h1
    exact Finset.sum_Icc_succ_top h2 G
  have g2 : ∀ (G : ℕ → ℤ) (a b : ℕ), b = a + 1 →
      ∑ k ∈ Finset.Icc a b, G k = G a + G b := by
    intro G a b h
    rw [top G a a b h (by omega), Finset.Icc_self, Finset.sum_singleton]
  have f2 : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 2, G k = G 1 + G 2 :=
    fun G => g2 G 1 2 rfl
  have f3 : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 3, G k = G 1 + G 2 + G 3 := by
    intro G
    rw [top G 1 2 3 rfl (by norm_num), f2 G]
  have f4 : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 4, G k = G 1 + G 2 + G 3 + G 4 := by
    intro G
    rw [top G 1 3 4 rfl (by norm_num), f3 G]
  have f5 : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 5, G k = G 1 + G 2 + G 3 + G 4 + G 5 := by
    intro G
    rw [top G 1 4 5 rfl (by norm_num), f4 G]
  have key : ∀ y r b e : ℕ, y < 110 → Nat.sqrt y = r → y / (9 + 1) + 1 = b →
      y / (r + 1) = e →
      1 - ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 9),
        ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n =
      1 - (∑ k ∈ Finset.Icc b r, F (y / k) +
        ∑ q ∈ Finset.Icc 1 e, ((y / q - y / (q + 1) : ℕ) : ℤ) * F q) := by
    intro y r b e hy hr hb he
    subst hr
    subst hb
    subst he
    have h := Mertens.small_terms y 9 (by omega) F
    have e1 : ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 9), F (y / k) =
        ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 9),
          ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n :=
      Finset.sum_congr rfl (fun k _ => hF (y / k))
    exact congrArg (fun v : ℤ => 1 - v) (e1.symm.trans h)
  have q40 : Nat.sqrt 40 = 6 :=
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have q20 : Nat.sqrt 20 = 4 :=
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have q13 : Nat.sqrt 13 = 3 :=
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have q10 : Nat.sqrt 10 = 3 :=
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have s40 := (key 40 6 5 5 (by norm_num) q40 (by norm_num) (by norm_num)).trans
    (show _ = (-7 : ℤ) by
      rw [g2 _ 5 6 rfl, f5]
      norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10])
  have s20 := (key 20 4 3 4 (by norm_num) q20 (by norm_num) (by norm_num)).trans
    (show _ = (-4 : ℤ) by
      rw [g2 _ 3 4 rfl, f4]
      norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10])
  have s13 := (key 13 3 2 3 (by norm_num) q13 (by norm_num) (by norm_num)).trans
    (show _ = (-3 : ℤ) by
      rw [g2 _ 2 3 rfl, f3]
      norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10])
  have s10 := (key 10 3 2 2 (by norm_num) q10 (by norm_num) (by norm_num)).trans
    (show _ = (-1 : ℤ) by
      rw [g2 _ 2 3 rfl, f2]
      norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10])
  have fin : ∀ f : ℕ → ℤ, f 40 = -7 → f 20 = -4 → f 13 = -3 → f 10 = -1 →
      [40, 20, 13, 10].map f = [-7, -4, -3, -1] := by
    intro f h1 h2 h3 h4
    simp only [List.map_cons, List.map_nil, h1, h2, h3, h4]
  exact fin _ s40 s20 s13 s10

/-- M(40) = 0, as the README finds by hand. -/
theorem Mertens.forty : ∑ n ∈ Finset.Icc 1 40, ArithmeticFunction.moebius n = 0 := by
  have m1 : ArithmeticFunction.moebius 1 = 1 := by simp
  have m2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have m3 : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have m4 : ArithmeticFunction.moebius 4 = 0 :=
    (Mertens.score 4 (by norm_num)).1 ⟨2, Nat.prime_two, by norm_num⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℤ, ∀ y, G y =
      1 - ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 9),
        ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n :=
    ⟨fun y => 1 - ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 9),
        ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n, fun _ => rfl⟩
  have hG' : G = fun y => 1 - ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 9),
        ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n := funext hG
  have un : ∀ f : ℕ → ℤ, [40, 20, 13, 10].map f = [-7, -4, -3, -1] →
      f 40 = -7 ∧ f 20 = -4 ∧ f 13 = -3 ∧ f 10 = -1 := by
    intro f h
    simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using h
  obtain ⟨g1, g2, g3, g4⟩ := un G (by
    rw [hG']
    exact Mertens.short_lines_for_forty)
  have hc : ∑ i ∈ Finset.Icc 1 (40 / (9 + 1)), ArithmeticFunction.moebius i * G (40 / i) =
      ∑ n ∈ Finset.Icc 1 40, ArithmeticFunction.moebius n := by
    refine Eq.trans ?_ (Mertens.cut 40 9 (by norm_num))
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hG (40 / i)]
  have top : ∀ (F : ℕ → ℤ) (b c : ℕ), c = b + 1 → 1 ≤ c →
      ∑ k ∈ Finset.Icc 1 c, F k = ∑ k ∈ Finset.Icc 1 b, F k + F c := by
    intro F b c h1 h2
    subst h1
    exact Finset.sum_Icc_succ_top h2 F
  have f4 : ∀ F : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 4, F k = F 1 + F 2 + F 3 + F 4 := by
    intro F
    rw [top F 3 4 rfl (by norm_num), top F 2 3 rfl (by norm_num),
      top F 1 2 rfl (by norm_num), Finset.Icc_self, Finset.sum_singleton]
  have d1 : (40 / 1 : ℕ) = 40 := by norm_num
  have d2 : (40 / 2 : ℕ) = 20 := by norm_num
  have d3 : (40 / 3 : ℕ) = 13 := by norm_num
  have d4 : (40 / 4 : ℕ) = 10 := by norm_num
  have fin : ∀ a b c d p q r s : ℤ, a = 1 → b = -1 → c = -1 → d = 0 →
      p = -7 → q = -4 → r = -3 → s = -1 → a * p + b * q + c * r + d * s = 0 := by
    intro a b c d p q r s h1 h2 h3 h4 h5 h6 h7 h8
    subst h1 h2 h3 h4 h5 h6 h7 h8
    norm_num
  have hs : ∑ i ∈ Finset.Icc 1 4, ArithmeticFunction.moebius i * G (40 / i) = 0 := by
    refine (f4 (fun i => ArithmeticFunction.moebius i * G (40 / i))).trans ?_
    show ArithmeticFunction.moebius 1 * G (40 / 1) + ArithmeticFunction.moebius 2 * G (40 / 2) +
      ArithmeticFunction.moebius 3 * G (40 / 3) + ArithmeticFunction.moebius 4 * G (40 / 4) = 0
    rw [d1, d2, d3, d4]
    exact fin _ _ _ _ _ _ _ _ m1 m2 m3 m4 g1 g2 g3 g4
  have e4 : (40 / (9 + 1) : ℕ) = 4 := by norm_num
  rw [e4] at hc
  exact hc.symm.trans hs

/-- M(100) = 1, as in the README's table. -/
theorem Mertens.hundred : ∑ n ∈ Finset.Icc 1 100, ArithmeticFunction.moebius n = 1 := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ, ∀ q, F q =
      ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n :=
    ⟨fun q => ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℤ, ∀ y, G y =
      1 - ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 10),
        ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n :=
    ⟨fun y => 1 - ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 10),
        ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n, fun _ => rfl⟩
  have un : ∀ f : ℕ → ℤ, (List.range' 1 10).map f =
      [1, 0, -1, -1, -2, -1, -2, -2, -2, -1] →
      f 1 = 1 ∧ f 2 = 0 ∧ f 3 = -1 ∧ f 4 = -1 ∧ f 5 = -2 ∧ f 6 = -1 ∧ f 7 = -2 ∧
        f 8 = -2 ∧ f 9 = -2 ∧ f 10 = -1 := by
    intro f h
    have e : List.range' 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
    rw [e] at h
    simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using h
  have hF' : F = fun q => ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n := funext hF
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := un F (by
    rw [hF']
    exact Mertens.first_ten)
  have top : ∀ (H : ℕ → ℤ) (a b c : ℕ), c = b + 1 → a ≤ c →
      ∑ k ∈ Finset.Icc a c, H k = ∑ k ∈ Finset.Icc a b, H k + H c := by
    intro H a b c h1 h2
    subst h1
    exact Finset.sum_Icc_succ_top h2 H
  have g2 : ∀ (H : ℕ → ℤ) (a b : ℕ), b = a + 1 →
      ∑ k ∈ Finset.Icc a b, H k = H a + H b := by
    intro H a b h
    rw [top H a a b h (by omega), Finset.Icc_self, Finset.sum_singleton]
  have g3 : ∀ (H : ℕ → ℤ) (a b c : ℕ), b = a + 1 → c = b + 1 →
      ∑ k ∈ Finset.Icc a c, H k = H a + H b + H c := by
    intro H a b c h h'
    rw [top H a b c h' (by omega), g2 H a b h]
  have f3 : ∀ H : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 3, H k = H 1 + H 2 + H 3 :=
    fun H => g3 H 1 2 3 rfl rfl
  have f4 : ∀ H : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 4, H k = H 1 + H 2 + H 3 + H 4 := by
    intro H
    rw [top H 1 3 4 rfl (by norm_num), f3 H]
  have f5 : ∀ H : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 5, H k = H 1 + H 2 + H 3 + H 4 + H 5 := by
    intro H
    rw [top H 1 4 5 rfl (by norm_num), f4 H]
  have f6 : ∀ H : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 6, H k =
      H 1 + H 2 + H 3 + H 4 + H 5 + H 6 := by
    intro H
    rw [top H 1 5 6 rfl (by norm_num), f5 H]
  have f7 : ∀ H : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 7, H k =
      H 1 + H 2 + H 3 + H 4 + H 5 + H 6 + H 7 := by
    intro H
    rw [top H 1 6 7 rfl (by norm_num), f6 H]
  have f8 : ∀ H : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 8, H k =
      H 1 + H 2 + H 3 + H 4 + H 5 + H 6 + H 7 + H 8 := by
    intro H
    rw [top H 1 7 8 rfl (by norm_num), f7 H]
  have f9 : ∀ H : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 9, H k =
      H 1 + H 2 + H 3 + H 4 + H 5 + H 6 + H 7 + H 8 + H 9 := by
    intro H
    rw [top H 1 8 9 rfl (by norm_num), f8 H]
  have key : ∀ y r b e : ℕ, y < 132 → Nat.sqrt y = r → y / (10 + 1) + 1 = b →
      y / (r + 1) = e →
      G y = 1 - (∑ k ∈ Finset.Icc b r, F (y / k) +
        ∑ q ∈ Finset.Icc 1 e, ((y / q - y / (q + 1) : ℕ) : ℤ) * F q) := by
    intro y r b e hy hr hb he
    subst hr
    subst hb
    subst he
    have h := Mertens.small_terms y 10 (by omega) F
    have e1 : ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 10), F (y / k) =
        ∑ k ∈ (Finset.Icc 1 y).filter (fun k => y / k ≤ 10),
          ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n :=
      Finset.sum_congr rfl (fun k _ => hF (y / k))
    rw [hG y]
    exact congrArg (fun v : ℤ => 1 - v) (e1.symm.trans h)
  have sq : ∀ y r : ℕ, r * r ≤ y → y < (r + 1) * (r + 1) → Nat.sqrt y = r := by
    intro y r h1 h2
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h2)) (Nat.le_sqrt.mpr h1)
  have q100 : Nat.sqrt 100 = 10 := sq 100 10 (by norm_num) (by norm_num)
  have q50 : Nat.sqrt 50 = 7 := sq 50 7 (by norm_num) (by norm_num)
  have q33 : Nat.sqrt 33 = 5 := sq 33 5 (by norm_num) (by norm_num)
  have q20 : Nat.sqrt 20 = 4 := sq 20 4 (by norm_num) (by norm_num)
  have q16 : Nat.sqrt 16 = 4 := sq 16 4 (by norm_num) (by norm_num)
  have q14 : Nat.sqrt 14 = 3 := sq 14 3 (by norm_num) (by norm_num)
  have s100 : G 100 = -17 := by
    rw [key 100 10 10 9 (by norm_num) q100 (by norm_num) (by norm_num),
      Finset.Icc_self, Finset.sum_singleton, f9]
    norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
  have s50 : G 50 = -8 := by
    rw [key 50 7 5 6 (by norm_num) q50 (by norm_num) (by norm_num),
      g3 _ 5 6 7 rfl rfl, f6]
    norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
  have s33 : G 33 = -6 := by
    rw [key 33 5 4 5 (by norm_num) q33 (by norm_num) (by norm_num),
      g2 _ 4 5 rfl, f5]
    norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
  have s20 : G 20 = -3 := by
    rw [key 20 4 2 4 (by norm_num) q20 (by norm_num) (by norm_num),
      g3 _ 2 3 4 rfl rfl, f4]
    norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
  have s16 : G 16 = -1 := by
    rw [key 16 4 2 3 (by norm_num) q16 (by norm_num) (by norm_num),
      g3 _ 2 3 4 rfl rfl, f3]
    norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
  have s14 : G 14 = -2 := by
    rw [key 14 3 2 3 (by norm_num) q14 (by norm_num) (by norm_num),
      g2 _ 2 3 rfl, f3]
    norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
  have h1 : ArithmeticFunction.moebius 1 = 1 := by simp
  have h2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have h3 : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have h4 : ArithmeticFunction.moebius 4 = 0 :=
    (Mertens.score 4 (by norm_num)).1 ⟨2, Nat.prime_two, by norm_num⟩
  have h5 : ArithmeticFunction.moebius 5 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by norm_num)
  have e2 : ((-1 : ℤ) * -1) = 1 := by norm_num
  have h6 : ArithmeticFunction.moebius 6 = 1 := by
    have hco : Nat.Coprime 2 3 :=
      (Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hco
    rw [h2, h3, e2] at h
    exact h
  have h7 : ArithmeticFunction.moebius 7 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by norm_num)
  have h8 : ArithmeticFunction.moebius 8 = 0 :=
    (Mertens.score 8 (by norm_num)).1 ⟨2, Nat.prime_two, by norm_num⟩
  have h9 : ArithmeticFunction.moebius 9 = 0 :=
    (Mertens.score 9 (by norm_num)).1 ⟨3, Nat.prime_three, by norm_num⟩
  have hc : ∑ i ∈ Finset.Icc 1 (100 / (10 + 1)), ArithmeticFunction.moebius i * G (100 / i) =
      ∑ n ∈ Finset.Icc 1 100, ArithmeticFunction.moebius n := by
    refine Eq.trans ?_ (Mertens.cut 100 10 (by norm_num))
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hG (100 / i)]
  have d1 : (100 / 1 : ℕ) = 100 := by norm_num
  have d2 : (100 / 2 : ℕ) = 50 := by norm_num
  have d3 : (100 / 3 : ℕ) = 33 := by norm_num
  have d5 : (100 / 5 : ℕ) = 20 := by norm_num
  have d6 : (100 / 6 : ℕ) = 16 := by norm_num
  have d7 : (100 / 7 : ℕ) = 14 := by norm_num
  have fin : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℤ,
      a1 = 1 → a2 = -1 → a3 = -1 → a4 = 0 → a5 = -1 → a6 = 1 → a7 = -1 → a8 = 0 → a9 = 0 →
      b1 = -17 → b2 = -8 → b3 = -6 → b5 = -3 → b6 = -1 → b7 = -2 →
      a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7 + a8 * b8 +
        a9 * b9 = 1 := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9
      k1 k2 k3 k4 k5 k6 k7 k8 k9 l1 l2 l3 l5 l6 l7
    subst k1 k2 k3 k4 k5 k6 k7 k8 k9 l1 l2 l3 l5 l6 l7
    norm_num
  have hs : ∑ i ∈ Finset.Icc 1 9, ArithmeticFunction.moebius i * G (100 / i) = 1 := by
    refine (f9 (fun i => ArithmeticFunction.moebius i * G (100 / i))).trans ?_
    show ArithmeticFunction.moebius 1 * G (100 / 1) + ArithmeticFunction.moebius 2 * G (100 / 2) +
      ArithmeticFunction.moebius 3 * G (100 / 3) + ArithmeticFunction.moebius 4 * G (100 / 4) +
      ArithmeticFunction.moebius 5 * G (100 / 5) + ArithmeticFunction.moebius 6 * G (100 / 6) +
      ArithmeticFunction.moebius 7 * G (100 / 7) + ArithmeticFunction.moebius 8 * G (100 / 8) +
      ArithmeticFunction.moebius 9 * G (100 / 9) = 1
    rw [d1, d2, d3, d5, d6, d7]
    exact fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9
      s100 s50 s33 s20 s16 s14
  have e9 : (100 / (10 + 1) : ℕ) = 9 := by norm_num
  rw [e9] at hc
  exact hc.symm.trans hs

/-- From step 2 to step 10 the walker is nearest to the lower fence at step 5, where he stands at -2, and at
no other step so near. -/
theorem Mertens.first_row :
    (∀ n, 2 ≤ n → n ≤ 10 → n ≠ 5 →
      ((-2 : ℤ) : ℝ) / √(5 : ℕ) < ((∑ i ∈ Finset.Icc 1 n, ArithmeticFunction.moebius i : ℤ) : ℝ) / √n) ∧
    ∑ i ∈ Finset.Icc 1 5, ArithmeticFunction.moebius i = -2 := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ, ∀ q, F q =
      ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n :=
    ⟨fun q => ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n, fun _ => rfl⟩
  have un : ∀ f : ℕ → ℤ, (List.range' 1 10).map f =
      [1, 0, -1, -1, -2, -1, -2, -2, -2, -1] →
      f 1 = 1 ∧ f 2 = 0 ∧ f 3 = -1 ∧ f 4 = -1 ∧ f 5 = -2 ∧ f 6 = -1 ∧ f 7 = -2 ∧
        f 8 = -2 ∧ f 9 = -2 ∧ f 10 = -1 := by
    intro f h
    have e : List.range' 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
    rw [e] at h
    simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using h
  have hF' : F = fun q => ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n := funext hF
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := un F (by
    rw [hF']
    exact Mertens.first_ten)
  refine ⟨?_, (hF 5).symm.trans m5⟩
  intro n h1 h2 h5
  rw [← hF n]
  refine (Mertens.compare n 5 (by omega) (by norm_num) (F n) (-2)).mp ?_
  have h : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  clear hF hF' un
  rcases h with h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [m2, m3, m4, m6, m7, m8, m9, m10] <;> norm_num

/-- `Mertens.fast` needs `u` to be at least the root of `x`: with `x = 12`, whose root is 3, and `u = 2` the
sum is wrong, even with tables that go on beyond `u`. -/
theorem Mertens.fast_below_root :
    Nat.sqrt 12 = 2 + 1 ∧ ∑ i ∈ Finset.Icc 1 (12 / (2 + 1)), ArithmeticFunction.moebius i *
      (1 - ∑ k ∈ Finset.Icc (12 / i / (2 + 1) + 1) (Nat.sqrt (12 / i)),
          ∑ n ∈ Finset.Icc 1 (12 / i / k), ArithmeticFunction.moebius n
        - ∑ q ∈ Finset.Icc 1 (12 / i / (Nat.sqrt (12 / i) + 1)),
          ((12 / i / q - 12 / i / (q + 1) : ℕ) : ℤ) *
            ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n) ≠
      ∑ n ∈ Finset.Icc 1 12, ArithmeticFunction.moebius n := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ, ∀ q, F q =
      ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n :=
    ⟨fun q => ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ y, S y =
      (1 - ∑ k ∈ Finset.Icc (y / (2 + 1) + 1) (Nat.sqrt y),
          ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n
        - ∑ q ∈ Finset.Icc 1 (y / (Nat.sqrt y + 1)),
          ((y / q - y / (q + 1) : ℕ) : ℤ) *
            ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n) :=
    ⟨fun y => (1 - ∑ k ∈ Finset.Icc (y / (2 + 1) + 1) (Nat.sqrt y),
          ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n
        - ∑ q ∈ Finset.Icc 1 (y / (Nat.sqrt y + 1)),
          ((y / q - y / (q + 1) : ℕ) : ℤ) *
            ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n), fun _ => rfl⟩
  have un : ∀ f : ℕ → ℤ, (List.range' 1 10).map f =
      [1, 0, -1, -1, -2, -1, -2, -2, -2, -1] →
      f 1 = 1 ∧ f 2 = 0 ∧ f 3 = -1 ∧ f 4 = -1 ∧ f 5 = -2 ∧ f 6 = -1 ∧ f 7 = -2 ∧
        f 8 = -2 ∧ f 9 = -2 ∧ f 10 = -1 := by
    intro f h
    have e : List.range' 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
    rw [e] at h
    simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using h
  have hF' : F = fun q => ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n := funext hF
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := un F (by
    rw [hF']
    exact Mertens.first_ten)
  have h1 : ArithmeticFunction.moebius 1 = 1 := by simp
  have h2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have h3 : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have h4 : ArithmeticFunction.moebius 4 = 0 :=
    (Mertens.score 4 (by norm_num)).1 ⟨2, Nat.prime_two, by norm_num⟩
  have h11 : ArithmeticFunction.moebius 11 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by norm_num)
  have h12 : ArithmeticFunction.moebius 12 = 0 :=
    (Mertens.score 12 (by norm_num)).1 ⟨2, Nat.prime_two, by norm_num⟩
  have step : ∀ n m : ℕ, m = n + 1 → F m = F n + ArithmeticFunction.moebius m := by
    intro n m h
    subst h
    rw [hF (n + 1), hF n, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  have m11 : F 11 = -2 := by
    have h := step 10 11 rfl
    linarith
  have m12 : F 12 = -2 := by
    have h := step 11 12 rfl
    linarith
  have top : ∀ (G : ℕ → ℤ) (b c : ℕ), c = b + 1 → 1 ≤ c →
      ∑ k ∈ Finset.Icc 1 c, G k = ∑ k ∈ Finset.Icc 1 b, G k + G c := by
    intro G b c g1 g2
    subst g1
    exact Finset.sum_Icc_succ_top g2 G
  have f2 : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 2, G k = G 1 + G 2 := by
    intro G
    rw [top G 1 2 rfl (by norm_num), Finset.Icc_self, Finset.sum_singleton]
  have f3 : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 3, G k = G 1 + G 2 + G 3 := by
    intro G
    rw [top G 2 3 rfl (by norm_num), f2 G]
  have f4 : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 4, G k = G 1 + G 2 + G 3 + G 4 := by
    intro G
    rw [top G 3 4 rfl (by norm_num), f3 G]
  have key : ∀ y r b e : ℕ, Nat.sqrt y = r → y / (2 + 1) + 1 = b → y / (r + 1) = e →
      S y = 1 - ∑ k ∈ Finset.Icc b r, F (y / k) -
        ∑ q ∈ Finset.Icc 1 e, ((y / q - y / (q + 1) : ℕ) : ℤ) * F q := by
    intro y r b e hr hb he
    subst hr
    subst hb
    subst he
    rw [hS y]
    simp only [hF]
  have sq : ∀ y r : ℕ, r * r ≤ y → y < (r + 1) * (r + 1) → Nat.sqrt y = r := by
    intro y r g1 g2
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr g2)) (Nat.le_sqrt.mpr g1)
  have q12 : Nat.sqrt 12 = 3 := sq 12 3 (by norm_num) (by norm_num)
  have q6 : Nat.sqrt 6 = 2 := sq 6 2 (by norm_num) (by norm_num)
  have q4 : Nat.sqrt 4 = 2 := sq 4 2 (by norm_num) (by norm_num)
  have q3 : Nat.sqrt 3 = 1 := sq 3 1 (by norm_num) (by norm_num)
  have s12 : S 12 = -4 := by
    rw [key 12 3 5 3 q12 (by norm_num) (by norm_num),
      Finset.Icc_eq_empty (by norm_num : ¬ (5 : ℕ) ≤ 3), Finset.sum_empty, f3]
    norm_num [m1, m2, m3, m4]
  have s6 : S 6 = -2 := by
    rw [key 6 2 3 2 q6 (by norm_num) (by norm_num),
      Finset.Icc_eq_empty (by norm_num : ¬ (3 : ℕ) ≤ 2), Finset.sum_empty, f2]
    norm_num [m1, m2, m3, m4]
  have s4 : S 4 = -1 := by
    rw [key 4 2 2 1 q4 (by norm_num) (by norm_num),
      Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton]
    norm_num [m1, m2, m3, m4]
  have s3 : S 3 = -1 := by
    rw [key 3 1 2 1 q3 (by norm_num) (by norm_num),
      Finset.Icc_eq_empty (by norm_num : ¬ (2 : ℕ) ≤ 1), Finset.sum_empty,
      Finset.Icc_self, Finset.sum_singleton]
    norm_num [m1, m2, m3, m4]
  refine ⟨q12, ?_⟩
  intro h
  have hc : ∑ i ∈ Finset.Icc 1 (12 / (2 + 1)), ArithmeticFunction.moebius i * S (12 / i) =
      ∑ n ∈ Finset.Icc 1 12, ArithmeticFunction.moebius n := by
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hS (12 / i)]
  have d1 : (12 / 1 : ℕ) = 12 := by norm_num
  have d2 : (12 / 2 : ℕ) = 6 := by norm_num
  have d3 : (12 / 3 : ℕ) = 4 := by norm_num
  have d4 : (12 / 4 : ℕ) = 3 := by norm_num
  have hs : ∑ i ∈ Finset.Icc 1 4, ArithmeticFunction.moebius i * S (12 / i) = -1 := by
    refine (f4 (fun i => ArithmeticFunction.moebius i * S (12 / i))).trans ?_
    show ArithmeticFunction.moebius 1 * S (12 / 1) + ArithmeticFunction.moebius 2 * S (12 / 2) +
      ArithmeticFunction.moebius 3 * S (12 / 3) + ArithmeticFunction.moebius 4 * S (12 / 4) = -1
    rw [d1, d2, d3, d4]
    norm_num [h1, h2, h3, h4, s12, s6, s4, s3]
  have e4 : (12 / (2 + 1) : ℕ) = 4 := by norm_num
  rw [e4] at hc
  have hf : (-1 : ℤ) = -2 := hs.symm.trans (hc.trans ((hF 12).symm.trans m12))
  exact absurd hf (by norm_num)

/-- `Mertens.pieces` needs right scores up to `x / (u + 1)` and not only up to `u`: with `x = 12` and `u =
2` the one piece goes from 1 to 2, and a wrong score of 4 makes the sum wrong. -/
theorem Mertens.pieces_short_table (s t : ℕ → ℤ)
    (hs : ∀ n, s n = if n = 4 then 1 else ArithmeticFunction.moebius n)
    (ht : ∀ q, t q = ∑ n ∈ Finset.Icc 1 q, s n) :
    ∑ i ∈ Finset.Icc 1 (12 / (2 + 1)), s i - ∑ i ∈ Finset.Icc 1 (12 / (2 + 1)), s i *
        (∑ k ∈ Finset.Icc (12 / i / (2 + 1) + 1) (min (12 / i / 1) (Nat.sqrt (12 / i))), t (12 / i / k) +
          ∑ q ∈ Finset.Icc 1 (min 2 (12 / i / (Nat.sqrt (12 / i) + 1))),
            ((12 / i / q - 12 / i / (q + 1) : ℕ) : ℤ) * t q) ≠
      ∑ n ∈ Finset.Icc 1 12, ArithmeticFunction.moebius n := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ, ∀ q, F q =
      ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n :=
    ⟨fun q => ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ y, S y =
      (∑ k ∈ Finset.Icc (y / (2 + 1) + 1) (min (y / 1) (Nat.sqrt y)), t (y / k) +
          ∑ q ∈ Finset.Icc 1 (min 2 (y / (Nat.sqrt y + 1))),
            ((y / q - y / (q + 1) : ℕ) : ℤ) * t q) :=
    ⟨fun y => (∑ k ∈ Finset.Icc (y / (2 + 1) + 1) (min (y / 1) (Nat.sqrt y)), t (y / k) +
          ∑ q ∈ Finset.Icc 1 (min 2 (y / (Nat.sqrt y + 1))),
            ((y / q - y / (q + 1) : ℕ) : ℤ) * t q), fun _ => rfl⟩
  have un : ∀ f : ℕ → ℤ, (List.range' 1 10).map f =
      [1, 0, -1, -1, -2, -1, -2, -2, -2, -1] →
      f 1 = 1 ∧ f 2 = 0 ∧ f 3 = -1 ∧ f 4 = -1 ∧ f 5 = -2 ∧ f 6 = -1 ∧ f 7 = -2 ∧
        f 8 = -2 ∧ f 9 = -2 ∧ f 10 = -1 := by
    intro f h
    have e : List.range' 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
    rw [e] at h
    simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using h
  have hF' : F = fun q => ∑ n ∈ Finset.Icc 1 q, ArithmeticFunction.moebius n := funext hF
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := un F (by
    rw [hF']
    exact Mertens.first_ten)
  have h1 : ArithmeticFunction.moebius 1 = 1 := by simp
  have h2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have h3 : ArithmeticFunction.moebius 3 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have h11 : ArithmeticFunction.moebius 11 = -1 :=
    ArithmeticFunction.moebius_apply_prime (by norm_num)
  have h12 : ArithmeticFunction.moebius 12 = 0 :=
    (Mertens.score 12 (by norm_num)).1 ⟨2, Nat.prime_two, by norm_num⟩
  have step : ∀ n m : ℕ, m = n + 1 → F m = F n + ArithmeticFunction.moebius m := by
    intro n m h
    subst h
    rw [hF (n + 1), hF n, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  have m11 : F 11 = -2 := by
    have h := step 10 11 rfl
    linarith
  have m12 : F 12 = -2 := by
    have h := step 11 12 rfl
    linarith
  have hsn : ∀ n, n ≠ 4 → s n = ArithmeticFunction.moebius n := by
    intro n hn
    rw [hs n]
    simp [hn]
  have v1 : s 1 = 1 := (hsn 1 (by norm_num)).trans h1
  have v2 : s 2 = -1 := (hsn 2 (by norm_num)).trans h2
  have v3 : s 3 = -1 := (hsn 3 (by norm_num)).trans h3
  have v4 : s 4 = 1 := (hs 4).trans (by simp)
  have top : ∀ (G : ℕ → ℤ) (b c : ℕ), c = b + 1 → 1 ≤ c →
      ∑ k ∈ Finset.Icc 1 c, G k = ∑ k ∈ Finset.Icc 1 b, G k + G c := by
    intro G b c g1 g2
    subst g1
    exact Finset.sum_Icc_succ_top g2 G
  have f1 : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 1, G k = G 1 := by
    intro G
    rw [Finset.Icc_self, Finset.sum_singleton]
  have f2 : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 2, G k = G 1 + G 2 := by
    intro G
    rw [top G 1 2 rfl (by norm_num), f1 G]
  have f3 : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 3, G k = G 1 + G 2 + G 3 := by
    intro G
    rw [top G 2 3 rfl (by norm_num), f2 G]
  have f4 : ∀ G : ℕ → ℤ, ∑ k ∈ Finset.Icc 1 4, G k = G 1 + G 2 + G 3 + G 4 := by
    intro G
    rw [top G 3 4 rfl (by norm_num), f3 G]
  have w1 : t 1 = 1 := by
    have h := (ht 1).trans (f1 s)
    linarith
  have w2 : t 2 = 0 := by
    have h := (ht 2).trans (f2 s)
    linarith
  have key : ∀ y r b c e : ℕ, Nat.sqrt y = r → y / (2 + 1) + 1 = b →
      min (y / 1) r = c → min 2 (y / (r + 1)) = e →
      S y = ∑ k ∈ Finset.Icc b c, t (y / k) +
        ∑ q ∈ Finset.Icc 1 e, ((y / q - y / (q + 1) : ℕ) : ℤ) * t q := by
    intro y r b c e hr hb hc he
    subst hr
    subst hb
    subst hc
    subst he
    exact hS y
  have sq : ∀ y r : ℕ, r * r ≤ y → y < (r + 1) * (r + 1) → Nat.sqrt y = r := by
    intro y r g1 g2
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr g2)) (Nat.le_sqrt.mpr g1)
  have q12 : Nat.sqrt 12 = 3 := sq 12 3 (by norm_num) (by norm_num)
  have q6 : Nat.sqrt 6 = 2 := sq 6 2 (by norm_num) (by norm_num)
  have q4 : Nat.sqrt 4 = 2 := sq 4 2 (by norm_num) (by norm_num)
  have q3 : Nat.sqrt 3 = 1 := sq 3 1 (by norm_num) (by norm_num)
  have s12 : S 12 = 6 := by
    rw [key 12 3 5 3 2 q12 (by norm_num) (by omega) (by omega),
      Finset.Icc_eq_empty (by norm_num : ¬ (5 : ℕ) ≤ 3), Finset.sum_empty, f2]
    norm_num [w1, w2]
  have s6 : S 6 = 3 := by
    rw [key 6 2 3 2 2 q6 (by norm_num) (by omega) (by omega),
      Finset.Icc_eq_empty (by norm_num : ¬ (3 : ℕ) ≤ 2), Finset.sum_empty, f2]
    norm_num [w1, w2]
  have s4 : S 4 = 2 := by
    rw [key 4 2 2 2 1 q4 (by norm_num) (by omega) (by omega),
      Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton]
    norm_num [w1, w2]
  have s3 : S 3 = 2 := by
    rw [key 3 1 2 1 1 q3 (by norm_num) (by omega) (by omega),
      Finset.Icc_eq_empty (by norm_num : ¬ (2 : ℕ) ≤ 1), Finset.sum_empty,
      Finset.Icc_self, Finset.sum_singleton]
    norm_num [w1, w2]
  intro h
  have e : ∀ A B C D : ℤ, B = C → A - C = D → A - B = D := by
    intro A B C D g1 g2
    rw [g1]
    exact g2
  have hc : ∑ i ∈ Finset.Icc 1 (12 / (2 + 1)), s i -
      ∑ i ∈ Finset.Icc 1 (12 / (2 + 1)), s i * S (12 / i) =
      ∑ n ∈ Finset.Icc 1 12, ArithmeticFunction.moebius n := by
    refine e _ _ _ _ ?_ h
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hS (12 / i)]
  have d1 : (12 / 1 : ℕ) = 12 := by norm_num
  have d2 : (12 / 2 : ℕ) = 6 := by norm_num
  have d3 : (12 / 3 : ℕ) = 4 := by norm_num
  have d4 : (12 / 4 : ℕ) = 3 := by norm_num
  have hA : ∑ i ∈ Finset.Icc 1 4, s i = 0 := by
    have g := f4 s
    linarith
  have hB : ∑ i ∈ Finset.Icc 1 4, s i * S (12 / i) = 3 := by
    refine (f4 (fun i => s i * S (12 / i))).trans ?_
    show s 1 * S (12 / 1) + s 2 * S (12 / 2) + s 3 * S (12 / 3) + s 4 * S (12 / 4) = 3
    rw [d1, d2, d3, d4]
    norm_num [v1, v2, v3, v4, s12, s6, s4, s3]
  have e4 : (12 / (2 + 1) : ℕ) = 4 := by norm_num
  rw [e4, hA, hB] at hc
  have hf : (0 : ℤ) - 3 = -2 := hc.trans ((hF 12).symm.trans m12)
  exact absurd hf (by norm_num)

/-- `Mertens.fast` needs `u < x`: with `u = x = 1` nothing is added, and M(1) = 1. -/
theorem Mertens.fast_all_sieved (S : ℕ → ℤ) :
    ∑ i ∈ Finset.Icc 1 (1 / (1 + 1)), ArithmeticFunction.moebius i * S (1 / i) ≠
      ∑ n ∈ Finset.Icc 1 1, ArithmeticFunction.moebius n := by
  have h1 : ArithmeticFunction.moebius 1 = 1 := by simp
  have e : Finset.Icc 1 (1 / (1 + 1)) = (∅ : Finset ℕ) :=
    Finset.Icc_eq_empty (by norm_num)
  rw [e, Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton, h1]
  exact zero_ne_one

/-- The pieces need `1 ≤ w`: with pieces of no length the number 1 is in none. -/
theorem Mertens.each_once_zero : ((Finset.range ((1 - 1) / 0 + 1)).filter fun j =>
    1 + j * 0 ≤ 1 ∧ 1 ≤ min (1 + j * 0 + 0 - 1) 1).card = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
  intro j _ h
  have h2 : 1 ≤ 1 + j * 0 + 0 - 1 := le_trans h.2 (min_le_left _ _)
  rw [Nat.mul_zero] at h2
  omega

/-- For all totals there is a run of the walk, so `Mertens.walk` is not an empty statement. -/
theorem Mertens.walk_exists (t : ℕ → ℤ) (lo hi w : ℕ) : ∃ b : ℕ → ℕ, b 0 = lo ∧ ∀ j, b (j + 1) =
      if (∃ n ∈ Finset.Ico (lo + j * w) (min (lo + j * w + w) (hi + 1)), t (b j) < t n) ∨ t (b j) < 0 then
        (List.range' (lo + j * w) (min (lo + j * w + w) (hi + 1) - (lo + j * w))).foldl
          (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j)
      else b j := by
  have rec_ex : ∀ (a : ℕ) (F : ℕ → ℕ → ℕ),
      ∃ f : ℕ → ℕ, f 0 = a ∧ ∀ j, f (j + 1) = F j (f j) := by
    intro a F
    exact ⟨fun j => Nat.rec (motive := fun _ => ℕ) a F j, rfl, fun _ => rfl⟩
  obtain ⟨b, h0, h⟩ := rec_ex lo (fun (j : ℕ) (r : ℕ) =>
      if (∃ n ∈ Finset.Ico (lo + j * w) (min (lo + j * w + w) (hi + 1)), t r < t n) ∨ t r < 0 then
        (List.range' (lo + j * w) (min (lo + j * w + w) (hi + 1) - (lo + j * w))).foldl
          (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) r
      else r)
  exact ⟨b, h0, fun j => h j⟩

/-- `Mertens.walk` needs `1 ≤ lo`: from step 0 the comparison keeps 0 even when step 1 is higher. -/
theorem Mertens.walk_from_zero :
    (List.range' 0 2).foldl (fun m n => if (m : ℤ) * |(m : ℤ)| * n < (n : ℤ) * |(n : ℤ)| * m then n
      else m) 0 = 0 ∧ ((0 : ℤ) : ℝ) / √(0 : ℕ) < ((1 : ℤ) : ℝ) / √(1 : ℕ) := by
  have e : List.range' 0 2 = [0, 1] := rfl
  have h0 : ((0 : ℤ) : ℝ) / √((0 : ℕ) : ℝ) = 0 := by
    rw [Int.cast_zero, zero_div]
  have h1 : ((1 : ℤ) : ℝ) / √((1 : ℕ) : ℝ) = 1 := by
    rw [Int.cast_one, Nat.cast_one, Real.sqrt_one, div_one]
  refine ⟨?_, ?_⟩
  · rw [e]
    simp
  · rw [h0, h1]
    exact zero_lt_one

/-- `Mertens.walk` needs `1 ≤ w`: with blocks of no length the record never leaves `lo`. -/
theorem Mertens.walk_no_width (t : ℕ → ℤ) (lo hi : ℕ) (b : ℕ → ℕ) (hb₀ : b 0 = lo)
    (hb : ∀ j, b (j + 1) =
      if (∃ n ∈ Finset.Ico (lo + j * 0) (min (lo + j * 0 + 0) (hi + 1)), t (b j) < t n) ∨ t (b j) < 0 then
        (List.range' (lo + j * 0) (min (lo + j * 0 + 0) (hi + 1) - (lo + j * 0))).foldl
          (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j)
      else b j) (j : ℕ) : b j = lo := by
  have key : ∀ (P : Prop) (i : Decidable P) (c d : ℕ), c = d → @ite ℕ P i c d = d := by
    intro P i c d h
    subst h
    exact ite_self _
  have emp : ∀ (f : ℕ → ℕ → ℕ) (k n r : ℕ), n = 0 → (List.range' k n).foldl f r = r := by
    intro f k n r h
    subst h
    rfl
  induction j with
  | zero => exact hb₀
  | succ j ih =>
    have e : min (lo + j * 0 + 0) (hi + 1) - (lo + j * 0) = 0 := by omega
    exact ((hb j).trans (key _ _ _ _ (emp _ _ _ _ e))).trans ih

/-- `Mertens.walk_pieces` needs `1 ≤ v`: with no piece in a batch the record never changes. -/
theorem Mertens.walk_no_batch (b : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg₀ : ∀ j, g j 0 = b j)
    (hb : ∀ j, b (j + 1) = g j 0) (j : ℕ) : b j = b 0 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ((hb j).trans (hg₀ j)).trans ih

end
