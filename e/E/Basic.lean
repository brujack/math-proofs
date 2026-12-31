module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# The digits of e

The error of the partial sums of `∑ 1 / k!`, binary splitting with any cuts, the digits that a program
prints from them, and the irrationality of `e`. Small checks show that the statements mean what they
claim and that their hypotheses are needed.
-/

public section

/-- The worked example: the pair `(24, 64)` for the range from 0 to 4 is merged as `E.split` asks. -/
theorem E.split_four : ∃ R : ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂) ∧ R 0 4 24 64 := by
  refine ⟨fun a b p q =>
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        (a = 0 ∧ b = 4 ∧ p = 24 ∧ q = 64) ∨
        (a = 0 ∧ b = 2 ∧ p = 2 ∧ q = 4) ∨
        (a = 2 ∧ b = 4 ∧ p = 12 ∧ q = 16), ?_, ?_⟩
  · intro a b p q h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · subst h1; subst h2; subst h3; subst h4
      exact Or.inr ⟨2, 2, 4, 12, 16, by norm_num,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)),
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)),
        by norm_num, by norm_num⟩
    · subst h1; subst h2; subst h3; subst h4
      exact Or.inr ⟨1, 1, 1, 2, 2, by norm_num,
        Or.inl ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩,
        by norm_num, by norm_num⟩
    · subst h1; subst h2; subst h3; subst h4
      exact Or.inr ⟨3, 3, 3, 4, 4, by norm_num,
        Or.inl ⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩,
        by norm_num, by norm_num⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

/-- Binary splitting is right wherever the ranges are cut. `R a b p q` says that the program formed
the pair `(p, q)` for the range from `a` up to `b`. If every pair is that of a single index, or is
merged from the pairs of two adjacent ranges, then `p` is `b! / a!` and `q` is the sum of `b! / k!`
over the range. -/
theorem E.split (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hR : ∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂)
    (a b p q : ℕ) (h : R a b p q) :
    p = Nat.factorial b / Nat.factorial a ∧
      q = ∑ k ∈ Finset.Ico a b, Nat.factorial b / Nat.factorial k := by
  have key : ∀ k m b : ℕ, k ≤ m → m ≤ b →
      Nat.factorial m / Nat.factorial k * (Nat.factorial b / Nat.factorial m) =
        Nat.factorial b / Nat.factorial k := by
    intro k m b hkm hmb
    have h1 := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hkm)
    have h2 := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hmb)
    symm
    apply Nat.div_eq_of_eq_mul_left (Nat.factorial_pos k)
    calc Nat.factorial b = (Nat.factorial b / Nat.factorial m) * Nat.factorial m := h2.symm
      _ = (Nat.factorial b / Nat.factorial m) *
            ((Nat.factorial m / Nat.factorial k) * Nat.factorial k) := by rw [h1]
      _ = _ := by ring
  have main : ∀ b d a p q, b - a ≤ d → R a b p q → a < b ∧
      p = Nat.factorial b / Nat.factorial a ∧
      q = ∑ k ∈ Finset.Ico a b, Nat.factorial b / Nat.factorial k := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ihb =>
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ihd =>
        intro a p q hd h
        rcases hR a b p q h with ⟨h1, h2, h3⟩ | ⟨m, p₁, q₁, p₂, q₂, hmb, h₁, h₂, hp, hq⟩
        · subst h1 h2 h3
          have e : Nat.factorial (a+1) / Nat.factorial a = a + 1 := by
            rw [Nat.factorial_succ, Nat.mul_div_cancel _ (Nat.factorial_pos a)]
          refine ⟨by omega, e.symm, ?_⟩
          rw [show Finset.Ico a (a+1) = {a} by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_singleton]
            constructor <;> intro hx <;> omega]
          rw [Finset.sum_singleton, e]
        · obtain ⟨ham, hp₁, hq₁⟩ := ihb m hmb (m - a) a p₁ q₁ le_rfl h₁
          obtain ⟨hmb', hp₂, hq₂⟩ := ihd (b - m) (by omega) m p₂ q₂ le_rfl h₂
          refine ⟨by omega, ?_, ?_⟩
          · rw [hp, hp₁, hp₂, key a m b ham.le hmb.le]
          · rw [hq, hq₁, hp₂, Finset.sum_mul,
              ← Finset.sum_Ico_consecutive _ ham.le hmb.le, hq₂]
            congr 1
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_Ico] at hk
            exact key k m b hk.2.le hmb.le
  obtain ⟨_, h1, h2⟩ := main b (b - a) a p q le_rfl h
  exact ⟨h1, h2⟩

/-- `E.split` is false when the cut may lie at the end of the range or after it. -/
theorem E.split_needs_cut : ¬ ∀ R : ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂) →
    ∀ a b p q, R a b p q → p = Nat.factorial b / Nat.factorial a ∧
      q = ∑ k ∈ Finset.Ico a b, Nat.factorial b / Nat.factorial k := by
  intro h
  refine absurd (h (fun a b p q =>
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        (a = 0 ∧ b = 0 ∧ p = 0 ∧ q = 0)) ?_ 0 0 0 0 (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) ?_
  · intro a b p q h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · subst h1; subst h2; subst h3; subst h4
      exact Or.inr ⟨0, 0, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl, rfl⟩,
        Or.inr ⟨rfl, rfl, rfl, rfl⟩, by norm_num, by norm_num⟩
  · intro hc
    simp at hc

/-- After `N` terms of the series, `e` is larger than the partial sum by more than `1 / N!` and by
less than `(N + 1) / (N * N!)`. -/
theorem E.tail (N : ℕ) (hN : 1 ≤ N) :
    1 / (Nat.factorial N : ℝ) <
        Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) ∧
      Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) <
        ((N : ℝ) + 1) / ((N : ℝ) * (Nat.factorial N : ℝ)) := by
  have hsum : HasSum (fun n : ℕ => 1 / (n.factorial : ℝ)) (Real.exp 1) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
    simpa [Real.exp_eq_exp_ℝ] using h
  have htail : HasSum (fun n : ℕ => 1 / ((n + N).factorial : ℝ))
      (Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (k.factorial : ℝ)) :=
    (hasSum_nat_add_iff' N).mpr hsum
  have key : ∀ n : ℕ, N.factorial * (N+1)^n ≤ (n+N).factorial := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + N = (n + N) + 1 by ring, Nat.factorial_succ, pow_succ]
      calc N.factorial * ((N+1)^n * (N+1)) = (N.factorial * (N+1)^n) * (N+1) := by ring
        _ ≤ (n+N).factorial * (n + N + 1) := Nat.mul_le_mul ih (by omega)
        _ = (n + N + 1) * (n+N).factorial := by ring
  have hle : ∀ n : ℕ, 1 / ((n + N).factorial : ℝ) ≤
      1 / (N.factorial : ℝ) * (1 / ((N:ℝ) + 1))^n := by
    intro n
    have hpos : (0:ℝ) < (N.factorial : ℝ) * ((N:ℝ)+1)^n := by positivity
    have hk : (N.factorial : ℝ) * ((N:ℝ)+1)^n ≤ ((n + N).factorial : ℝ) := by
      exact_mod_cast key n
    rw [one_div_pow, div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le hpos hk
  have hf : (0:ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hlt2 : 1 / ((2 + N).factorial : ℝ) <
      1 / (N.factorial : ℝ) * (1 / ((N:ℝ) + 1))^2 := by
    have hpos : (0:ℝ) < (N.factorial : ℝ) * ((N:ℝ)+1)^2 := by positivity
    have hk : (N.factorial : ℝ) * ((N:ℝ)+1)^2 < ((2 + N).factorial : ℝ) := by
      have e1 : (2 + N).factorial = (N + 1 + 1) * ((N + 1) * N.factorial) := by
        rw [show 2 + N = (N + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      rw [e1]; push_cast
      nlinarith [mul_pos (by positivity : (0:ℝ) < (N:ℝ)+1) hf]
    rw [one_div_pow, div_mul_div_comm, one_mul]
    exact one_div_lt_one_div_of_lt hpos hk
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N:ℝ) + 1 ≠ 0 := by positivity
  have hr0 : (0:ℝ) ≤ 1 / ((N:ℝ) + 1) := by positivity
  have hr1 : 1 / ((N:ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 / (N.factorial : ℝ))
  have hlt : Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (k.factorial : ℝ) <
      1 / (N.factorial : ℝ) * (1 - 1 / ((N:ℝ) + 1))⁻¹ := by
    refine hasSum_lt (i := 2) ?_ ?_ htail hg
    · intro n; exact hle n
    · exact hlt2
  have hsub : 1 - 1 / ((N:ℝ) + 1) = (N:ℝ) / ((N:ℝ) + 1) := by
    rw [eq_div_iff h1, sub_mul, one_div_mul_cancel h1]; ring
  have heq : 1 / (N.factorial : ℝ) * (1 - 1 / ((N:ℝ) + 1))⁻¹
      = ((N:ℝ)+1) / ((N:ℝ) * (N.factorial : ℝ)) := by
    rw [hsub, inv_div]; ring
  constructor
  · have h2 := sum_le_hasSum (Finset.range 2)
      (fun i _ => by positivity) htail
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h2
    have hpos : (0:ℝ) < 1 / ((1 + N).factorial : ℝ) := by positivity
    linarith
  · rw [← heq]; exact hlt

/-- The upper bound of `E.tail` needs `1 ≤ N`: for `N = 0` it is `1 / 0`, which is `0` in Lean. -/
theorem E.tail_zero :
    ¬ (Real.exp 1 - ∑ k ∈ Finset.range 0, 1 / (Nat.factorial k : ℝ) <
      (((0 : ℕ) : ℝ) + 1) / (((0 : ℕ) : ℝ) * (Nat.factorial 0 : ℝ))) := by
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, Nat.factorial_zero,
    zero_add, zero_mul, div_zero]
  exact fun h => lt_irrefl _ (lt_trans h (Real.exp_pos 1))

/-- `E.tail` for one term: `e - 1` lies between 1 and 2. -/
theorem E.tail_one : 1 < Real.exp 1 - 1 ∧ Real.exp 1 - 1 < 2 := by
  obtain ⟨h1, h2⟩ := E.tail 1 le_rfl
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    div_one, mul_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- `e` cut off after five decimals is 2.71828. -/
theorem E.five_decimals : ⌊Real.exp 1 * 10 ^ 5⌋₊ = 271828 := by
  obtain ⟨h1, h2⟩ := E.tail 10 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · norm_num
    linarith
  · norm_num
    linarith

/-- With enough terms, `e` cut off after `D` decimals is `Q * 10 ^ D / P` in integer division, or one
more than that. Here `P = N!` and `Q` is the sum of `N! / k!`, where each division is exact. -/
theorem E.digits (N D : ℕ) (hD : (N + 1) * 10 ^ D ≤ N * Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ =
        (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N ∨
      ⌊Real.exp 1 * 10 ^ D⌋₊ =
        (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N + 1 := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      have h10 : 0 < 10 ^ D := by positivity
      simp only [zero_mul] at hD
      omega
    · exact h
  obtain ⟨h1, h2⟩ := E.tail N hN
  have hf : (0:ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hQ : ((∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k : ℕ) : ℝ)
      = (Nat.factorial N : ℝ) * ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.cast_div (Nat.factorial_dvd_factorial (Finset.mem_range.mp hk).le)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    ring
  generalize (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) = Q at hQ ⊢
  generalize (∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ)) = S at hQ h1 h2
  have hdm := Nat.div_add_mod (Q * 10 ^ D) (Nat.factorial N)
  have hml := Nat.mod_lt (Q * 10 ^ D) (Nat.factorial_pos N)
  generalize Q * 10 ^ D / Nat.factorial N = n at hdm ⊢
  generalize Q * 10 ^ D % Nat.factorial N = r at hdm hml
  have hdmR : (Nat.factorial N : ℝ) * n + (r : ℝ) = (Q : ℝ) * 10 ^ D := by
    exact_mod_cast hdm
  have hmlR : (r : ℝ) < Nat.factorial N := by exact_mod_cast hml
  have hr0 : (0:ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [hQ] at hdmR
  have hA : (n:ℝ) ≤ S * 10 ^ D := by
    have : (Nat.factorial N : ℝ) * n ≤ (Nat.factorial N : ℝ) * (S * 10 ^ D) := by
      linarith
    exact le_of_mul_le_mul_left this hf
  have hB : S * 10 ^ D < (n:ℝ) + 1 := by
    have : (Nat.factorial N : ℝ) * (S * 10 ^ D) < (Nat.factorial N : ℝ) * ((n:ℝ) + 1) := by
      linarith
    exact lt_of_mul_lt_mul_left this hf.le
  have hp : (0:ℝ) < 10 ^ D := by positivity
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hD' : ((N:ℝ) + 1) * 10 ^ D ≤ (N:ℝ) * (Nat.factorial N : ℝ) := by exact_mod_cast hD
  have hC : (Real.exp 1 - S) * 10 ^ D < 1 := by
    calc (Real.exp 1 - S) * 10 ^ D
        < ((N:ℝ) + 1) / ((N:ℝ) * (Nat.factorial N : ℝ)) * 10 ^ D :=
          mul_lt_mul_of_pos_right h2 hp
      _ = ((N:ℝ) + 1) * 10 ^ D / ((N:ℝ) * (Nat.factorial N : ℝ)) := by ring
      _ ≤ 1 := by
          rw [div_le_one (mul_pos hNpos hf)]; exact hD'
  have hSe : S * 10 ^ D ≤ Real.exp 1 * 10 ^ D := by
    apply mul_le_mul_of_nonneg_right _ hp.le
    have : 0 < 1 / (Nat.factorial N : ℝ) := by positivity
    linarith
  have hy0 : 0 ≤ Real.exp 1 * 10 ^ D := by positivity
  have hlo : n ≤ ⌊Real.exp 1 * 10 ^ D⌋₊ := Nat.le_floor (by linarith)
  have hhi : ⌊Real.exp 1 * 10 ^ D⌋₊ < n + 2 := by
    rw [Nat.floor_lt hy0]
    push_cast
    linarith
  omega

/-- `E.digits` needs enough terms: one term gives 10 for one decimal, and `e` gives 27. -/
theorem E.digits_too_few :
    ¬ (⌊Real.exp 1 * 10 ^ 1⌋₊ =
        (∑ k ∈ Finset.range 1, Nat.factorial 1 / Nat.factorial k) * 10 ^ 1 / Nat.factorial 1 ∨
      ⌊Real.exp 1 * 10 ^ 1⌋₊ =
        (∑ k ∈ Finset.range 1, Nat.factorial 1 / Nat.factorial k) * 10 ^ 1 / Nat.factorial 1 +
          1) := by
  obtain ⟨h1, _⟩ := E.tail_one
  have h20 : (20:ℕ) ≤ ⌊Real.exp 1 * 10 ^ 1⌋₊ :=
    Nat.le_floor (by norm_num; linarith)
  have e : (∑ k ∈ Finset.range 1, Nat.factorial 1 / Nat.factorial k) * 10 ^ 1 /
      Nat.factorial 1 = 10 := by
    rfl
  rw [e]
  omega

/-- The second case of `E.digits` occurs: 4 terms and one decimal give 26, and `e` gives 27. -/
theorem E.digits_one_short : (4 + 1) * 10 ^ 1 ≤ 4 * Nat.factorial 4 ∧ ⌊Real.exp 1 * 10 ^ 1⌋₊ =
    (∑ k ∈ Finset.range 4, Nat.factorial 4 / Nat.factorial k) * 10 ^ 1 / Nat.factorial 4 + 1 := by
  refine ⟨by norm_num [Nat.factorial], ?_⟩
  obtain ⟨h1, h2⟩ := E.tail 4 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  have e : (∑ k ∈ Finset.range 4, Nat.factorial 4 / Nat.factorial k) * 10 ^ 1 /
      Nat.factorial 4 = 26 := by
    rfl
  rw [e, Nat.floor_eq_iff (by positivity)]
  constructor
  · norm_num
    linarith
  · norm_num
    linarith

/-- The number is exactly `e` cut off after `D` decimals when what follows place `D` in `e` is at least
the error bound. -/
theorem E.digits_exact (N D : ℕ) (hN : 1 ≤ N)
    (h : ((N : ℝ) + 1) * 10 ^ D / ((N : ℝ) * (Nat.factorial N : ℝ)) ≤
      Int.fract (Real.exp 1 * 10 ^ D)) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ =
      (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N := by
  obtain ⟨h1, h2⟩ := E.tail N hN
  have hf : (0:ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hQ : ((∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k : ℕ) : ℝ)
      = (Nat.factorial N : ℝ) * ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.cast_div (Nat.factorial_dvd_factorial (Finset.mem_range.mp hk).le)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    ring
  generalize (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) = Q at hQ ⊢
  generalize (∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ)) = S at hQ h1 h2
  have hdm := Nat.div_add_mod (Q * 10 ^ D) (Nat.factorial N)
  have hml := Nat.mod_lt (Q * 10 ^ D) (Nat.factorial_pos N)
  generalize Q * 10 ^ D / Nat.factorial N = n at hdm ⊢
  generalize Q * 10 ^ D % Nat.factorial N = r at hdm hml
  have hdmR : (Nat.factorial N : ℝ) * n + (r : ℝ) = (Q : ℝ) * 10 ^ D := by
    exact_mod_cast hdm
  have hmlR : (r : ℝ) < Nat.factorial N := by exact_mod_cast hml
  have hr0 : (0:ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [hQ] at hdmR
  have hA : (n:ℝ) ≤ S * 10 ^ D := by
    have : (Nat.factorial N : ℝ) * n ≤ (Nat.factorial N : ℝ) * (S * 10 ^ D) := by
      linarith
    exact le_of_mul_le_mul_left this hf
  have hB : S * 10 ^ D < (n:ℝ) + 1 := by
    have : (Nat.factorial N : ℝ) * (S * 10 ^ D) < (Nat.factorial N : ℝ) * ((n:ℝ) + 1) := by
      linarith
    exact lt_of_mul_lt_mul_left this hf.le
  have hp : (0:ℝ) < 10 ^ D := by positivity
  have hC : (Real.exp 1 - S) * 10 ^ D < Int.fract (Real.exp 1 * 10 ^ D) := by
    calc (Real.exp 1 - S) * 10 ^ D
        < ((N:ℝ) + 1) / ((N:ℝ) * (Nat.factorial N : ℝ)) * 10 ^ D :=
          mul_lt_mul_of_pos_right h2 hp
      _ = ((N:ℝ) + 1) * 10 ^ D / ((N:ℝ) * (Nat.factorial N : ℝ)) := by ring
      _ ≤ _ := h
  rw [← Int.self_sub_floor] at hC
  have hexp : (Real.exp 1 - S) * 10 ^ D = Real.exp 1 * 10 ^ D - S * 10 ^ D := by ring
  have hfl : ((⌊Real.exp 1 * 10 ^ D⌋ : ℤ) : ℝ) < (n:ℝ) + 1 := by linarith
  have hfl2 : ⌊Real.exp 1 * 10 ^ D⌋ ≤ (n:ℤ) := by
    have h5 : ((⌊Real.exp 1 * 10 ^ D⌋ : ℤ) : ℝ) < ((((n:ℤ) + 1) : ℤ) : ℝ) := by
      push_cast; exact hfl
    have h6 : ⌊Real.exp 1 * 10 ^ D⌋ < (n:ℤ) + 1 := by exact_mod_cast h5
    omega
  have hx : Real.exp 1 * 10 ^ D < (n:ℝ) + 1 := by
    have h3 := Int.lt_floor_add_one (Real.exp 1 * 10 ^ D)
    have h4 : ((⌊Real.exp 1 * 10 ^ D⌋ : ℤ) : ℝ) ≤ (n:ℝ) := by exact_mod_cast hfl2
    linarith
  have hSe : S * 10 ^ D ≤ Real.exp 1 * 10 ^ D := by
    apply mul_le_mul_of_nonneg_right _ hp.le
    have : 0 < 1 / (Nat.factorial N : ℝ) := by positivity
    linarith
  have hy0 : 0 ≤ Real.exp 1 * 10 ^ D := by positivity
  apply le_antisymm
  · have h7 := (Nat.floor_lt hy0).mpr (show Real.exp 1 * 10 ^ D < ((n + 1 : ℕ) : ℝ) by
      push_cast; exact hx)
    omega
  · exact Nat.le_floor (by linarith)

/-- `E.digits_exact` needs `1 ≤ N`. -/
theorem E.digits_exact_zero :
    (((0 : ℕ) : ℝ) + 1) * 10 ^ 0 / (((0 : ℕ) : ℝ) * (Nat.factorial 0 : ℝ)) ≤
        Int.fract (Real.exp 1 * 10 ^ 0) ∧
      ⌊Real.exp 1 * 10 ^ 0⌋₊ ≠
        (∑ k ∈ Finset.range 0, Nat.factorial 0 / Nat.factorial k) * 10 ^ 0 / Nat.factorial 0 := by
  constructor
  · simp only [Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, zero_add, pow_zero, div_zero,
      mul_one]
    exact Int.fract_nonneg _
  · have h1 : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : (1:ℕ) ≤ ⌊Real.exp 1⌋₊ := by
      calc (1:ℕ) = ⌊(1:ℝ)⌋₊ := by rw [Nat.floor_one]
        _ ≤ ⌊Real.exp 1⌋₊ := Nat.floor_mono h1
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.factorial_zero, mul_one]
    omega

/-- With `j` places to spare, a number that is not exact means that the next `j` digits of `e` are
all 0. -/
theorem E.digits_zeros (N D j : ℕ) (hD : (N + 1) * 10 ^ (D + j) ≤ N * Nat.factorial N)
    (h : ⌊Real.exp 1 * 10 ^ D⌋₊ ≠
      (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ (D + j)⌋₊ = ⌊Real.exp 1 * 10 ^ D⌋₊ * 10 ^ j := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have h10 : 0 < 10 ^ (D + j) := by positivity
      simp only [zero_mul] at hD
      omega
    · exact h0
  obtain ⟨h1, h2⟩ := E.tail N hN
  have hf : (0:ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hQ : ((∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k : ℕ) : ℝ)
      = (Nat.factorial N : ℝ) * ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.cast_div (Nat.factorial_dvd_factorial (Finset.mem_range.mp hk).le)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    ring
  generalize (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) = Q at hQ h
  generalize (∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ)) = S at hQ h1 h2
  have hdm := Nat.div_add_mod (Q * 10 ^ D) (Nat.factorial N)
  have hml := Nat.mod_lt (Q * 10 ^ D) (Nat.factorial_pos N)
  generalize Q * 10 ^ D / Nat.factorial N = n at hdm h
  generalize Q * 10 ^ D % Nat.factorial N = r at hdm hml
  have hdmR : (Nat.factorial N : ℝ) * n + (r : ℝ) = (Q : ℝ) * 10 ^ D := by
    exact_mod_cast hdm
  have hmlR : (r : ℝ) < Nat.factorial N := by exact_mod_cast hml
  have hr0 : (0:ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [hQ] at hdmR
  have hA : (n:ℝ) ≤ S * 10 ^ D := by
    have : (Nat.factorial N : ℝ) * n ≤ (Nat.factorial N : ℝ) * (S * 10 ^ D) := by
      linarith
    exact le_of_mul_le_mul_left this hf
  have hB : S * 10 ^ D < (n:ℝ) + 1 := by
    have : (Nat.factorial N : ℝ) * (S * 10 ^ D) < (Nat.factorial N : ℝ) * ((n:ℝ) + 1) := by
      linarith
    exact lt_of_mul_lt_mul_left this hf.le
  have hp : (0:ℝ) < 10 ^ D := by positivity
  have hpj : (0:ℝ) < 10 ^ (D + j) := by positivity
  have ht : (0:ℝ) < 10 ^ j := by positivity
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hD' : ((N:ℝ) + 1) * 10 ^ (D + j) ≤ (N:ℝ) * (Nat.factorial N : ℝ) := by
    exact_mod_cast hD
  have hC : (Real.exp 1 - S) * 10 ^ (D + j) < 1 := by
    calc (Real.exp 1 - S) * 10 ^ (D + j)
        < ((N:ℝ) + 1) / ((N:ℝ) * (Nat.factorial N : ℝ)) * 10 ^ (D + j) :=
          mul_lt_mul_of_pos_right h2 hpj
      _ = ((N:ℝ) + 1) * 10 ^ (D + j) / ((N:ℝ) * (Nat.factorial N : ℝ)) := by ring
      _ ≤ 1 := by
          rw [div_le_one (mul_pos hNpos hf)]; exact hD'
  have hSe : S * 10 ^ D ≤ Real.exp 1 * 10 ^ D := by
    apply mul_le_mul_of_nonneg_right _ hp.le
    have : 0 < 1 / (Nat.factorial N : ℝ) := by positivity
    linarith
  have hy0 : 0 ≤ Real.exp 1 * 10 ^ D := by positivity
  have hlo : n ≤ ⌊Real.exp 1 * 10 ^ D⌋₊ := Nat.le_floor (by linarith)
  have hm : n + 1 ≤ ⌊Real.exp 1 * 10 ^ D⌋₊ := by omega
  have hmR : ((n:ℝ) + 1) ≤ (⌊Real.exp 1 * 10 ^ D⌋₊ : ℝ) := by exact_mod_cast hm
  have hfl : (⌊Real.exp 1 * 10 ^ D⌋₊ : ℝ) ≤ Real.exp 1 * 10 ^ D := Nat.floor_le hy0
  generalize ⌊Real.exp 1 * 10 ^ D⌋₊ = m at hmR hfl ⊢
  rw [Nat.floor_eq_iff (by positivity)]
  push_cast
  rw [pow_add]
  rw [pow_add] at hC
  constructor
  · have := mul_le_mul_of_nonneg_right hfl ht.le
    nlinarith
  · have := mul_le_mul_of_nonneg_right (show S * 10 ^ D ≤ (m:ℝ) by linarith) ht.le
    nlinarith

/-- `E.digits_zeros` needs the spare places: 4 terms and one decimal give 26, `e` gives 27, and its
next digit is 1. -/
theorem E.zeros_need_spare : (4 + 1) * 10 ^ 1 ≤ 4 * Nat.factorial 4 ∧ ⌊Real.exp 1 * 10 ^ 1⌋₊ ≠
    (∑ k ∈ Finset.range 4, Nat.factorial 4 / Nat.factorial k) * 10 ^ 1 / Nat.factorial 4 ∧
    ⌊Real.exp 1 * 10 ^ (1 + 1)⌋₊ ≠ ⌊Real.exp 1 * 10 ^ 1⌋₊ * 10 ^ 1 := by
  obtain ⟨hA, hB⟩ := E.digits_one_short
  have e : (∑ k ∈ Finset.range 4, Nat.factorial 4 / Nat.factorial k) * 10 ^ 1 /
      Nat.factorial 4 = 26 := by
    rfl
  rw [e] at hB
  refine ⟨hA, by rw [hB, e]; norm_num, ?_⟩
  rw [hB]
  obtain ⟨h1, h2⟩ := E.tail 10 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  have h271 : ⌊Real.exp 1 * 10 ^ (1 + 1)⌋₊ = 271 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> norm_num <;> linarith
  rw [h271]
  norm_num

/-- `E.digits_zeros` needs a number that is not exact: for 6 terms and one decimal it is, and the next
digit of `e` is 1. -/
theorem E.zeros_need_short : (6 + 1) * 10 ^ (1 + 1) ≤ 6 * Nat.factorial 6 ∧
    ⌊Real.exp 1 * 10 ^ (1 + 1)⌋₊ ≠ ⌊Real.exp 1 * 10 ^ 1⌋₊ * 10 ^ 1 := by
  refine ⟨by norm_num [Nat.factorial], ?_⟩
  obtain ⟨h1, h2⟩ := E.tail 10 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  have h271 : ⌊Real.exp 1 * 10 ^ (1 + 1)⌋₊ = 271 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> norm_num <;> linarith
  have h27 : ⌊Real.exp 1 * 10 ^ 1⌋₊ = 27 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> norm_num <;> linarith
  rw [h271, h27]
  norm_num

/-- The case of `E.digits_zeros` occurs: 16 terms give 2.718281828458, and `e` cut off after 12
decimals is 2.718281828459. -/
theorem E.zeros_occur : (16 + 1) * 10 ^ (12 + 1) ≤ 16 * Nat.factorial 16 ∧
    ⌊Real.exp 1 * 10 ^ 12⌋₊ = 2718281828459 ∧
    (∑ k ∈ Finset.range 16, Nat.factorial 16 / Nat.factorial k) * 10 ^ 12 / Nat.factorial 16 =
      2718281828458 := by
  refine ⟨by norm_num [Nat.factorial], ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := E.tail 18 (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · norm_num
      linarith
    · norm_num
      linarith
  · norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The whole program: whatever pair `(p, q)` it forms for all `N` terms, with any cuts, the number
`q * 10 ^ D / p` that it prints is `e` cut off after `D` decimals, or one less than it. -/
theorem E.program (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hR : ∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂)
    (N D p q : ℕ) (h : R 0 N p q) (hD : (N + 1) * 10 ^ D ≤ N * Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p ∨ ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p + 1 := by
  obtain ⟨hp, hq⟩ := E.split R hR 0 N p q h
  rw [Nat.factorial_zero, Nat.div_one] at hp
  have e : Finset.Ico 0 N = Finset.range N := by
    ext x
    simp
  rw [e] at hq
  subst hp
  subst hq
  exact E.digits N D hD

/-- `E.program` is false when the cut may lie at the end of the range or after it. -/
theorem E.program_needs_cut : ¬ ∀ R : ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂) →
    ∀ N D p q, R 0 N p q → (N + 1) * 10 ^ D ≤ N * Nat.factorial N →
      ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p ∨ ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p + 1 := by
  intro h
  refine absurd (h (fun a b p q =>
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨ (p = 0 ∧ q = 0)) ?_ 3 0 0 0
      (Or.inr ⟨rfl, rfl⟩) (by norm_num [Nat.factorial])) ?_
  · intro a b p q hh
    rcases hh with hh | ⟨h1, h2⟩
    · exact Or.inl hh
    · subst h1; subst h2
      exact Or.inr ⟨0, 0, 0, 0, 0, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
        by norm_num, by norm_num⟩
  · intro hc
    simp only [zero_mul, Nat.div_zero, zero_add] at hc
    obtain ⟨ht, _⟩ := E.tail_one
    have h2 : (2:ℕ) ≤ ⌊Real.exp 1 * 10 ^ 0⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega

/-- `E.program` needs enough terms: one term gives 10 for one decimal, and `e` gives 27. -/
theorem E.program_too_few : ∃ R : ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂) ∧ R 0 1 1 1 ∧
    ¬ (⌊Real.exp 1 * 10 ^ 1⌋₊ = 1 * 10 ^ 1 / 1 ∨ ⌊Real.exp 1 * 10 ^ 1⌋₊ = 1 * 10 ^ 1 / 1 + 1) := by
  refine ⟨fun a b p q => b = a + 1 ∧ p = a + 1 ∧ q = a + 1, fun a b p q h => Or.inl h,
    ⟨rfl, rfl, rfl⟩, ?_⟩
  obtain ⟨h1, _⟩ := E.tail_one
  have h20 : (20:ℕ) ≤ ⌊Real.exp 1 * 10 ^ 1⌋₊ :=
    Nat.le_floor (by norm_num; linarith)
  have e : 1 * 10 ^ 1 / 1 = 10 := by norm_num
  rw [e]
  omega

/-- `e` is irrational. -/
theorem E.irrational : Irrational (Real.exp 1) := by
  rintro ⟨q, hq⟩
  have hb1 : 1 ≤ q.den := q.den_pos
  obtain ⟨h1, h2⟩ := E.tail (q.den + 1) (by omega)
  have hF : (0:ℝ) < (Nat.factorial (q.den + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hQ : ((∑ k ∈ Finset.range (q.den + 1), Nat.factorial (q.den + 1) / Nat.factorial k : ℕ) : ℝ)
      = (Nat.factorial (q.den + 1) : ℝ) *
          ∑ k ∈ Finset.range (q.den + 1), 1 / (Nat.factorial k : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.cast_div (Nat.factorial_dvd_factorial (Finset.mem_range.mp hk).le)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    ring
  generalize (∑ k ∈ Finset.range (q.den + 1), Nat.factorial (q.den + 1) / Nat.factorial k) = Q at hQ
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (by omega : 0 < q.den) (by omega : q.den ≤ q.den + 1)
  have hE : (Nat.factorial (q.den + 1) : ℝ) * Real.exp 1 = ((c * q.num : ℤ) : ℝ) := by
    rw [← hq, Rat.cast_def, hc]
    push_cast
    have : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  push_cast at hE
  have hN : (2:ℝ) ≤ ((q.den + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ q.den + 1)
  have hlo := mul_lt_mul_of_pos_left h1 hF
  rw [mul_one_div_cancel hF.ne'] at hlo
  have hup := (lt_div_iff₀ (mul_pos (by linarith) hF)).mp h2
  have hhi : (Nat.factorial (q.den + 1) : ℝ) *
      (Real.exp 1 - ∑ k ∈ Finset.range (q.den + 1), 1 / (Nat.factorial k : ℝ)) < 2 := by
    nlinarith [hup, hN]
  rw [mul_sub] at hlo hhi
  have hlo' : (1:ℝ) < ((c * q.num - (Q:ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have hhi' : ((c * q.num - (Q:ℤ) : ℤ) : ℝ) < 2 := by push_cast; linarith
  have a1 : (1:ℤ) < c * q.num - Q := by exact_mod_cast hlo'
  have a2 : c * q.num - (Q:ℤ) < 2 := by exact_mod_cast hhi'
  omega

end
