module

public import Mathlib.Analysis.Real.Pi.Chudnovsky
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The digits of `π`

What the two programs for `π` calculate, step by step: the splitting of Chudnovsky's series, the
error of stopping it, the last calculation in whole numbers and the cut after `D` decimals. That the
series gives `π` at all is an assumption wherever it is used, except for sizes up to 1000 decimals,
where Machin's formula takes its place. Small checks show that the conditions are needed.
-/

public section

/-- Binary splitting in general. `P`, `Q` and `T` are any three rows of whole numbers, and
`R a b p q t` says that a program formed the triple `(p, q, t)` for the range from `a` up to `b`. If
every triple is that of a single index, or is merged from the triples of two adjacent ranges, then
`p` and `q` are the products of the rows over the range, and `t` is the sum in which each `T k` is
multiplied by the `P` before it and the `Q` after it. -/
theorem PiDigits.merge (P Q T : ℕ → ℤ) (R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (hR : ∀ a b p q t, R a b p q t →
      (b = a + 1 ∧ p = P a ∧ q = Q a ∧ t = T a) ∨
        ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂)
    (a b : ℕ) (p q t : ℤ) (h : R a b p q t) :
    a < b ∧ p = ∏ k ∈ Finset.Ico a b, P k ∧ q = ∏ k ∈ Finset.Ico a b, Q k ∧
      t = ∑ k ∈ Finset.Ico a b,
        (∏ j ∈ Finset.Ico a k, P j) * T k * ∏ j ∈ Finset.Ico (k + 1) b, Q j := by
  have key : ∀ b n : ℕ, ∀ (a : ℕ) (p q t : ℤ), b - a = n → R a b p q t →
      a < b ∧ p = ∏ k ∈ Finset.Ico a b, P k ∧ q = ∏ k ∈ Finset.Ico a b, Q k ∧
      t = ∑ k ∈ Finset.Ico a b,
        (∏ j ∈ Finset.Ico a k, P j) * T k * ∏ j ∈ Finset.Ico (k + 1) b, Q j := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ihb =>
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro a p q t hn h
        rcases hR a b p q t h with ⟨hb, hp, hq, ht⟩ |
          ⟨m, p₁, q₁, t₁, p₂, q₂, t₂, hm, h1, h2, hp, hq, ht⟩
        · have hs : Finset.Ico a (a + 1) = {a} := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_singleton]
            omega
          rw [hb]
          refine ⟨by omega, ?_, ?_, ?_⟩
          · rw [hs, Finset.prod_singleton]
            exact hp
          · rw [hs, Finset.prod_singleton]
            exact hq
          · rw [hs, Finset.sum_singleton]
            simpa using ht
        · obtain ⟨ham, hp1, hq1, ht1⟩ := ihb m hm (m - a) a p₁ q₁ t₁ rfl h1
          obtain ⟨hmb, hp2, hq2, ht2⟩ := ihn (b - m) (by omega) m p₂ q₂ t₂ rfl h2
          refine ⟨by omega, ?_, ?_, ?_⟩
          · rw [hp, hp1, hp2, Finset.prod_Ico_consecutive _ ham.le hmb.le]
          · rw [hq, hq1, hq2, Finset.prod_Ico_consecutive _ ham.le hmb.le]
          · rw [ht, hq2, ht1, hp1, ht2, ← Finset.sum_Ico_consecutive _ ham.le hmb.le,
              Finset.mul_sum, Finset.mul_sum]
            congr 1
            · apply Finset.sum_congr rfl
              intro k hk
              rw [Finset.mem_Ico] at hk
              rw [← Finset.prod_Ico_consecutive Q (show k + 1 ≤ m by omega) hmb.le]
              ring
            · apply Finset.sum_congr rfl
              intro k hk
              rw [Finset.mem_Ico] at hk
              rw [← Finset.prod_Ico_consecutive P ham.le hk.1]
              ring
  exact key b (b - a) a p q t rfl h

/-- The step from one coefficient of the series to the next is the fraction that the programs write
down for it: `(6k + 1)(2k + 1)(6k + 5)` over `(k + 1)³ * 10939058860032000`. In the programs `k + 1`
is called `a`. -/
theorem PiDigits.step (k : ℕ) :
    ((6 * (k + 1)).factorial : ℚ) /
        ((3 * (k + 1)).factorial * (k + 1).factorial ^ 3 * 640320 ^ (3 * (k + 1))) =
      (6 * k).factorial / ((3 * k).factorial * k.factorial ^ 3 * 640320 ^ (3 * k)) *
        (((6 * k + 1) * (2 * k + 1) * (6 * k + 5)) / ((k + 1) ^ 3 * 10939058860032000)) := by
  have key : ∀ A B C E x : ℚ, 0 < B → 0 < C → 0 < E → 0 ≤ x →
      ((6 * x + 6) * (6 * x + 5) * (6 * x + 4) * (6 * x + 3) * (6 * x + 2) * (6 * x + 1) * A) /
        (((3 * x + 3) * (3 * x + 2) * (3 * x + 1) * B) * ((x + 1) * C) ^ 3 *
          (E * 640320 ^ 3)) =
      A / (B * C ^ 3 * E) *
        (((6 * x + 1) * (2 * x + 1) * (6 * x + 5)) / ((x + 1) ^ 3 * 10939058860032000)) := by
    intro A B C E x hB hC hE hx
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have h6 : ((6 * (k + 1)).factorial : ℚ) =
      (6 * (k : ℚ) + 6) * (6 * (k : ℚ) + 5) * (6 * (k : ℚ) + 4) * (6 * (k : ℚ) + 3) *
        (6 * (k : ℚ) + 2) * (6 * (k : ℚ) + 1) * ((6 * k).factorial : ℚ) := by
    rw [show 6 * (k + 1) = 6 * k + 1 + 1 + 1 + 1 + 1 + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have h3 : ((3 * (k + 1)).factorial : ℚ) =
      (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1) *
        ((3 * k).factorial : ℚ) := by
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have h1 : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hp : (640320 : ℚ) ^ (3 * (k + 1)) = 640320 ^ (3 * k) * 640320 ^ 3 := by
    rw [← pow_add, mul_add, mul_one]
  rw [h6, h3, h1, hp]
  exact key _ _ _ _ (k : ℚ) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity) (Nat.cast_nonneg k)

/-- The two rows of factors that the programs multiply up, index 0 apart, give the coefficient of
the series. -/
theorem PiDigits.coefficient (n : ℕ) :
    (∏ k ∈ Finset.range n, (((6 * k + 1) * (2 * k + 1) * (6 * k + 5) : ℕ) : ℚ)) /
        ∏ k ∈ Finset.range n, (((k + 1) ^ 3 * 10939058860032000 : ℕ) : ℚ) =
      (6 * n).factorial / ((3 * n).factorial * n.factorial ^ 3 * 640320 ^ (3 * n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_div_mul_comm, ih, PiDigits.step]
    push_cast
    with_reducible rfl

/-- Binary splitting, as both programs do it, is right wherever the ranges are cut. `R a b p q t`
says that a program formed the triple `(p, q, t)` for the range from `a` up to `b`. If every triple
is that of index 0, or that of a single later index, or is merged from the triples of two adjacent
ranges, then the triple for the first `N` terms has `q` above 0, and `t / q` is exactly the sum of
the first `N` terms of Chudnovsky's series. Nothing is said about `π`. -/
theorem PiDigits.split (R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (hR : ∀ a b p q t, R a b p q t →
      (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
      (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
        q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
      ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
        p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂)
    (N : ℕ) (p q t : ℤ) (h : R 0 N p q t) :
    0 < q ∧ (t : ℚ) / q = ∑ k ∈ Finset.range N, chudnovskyTerm k := by
  obtain ⟨P, hP0, hP1⟩ : ∃ P : ℕ → ℤ, P 0 = 1 ∧
      ∀ a : ℕ, 1 ≤ a → P a = (6 * (a : ℤ) - 5) * (2 * (a : ℤ) - 1) * (6 * (a : ℤ) - 1) :=
    ⟨fun k => if k = 0 then 1 else (6 * (k : ℤ) - 5) * (2 * (k : ℤ) - 1) * (6 * (k : ℤ) - 1),
      by simp, fun a ha => by
        have h0 : a ≠ 0 := by omega
        simp [h0]⟩
  obtain ⟨Q, hQ0, hQ1⟩ : ∃ Q : ℕ → ℤ, Q 0 = 1 ∧
      ∀ a : ℕ, 1 ≤ a → Q a = (a : ℤ) ^ 3 * 10939058860032000 :=
    ⟨fun k => if k = 0 then 1 else (k : ℤ) ^ 3 * 10939058860032000,
      by simp, fun a ha => by
        have h0 : a ≠ 0 := by omega
        simp [h0]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℤ,
      ∀ a : ℕ, T a = (-1) ^ a * (P a * (13591409 + 545140134 * (a : ℤ))) :=
    ⟨fun a => (-1) ^ a * (P a * (13591409 + 545140134 * (a : ℤ))), fun a => rfl⟩
  have hR' : ∀ a b p q t, R a b p q t →
      (b = a + 1 ∧ p = P a ∧ q = Q a ∧ t = T a) ∨
        ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂ := by
    intro a b p q t h
    rcases hR a b p q t h with ⟨ha, hb, hp, hq, ht⟩ | ⟨ha, hb, hp, hq, ht⟩ | h'
    · left
      subst ha
      refine ⟨by omega, by rw [hp, hP0], by rw [hq, hQ0], ?_⟩
      rw [ht, hT, hP0]
      norm_num
    · left
      refine ⟨hb, by rw [hp, hP1 a ha], by rw [hq, hQ1 a ha], ?_⟩
      rw [hT, hP1 a ha, ht, hp]
    · exact Or.inr h'
  obtain ⟨hN, hp, hq, ht⟩ := PiDigits.merge P Q T R hR' 0 N p q t h
  have hI : ∀ n : ℕ, Finset.Ico 0 n = Finset.range n := by
    intro n
    ext x
    simp
  simp only [hI] at hq ht
  have hQpos : ∀ k, 0 < Q k := by
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, hQ0]
      norm_num
    · rw [hQ1 k hk]
      have : (0 : ℤ) < k := by exact_mod_cast hk
      positivity
  have hc : ∀ k : ℕ, ((∏ j ∈ Finset.range (k + 1), P j : ℤ) : ℚ) /
      ((∏ j ∈ Finset.range (k + 1), Q j : ℤ) : ℚ) =
      ((6 * k).factorial : ℚ) /
        ((3 * k).factorial * k.factorial ^ 3 * 640320 ^ (3 * k)) := by
    intro k
    have hA : ((∏ j ∈ Finset.range (k + 1), P j : ℤ) : ℚ) =
        ∏ j ∈ Finset.range k, (((6 * j + 1) * (2 * j + 1) * (6 * j + 5) : ℕ) : ℚ) := by
      rw [Finset.prod_range_succ', hP0, mul_one, Int.cast_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [hP1 (j + 1) (by omega)]
      push_cast
      ring
    have hB : ((∏ j ∈ Finset.range (k + 1), Q j : ℤ) : ℚ) =
        ∏ j ∈ Finset.range k, (((j + 1) ^ 3 * 10939058860032000 : ℕ) : ℚ) := by
      rw [Finset.prod_range_succ', hQ0, mul_one, Int.cast_prod]
      apply Finset.prod_congr rfl
      intro j _
      rw [hQ1 (j + 1) (by omega)]
      push_cast
      ring
    rw [hA, hB]
    exact PiDigits.coefficient k
  refine ⟨by rw [hq]; exact Finset.prod_pos (fun k _ => hQpos k), ?_⟩
  rw [ht, hq, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < N := Finset.mem_range.mp hk
  have hsplit : ∏ j ∈ Finset.range N, Q j =
      (∏ j ∈ Finset.range (k + 1), Q j) * ∏ j ∈ Finset.Ico (k + 1) N, Q j := by
    rw [← hI N, ← hI (k + 1),
      Finset.prod_Ico_consecutive _ (Nat.zero_le (k + 1)) (show k + 1 ≤ N by omega)]
  have hqR : ((∏ j ∈ Finset.Ico (k + 1) N, Q j : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Finset.prod_pos (fun j _ => hQpos j)).ne'
  have hterm : chudnovskyTerm k = (-1) ^ k * (13591409 + 545140134 * (k : ℚ)) *
      (((6 * k).factorial : ℚ) /
        ((3 * k).factorial * k.factorial ^ 3 * 640320 ^ (3 * k))) := by
    unfold chudnovskyTerm chudnovskyNum chudnovskyDenom
    push_cast
    ring
  rw [hterm, ← hc k, hsplit, hT, Finset.prod_range_succ P k]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_add,
    Int.cast_ofNat, Int.cast_natCast]
  rw [mul_div_mul_right _ _ hqR]
  ring

/-- `PiDigits.split` is false when a cut may lie at the end of the range or after it: then a triple
may be its own reason, and the row of zeros passes. -/
theorem PiDigits.split_needs_cut :
    ¬ ∀ R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop,
      (∀ a b p q t, R a b p q t →
        (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
        (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
          q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
        ∃ m p₁ q₁ t₁ p₂ q₂ t₂, R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂) →
      ∀ (N : ℕ) (p q t : ℤ), R 0 N p q t →
        0 < q ∧ (t : ℚ) / q = ∑ k ∈ Finset.range N, chudnovskyTerm k := by
  intro h
  have h0 := h (fun _ _ p q t => p = 0 ∧ q = 0 ∧ t = 0) (by
    intro a b p q t hz
    obtain ⟨hp, hq, ht⟩ := hz
    refine Or.inr (Or.inr ⟨b, 0, 0, 0, 0, 0, 0, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩)
    · rw [hp]; norm_num
    · rw [hq]; norm_num
    · rw [ht]; norm_num) 0 0 0 0 ⟨rfl, rfl, rfl⟩
  exact absurd h0.1 (lt_irrefl _)

/-- The assumption of `PiDigits.split` can be met for every number of terms and every rule for the
cuts. `c a b` is the place where the range from `a` up to `b` is cut; Rust takes `a + (b - a) / 2`,
and Python takes `(a + b) / 2`. -/
theorem PiDigits.split_exists (c : ℕ → ℕ → ℕ) (hc : ∀ a b, a + 1 < b → a < c a b ∧ c a b < b)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop,
      (∀ a b p q t, R a b p q t →
        (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
        (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
          q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
        ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m = c a b ∧ m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂) ∧
      ∃ p q t, R 0 N p q t := by
  obtain ⟨P, hP0, hP1⟩ : ∃ P : ℕ → ℤ, P 0 = 1 ∧
      ∀ a : ℕ, 1 ≤ a → P a = (6 * (a : ℤ) - 5) * (2 * (a : ℤ) - 1) * (6 * (a : ℤ) - 1) :=
    ⟨fun k => if k = 0 then 1 else (6 * (k : ℤ) - 5) * (2 * (k : ℤ) - 1) * (6 * (k : ℤ) - 1),
      by simp, fun a ha => by
        have h0 : a ≠ 0 := by omega
        simp [h0]⟩
  obtain ⟨Q, hQ0, hQ1⟩ : ∃ Q : ℕ → ℤ, Q 0 = 1 ∧
      ∀ a : ℕ, 1 ≤ a → Q a = (a : ℤ) ^ 3 * 10939058860032000 :=
    ⟨fun k => if k = 0 then 1 else (k : ℤ) ^ 3 * 10939058860032000,
      by simp, fun a ha => by
        have h0 : a ≠ 0 := by omega
        simp [h0]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℤ,
      ∀ a : ℕ, T a = (-1) ^ a * (P a * (13591409 + 545140134 * (a : ℤ))) :=
    ⟨fun a => (-1) ^ a * (P a * (13591409 + 545140134 * (a : ℤ))), fun a => rfl⟩
  refine ⟨fun a b p q t => a < b ∧ p = ∏ k ∈ Finset.Ico a b, P k ∧
      q = ∏ k ∈ Finset.Ico a b, Q k ∧
      t = ∑ k ∈ Finset.Ico a b,
        (∏ j ∈ Finset.Ico a k, P j) * T k * ∏ j ∈ Finset.Ico (k + 1) b, Q j, ?_,
    ⟨_, _, _, Nat.lt_of_lt_of_le Nat.zero_lt_one hN, rfl, rfl, rfl⟩⟩
  intro a b p q t h
  obtain ⟨hab, hp, hq, ht⟩ := h
  by_cases hb : b = a + 1
  · have hs : Finset.Ico a b = {a} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hs, Finset.prod_singleton] at hp
    rw [hs, Finset.prod_singleton] at hq
    rw [hs, Finset.sum_singleton] at ht
    have ht' : t = T a := by
      rw [ht, hb]
      simp
    rcases Nat.eq_zero_or_pos a with ha | ha
    · left
      refine ⟨ha, by omega, by rw [hp, ha, hP0], by rw [hq, ha, hQ0], ?_⟩
      rw [ht', hT, ha, hP0]
      norm_num
    · right
      left
      refine ⟨ha, hb, by rw [hp, hP1 a ha], by rw [hq, hQ1 a ha], ?_⟩
      rw [ht', hT, hp]
  · right
    right
    obtain ⟨ham, hmb⟩ := hc a b (by omega)
    refine ⟨c a b, _, _, _, _, _, _, rfl, hmb, ⟨ham, rfl, rfl, rfl⟩, ⟨hmb, rfl, rfl, rfl⟩,
      ?_, ?_, ?_⟩
    · rw [hp, Finset.prod_Ico_consecutive _ ham.le hmb.le]
    · rw [hq, Finset.prod_Ico_consecutive _ ham.le hmb.le]
    · rw [ht, ← Finset.sum_Ico_consecutive _ ham.le hmb.le,
        Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [← Finset.prod_Ico_consecutive Q (show k + 1 ≤ c a b by omega) hmb.le]
        ring
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [← Finset.prod_Ico_consecutive P ham.le hk.1]
        ring

/-- The first two terms, by hand: `q` is 10939058860032000, and `t` is that many times 13591409 less
`1 * 1 * 5` times 13591409 + 545140134. Both programs give this pair for two terms. -/
theorem PiDigits.split_two :
    ((10939058860032000 * 13591409 + 1 * (-1) ^ 1 * (1 * 1 * 5 * (13591409 + 545140134)) : ℤ) : ℚ) /
      ((1 * (1 ^ 3 * 10939058860032000) : ℤ) : ℚ) = ∑ k ∈ Finset.range 2, chudnovskyTerm k := by
  have h : ∀ k : ℕ, chudnovskyTerm k = (-1) ^ k * (13591409 + 545140134 * (k : ℚ)) *
      (((6 * k).factorial : ℚ) /
        ((3 * k).factorial * k.factorial ^ 3 * 640320 ^ (3 * k))) := by
    intro k
    unfold chudnovskyTerm chudnovskyNum chudnovskyDenom
    push_cast
    ring
  have h6 : (6 * 1).factorial = 720 := by
    rfl
  have h3 : (3 * 1).factorial = 6 := by
    rfl
  have h0 : chudnovskyTerm 0 = 13591409 := by
    rw [h]
    norm_num
  have h1 : chudnovskyTerm 1 = -(558731543 * 5 / 10939058860032000) := by
    rw [h, h6, h3, Nat.factorial_one]
    norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
  norm_num

/-- The size of a term of the series, with its sign written apart. -/
theorem PiDigits.term_sign (k : ℕ) :
    chudnovskyTerm k = (-1) ^ k * |chudnovskyTerm k| ∧
      |chudnovskyTerm k| = (6 * k).factorial / ((3 * k).factorial * k.factorial ^ 3 *
        640320 ^ (3 * k)) * (545140134 * k + 13591409) := by
  have h : chudnovskyTerm k = (-1) ^ k * (((6 * k).factorial : ℚ) /
      ((3 * k).factorial * k.factorial ^ 3 * 640320 ^ (3 * k)) *
        (545140134 * (k : ℚ) + 13591409)) := by
    unfold chudnovskyTerm chudnovskyNum chudnovskyDenom
    push_cast
    ring
  have hpos : (0 : ℚ) ≤ ((6 * k).factorial : ℚ) /
      ((3 * k).factorial * k.factorial ^ 3 * 640320 ^ (3 * k)) *
        (545140134 * (k : ℚ) + 13591409) := by
    positivity
  have habs : |chudnovskyTerm k| = ((6 * k).factorial : ℚ) /
      ((3 * k).factorial * k.factorial ^ 3 * 640320 ^ (3 * k)) *
        (545140134 * (k : ℚ) + 13591409) := by
    rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hpos]
  refine ⟨?_, habs⟩
  rw [habs]
  exact h

/-- Each term is smaller than the one before it by a factor below `1.9 / 10 ^ 14`. -/
theorem PiDigits.shrink (k : ℕ) :
    10 ^ 15 * |chudnovskyTerm (k + 1)| < 19 * |chudnovskyTerm k| := by
  have comb : ∀ c r s t : ℚ, 0 < c → 10 ^ 15 * (r * s) < 19 * t →
      10 ^ 15 * (c * r * s) < 19 * (c * t) := by
    intro c r s t hc h
    have h' := mul_lt_mul_of_pos_left h hc
    calc 10 ^ 15 * (c * r * s) = c * (10 ^ 15 * (r * s)) := by ring
      _ < c * (19 * t) := h'
      _ = 19 * (c * t) := by ring
  have key : ∀ x : ℚ, 0 ≤ x →
      10 ^ 15 * (((6 * x + 1) * (2 * x + 1) * (6 * x + 5)) /
        ((x + 1) ^ 3 * 10939058860032000) * (545140134 * (x + 1) + 13591409)) <
      19 * (545140134 * x + 13591409) := by
    intro x hx
    have hd : (0 : ℚ) < (x + 1) ^ 3 * 10939058860032000 := by positivity
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ hd]
    nlinarith [hx, pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]
  have h6 : (0 : ℚ) < ((6 * k).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : ℚ) < ((3 * k).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 : (0 : ℚ) < (k.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp : (0 : ℚ) < 640320 ^ (3 * k) := pow_pos (by norm_num) _
  have hc : (0 : ℚ) < ((6 * k).factorial : ℚ) /
      ((3 * k).factorial * k.factorial ^ 3 * 640320 ^ (3 * k)) :=
    div_pos h6 (mul_pos (mul_pos h3 (pow_pos h1 3)) hp)
  have hx : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := Nat.cast_succ k
  rw [(PiDigits.term_sign (k + 1)).2, (PiDigits.term_sign k).2, PiDigits.step k, hx]
  exact comb _ _ _ _ hc (key (k : ℚ) (Nat.cast_nonneg k))

/-- The size of term `N`: below `13591409 + 545140134 N` divided by `151931373056000 ^ N`, and equal
to it for `N = 0`. So each term brings more than 14 digits. -/
theorem PiDigits.term_bound (N : ℕ) :
    |chudnovskyTerm N| * 151931373056000 ^ N ≤ 13591409 + 545140134 * N := by
  have hc : ∀ n : ℕ, ((6 * n).factorial : ℚ) /
      ((3 * n).factorial * n.factorial ^ 3 * 640320 ^ (3 * n)) * 151931373056000 ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hx : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      have hr : ((6 * (k : ℚ) + 1) * (2 * (k : ℚ) + 1) * (6 * (k : ℚ) + 5)) /
          (((k : ℚ) + 1) ^ 3 * 10939058860032000) * 151931373056000 ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]
        nlinarith [hx, pow_nonneg hx 2, pow_nonneg hx 3]
      have hr0 : 0 ≤ ((6 * (k : ℚ) + 1) * (2 * (k : ℚ) + 1) * (6 * (k : ℚ) + 5)) /
          (((k : ℚ) + 1) ^ 3 * 10939058860032000) * 151931373056000 := by
        positivity
      rw [PiDigits.step k, pow_succ (151931373056000 : ℚ) k, mul_mul_mul_comm]
      have h := mul_le_mul ih hr hr0 (zero_le_one' ℚ)
      exact h.trans (le_of_eq (one_mul 1))
  have hL : (0 : ℚ) ≤ 545140134 * (N : ℚ) + 13591409 := by positivity
  have h := mul_le_mul_of_nonneg_right (hc N) hL
  rw [(PiDigits.term_sign N).2, mul_right_comm]
  refine h.trans (le_of_eq ?_)
  ring

/-- The number of terms that both programs take for `D` decimals, `D / 14 + 10`, is enough with more
than 100 digits to spare. -/
theorem PiDigits.enough (D : ℕ) : |chudnovskyTerm (D / 14 + 10)| < 1 / 10 ^ (D + 117) := by
  have key : ∀ x E A B C n : ℚ, 0 ≤ x → 0 < E → 0 < B → 0 ≤ n →
      x * C ≤ 13591409 + 545140134 * n → 1 + n * (1 / 2) ≤ B → B * A ≤ C →
      E * 10 ^ 10 ≤ A → x * E < 1 := by
    intro x E A B C n hx hE hB hn hb h1 h2 h3
    have hc : (0 : ℚ) ≤ 10 ^ 10 * B := by positivity
    refine lt_of_mul_lt_mul_right ?_ hc
    have s1 : x * ((E * 10 ^ 10) * B) ≤ x * (A * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hB.le) hx
    have s2 : x * (B * A) ≤ x * C := mul_le_mul_of_nonneg_left h2 hx
    have s3 : x * (A * B) = x * (B * A) := by ring
    have s4 : x * E * (10 ^ 10 * B) = x * ((E * 10 ^ 10) * B) := by ring
    have s5 : 13591409 + 545140134 * n < 10 ^ 10 * (1 + n * (1 / 2)) := by
      norm_num
      linarith
    have s6 : (10 : ℚ) ^ 10 * (1 + n * (1 / 2)) ≤ 10 ^ 10 * B :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    rw [s4, one_mul]
    exact lt_of_le_of_lt (s1.trans (s3.le.trans (s2.trans hb))) (lt_of_lt_of_le s5 s6)
  obtain ⟨N, hN⟩ : ∃ N, N = D / 14 + 10 := ⟨_, rfl⟩
  have hD : D + 117 + 10 ≤ 14 * N := by omega
  rw [← hN]
  have hb := PiDigits.term_bound N
  have h1 : (1 : ℚ) + (N : ℚ) * (1 / 2) ≤ (1 + 1 / 2) ^ N :=
    one_add_mul_le_pow (by norm_num) N
  have h2 : (1 + 1 / 2 : ℚ) ^ N * (10 ^ 14) ^ N ≤ 151931373056000 ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) N
  have h3 : (10 : ℚ) ^ (D + 117) * 10 ^ 10 ≤ (10 ^ 14) ^ N := by
    rw [← pow_add, ← pow_mul (10 : ℚ) 14 N]
    exact pow_le_pow_right₀ (by norm_num) hD
  have hN0 : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  have hT : (0 : ℚ) < 10 ^ (D + 117) := pow_pos (by norm_num) _
  have hB : (0 : ℚ) < (1 + 1 / 2) ^ N := pow_pos (by norm_num) _
  rw [lt_div_iff₀ hT]
  exact key _ _ _ _ _ _ (abs_nonneg _) hT hB hN0 hb h1 h2 h3

/-- The series has a sum: its terms shrink fast enough. Without this, the sum in `PiDigits.tail`
could be Lean's default value 0. -/
theorem PiDigits.summable : Summable fun k => (chudnovskyTerm k : ℝ) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
    (Filter.Eventually.of_forall fun k => ?_)
  have h' : ((10 ^ 15 * |chudnovskyTerm (k + 1)| : ℚ) : ℝ) <
      ((19 * |chudnovskyTerm k| : ℚ) : ℝ) := Rat.cast_lt.mpr (PiDigits.shrink k)
  push_cast at h'
  simp only [Real.norm_eq_abs]
  have h0 := abs_nonneg (chudnovskyTerm k : ℝ)
  have h1 := abs_nonneg (chudnovskyTerm (k + 1) : ℝ)
  norm_num at h' ⊢
  linarith

/-- What is left after `n` terms is at most twice the first term left out. -/
theorem PiDigits.rest (n : ℕ) :
    |∑' k, (chudnovskyTerm k : ℝ) - ∑ k ∈ Finset.range n, (chudnovskyTerm k : ℝ)| ≤
      2 * |(chudnovskyTerm n : ℝ)| := by
  have hstep : ∀ k : ℕ, |(chudnovskyTerm (k + 1) : ℝ)| ≤ 1 / 2 * |(chudnovskyTerm k : ℝ)| := by
    intro k
    have h' : ((10 ^ 15 * |chudnovskyTerm (k + 1)| : ℚ) : ℝ) <
        ((19 * |chudnovskyTerm k| : ℚ) : ℝ) := Rat.cast_lt.mpr (PiDigits.shrink k)
    push_cast at h'
    have h0 := abs_nonneg (chudnovskyTerm k : ℝ)
    have h1 := abs_nonneg (chudnovskyTerm (k + 1) : ℝ)
    norm_num at h' ⊢
    linarith
  have hgeo : ∀ k : ℕ, |(chudnovskyTerm (k + n) : ℝ)| ≤
      |(chudnovskyTerm n : ℝ)| * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep (k + n)
      rw [show k + 1 + n = k + n + 1 by omega]
      calc |(chudnovskyTerm (k + n + 1) : ℝ)|
          ≤ 1 / 2 * |(chudnovskyTerm (k + n) : ℝ)| := h
        _ ≤ 1 / 2 * (|(chudnovskyTerm n : ℝ)| * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = |(chudnovskyTerm n : ℝ)| * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hsum : HasSum (fun k : ℕ => (chudnovskyTerm (k + n) : ℝ))
      (∑' k, (chudnovskyTerm k : ℝ) - ∑ k ∈ Finset.range n, (chudnovskyTerm k : ℝ)) :=
    (hasSum_nat_add_iff' (f := fun k => (chudnovskyTerm k : ℝ)) n).mpr PiDigits.summable.hasSum
  have hg : HasSum (fun k : ℕ => |(chudnovskyTerm n : ℝ)| * (1 / 2 : ℝ) ^ k)
      (|(chudnovskyTerm n : ℝ)| * 2) := hasSum_geometric_two.mul_left _
  have hb : ‖∑' k : ℕ, (chudnovskyTerm (k + n) : ℝ)‖ ≤ |(chudnovskyTerm n : ℝ)| * 2 :=
    tsum_of_norm_bounded hg (fun k => by
      rw [Real.norm_eq_abs]
      exact hgeo k)
  rw [hsum.tsum_eq, Real.norm_eq_abs] at hb
  exact hb.trans (le_of_eq (mul_comm _ _))

/-- After `N` terms the sum lies between this partial sum and the next one: what is left has the
sign of the first term left out, and is smaller than it. -/
theorem PiDigits.tail (N : ℕ) :
    0 < (-1) ^ N * (∑' k, (chudnovskyTerm k : ℝ) - ∑ k ∈ Finset.range N, (chudnovskyTerm k : ℝ)) ∧
      (-1) ^ N * (∑' k, (chudnovskyTerm k : ℝ) - ∑ k ∈ Finset.range N, (chudnovskyTerm k : ℝ)) <
        |(chudnovskyTerm N : ℝ)| := by
  have hsign : ∀ n : ℕ, (-1 : ℝ) ^ n * (chudnovskyTerm n : ℝ) = |(chudnovskyTerm n : ℝ)| := by
    intro n
    have h : ((chudnovskyTerm n : ℚ) : ℝ) = (((-1) ^ n * |chudnovskyTerm n| : ℚ) : ℝ) := by
      rw [← (PiDigits.term_sign n).1]
    push_cast at h
    rcases neg_one_pow_eq_or ℝ n with h1 | h1
    · rw [h1] at h ⊢
      linarith
    · rw [h1] at h ⊢
      linarith
  have hsmall : ∀ n : ℕ, 2 * |(chudnovskyTerm (n + 1) : ℝ)| < |(chudnovskyTerm n : ℝ)| := by
    intro n
    have h' : ((10 ^ 15 * |chudnovskyTerm (n + 1)| : ℚ) : ℝ) <
        ((19 * |chudnovskyTerm n| : ℚ) : ℝ) := Rat.cast_lt.mpr (PiDigits.shrink n)
    push_cast at h'
    have h0 := abs_nonneg (chudnovskyTerm n : ℝ)
    have h1 := abs_nonneg (chudnovskyTerm (n + 1) : ℝ)
    norm_num at h'
    linarith
  have hpos : ∀ n : ℕ, 0 < (-1 : ℝ) ^ n *
      (∑' k, (chudnovskyTerm k : ℝ) - ∑ k ∈ Finset.range n, (chudnovskyTerm k : ℝ)) := by
    intro n
    have hr := PiDigits.rest (n + 1)
    rw [Finset.sum_range_succ] at hr
    have hs := hsign n
    obtain ⟨h1, h2⟩ := abs_lt.mp (lt_of_le_of_lt hr (hsmall n))
    rcases neg_one_pow_eq_or ℝ n with h | h
    · rw [h] at hs ⊢
      linarith
    · rw [h] at hs ⊢
      linarith
  refine ⟨hpos N, ?_⟩
  have h := hpos (N + 1)
  rw [Finset.sum_range_succ, pow_succ] at h
  have hs := hsign N
  rcases neg_one_pow_eq_or ℝ N with h1 | h1
  · rw [h1] at h hs ⊢
    linarith
  · rw [h1] at h hs ⊢
    linarith

/-- The constant in front of the series: Mathlib's `chudnovskySum`, which stands for one over `π`,
times `426880 * √10005` is the plain sum of the terms. -/
theorem PiDigits.constant :
    chudnovskySum * (426880 * √10005) = ∑' k, (chudnovskyTerm k : ℝ) := by
  have h0 : (0 : ℝ) < √10005 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : √(640320 : ℝ) = 8 * √10005 := by
    rw [show (640320 : ℝ) = 8 ^ 2 * 10005 by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  have h : (640320 : ℝ) ^ (3 / 2 : ℝ) = 640320 * (8 * √10005) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 640320), Real.rpow_one,
      ← Real.sqrt_eq_rpow, h1]
  have key : ∀ s S : ℝ, 0 < s →
      12 / (640320 * (8 * s)) * S * (426880 * s) = S := by
    intro s S hs
    have hA : 640320 * (8 * s) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hA]
    ring
  unfold chudnovskySum
  rw [h]
  exact key _ _ h0

/-- The sum of the terms lies between 13591408 and a half and 13591409. -/
theorem PiDigits.sum_size :
    13591408 + 1 / 2 < ∑' k, (chudnovskyTerm k : ℝ) ∧ ∑' k, (chudnovskyTerm k : ℝ) < 13591409 := by
  have h0 : chudnovskyTerm 0 = 13591409 := by
    rw [(PiDigits.term_sign 0).1, (PiDigits.term_sign 0).2]
    norm_num
  have hR : (chudnovskyTerm 0 : ℝ) = 13591409 := by
    rw [h0]
    norm_num
  have hq : |chudnovskyTerm 1| < 1 / 2 := by
    have h : 10 ^ 15 * |chudnovskyTerm 1| < 19 * |chudnovskyTerm 0| := PiDigits.shrink 0
    rw [h0, abs_of_pos (by norm_num : (0 : ℚ) < 13591409)] at h
    norm_num at h ⊢
    linarith
  have h1 : |(chudnovskyTerm 1 : ℝ)| < 1 / 2 := by
    have h : ((|chudnovskyTerm 1| : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hq
    push_cast at h
    linarith
  have t0 := (PiDigits.tail 0).2
  have t1 := (PiDigits.tail 1).2
  rw [Finset.sum_range_zero, pow_zero, hR,
    abs_of_pos (by norm_num : (0 : ℝ) < 13591409)] at t0
  rw [Finset.sum_range_one, pow_one, hR] at t1
  constructor <;> linarith

/-- Whole-number division rounds down: the result is the true quotient, or less than 1 below it.
This holds for every `n`, and for every `d` from 0 on; a division by 0 gives 0 in both readings. -/
theorem PiDigits.div_units (n d : ℤ) (hd : 0 ≤ d) :
    (n : ℝ) / d - 1 < ((n / d : ℤ) : ℝ) ∧ ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / d := by
  rcases hd.eq_or_lt with h | h
  · subst h
    simp
  · have h0 : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr h
    have h1 : ((n / d : ℤ) : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
      have h' : n / d * d ≤ n := Int.ediv_mul_le n h.ne'
      exact_mod_cast h'
    have h2 : (n : ℝ) < (((n / d : ℤ) : ℝ) + 1) * (d : ℝ) := by
      have h' : n < (n / d + 1) * d := Int.lt_ediv_add_one_mul_self n h
      exact_mod_cast h'
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ h0]
      exact h2
    · rw [le_div_iff₀ h0]
      exact h1

/-- The square root in whole numbers: `⌊√(10005 * 2 ^ (2 w))⌋` is `√10005` in units of `1 / 2 ^ w`,
or less than one unit below it. -/
theorem PiDigits.sqrt_units (w : ℕ) :
    (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℝ) ≤ √10005 * 2 ^ w ∧
      √10005 * 2 ^ w < Nat.sqrt (10005 * 2 ^ (2 * w)) + 1 := by
  have h : √10005 * 2 ^ w = √((10005 : ℝ) * 2 ^ (2 * w)) := by
    rw [mul_comm 2 w, pow_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10005),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 ^ w)]
  have hc : ((10005 * 2 ^ (2 * w) : ℕ) : ℝ) = (10005 : ℝ) * 2 ^ (2 * w) := by
    norm_num
  rw [h, ← hc]
  exact ⟨Real.nat_sqrt_le_real_sqrt, Real.real_sqrt_lt_nat_sqrt_succ⟩

/-- Dropping low bits. When `t` is at least 13591408 times `q`, and the same number `e` of low bits
is dropped from both so that `q` keeps `g` bits or more, or loses none, then the fraction `q / t`
changes by at most `2 / (13591408 * 2 ^ g)`. -/
theorem PiDigits.drop_bits (q t : ℤ) (g e : ℕ) (hq : 0 < q) (ht : 13591408 * q ≤ t)
    (he : e ≤ Nat.size q.natAbs - g) :
    |((q / 2 ^ e : ℤ) : ℝ) / ((t / 2 ^ e : ℤ) : ℝ) - (q : ℝ) / t| ≤ 2 / (13591408 * 2 ^ g) := by
  rcases Nat.eq_zero_or_pos e with h0 | h0
  · subst h0
    simp only [pow_zero, Int.ediv_one, sub_self, abs_zero]
    positivity
  · have h1 : g + e - 1 < Nat.size q.natAbs := by omega
    have h2 : 2 ^ (g + e - 1) ≤ q.natAbs := Nat.lt_size.mp h1
    have h3 : (2 : ℤ) ^ (g + e - 1) ≤ q := by
      have h : ((2 ^ (g + e - 1) : ℕ) : ℤ) ≤ (q.natAbs : ℤ) := Int.ofNat_le.mpr h2
      rw [Int.natAbs_of_nonneg hq.le] at h
      push_cast at h
      exact h
    have hs : g + e = (g + e - 1) + 1 := by omega
    have h4 : (2 : ℤ) ^ g * 2 ^ e = 2 * 2 ^ (g + e - 1) :=
      calc (2 : ℤ) ^ g * 2 ^ e = 2 ^ (g + e) := (pow_add _ _ _).symm
        _ = 2 ^ ((g + e - 1) + 1) := congrArg (fun n => (2 : ℤ) ^ n) hs
        _ = 2 * 2 ^ (g + e - 1) := pow_succ' _ _
    have hE2 : (0 : ℤ) < 2 ^ e := by positivity
    have hG2 : (1 : ℤ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
    have h5 : (2 : ℤ) ^ g * 2 ^ e ≤ 2 * q := by
      rw [h4]
      linarith
    have key : ∀ (E G : ℤ) (G' : ℝ), 0 < E → 1 ≤ G → G * E ≤ 2 * q → (G : ℝ) = G' →
        |((q / E : ℤ) : ℝ) / ((t / E : ℤ) : ℝ) - (q : ℝ) / t| ≤ 2 / (13591408 * G') := by
      intro E G G' hE hG h hG'
      have a1 : q / E * E ≤ q := Int.ediv_mul_le q hE.ne'
      have a2 : q < (q / E + 1) * E := Int.lt_ediv_add_one_mul_self q hE
      have b1 : t / E * E ≤ t := Int.ediv_mul_le t hE.ne'
      have b2 : t < (t / E + 1) * E := Int.lt_ediv_add_one_mul_self t hE
      have hEG : E ≤ G * E := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hG) hE.le]
      have hEt : E ≤ t := by linarith
      have hb : 1 ≤ t / E := Int.le_ediv_of_mul_le hE (by linarith)
      have ha : 0 ≤ q / E := Int.ediv_nonneg hq.le hE.le
      have hab : q / E ≤ t / E := Int.ediv_le_ediv hE (by linarith)
      obtain ⟨a, haq⟩ : ∃ a, a = q / E := ⟨_, rfl⟩
      obtain ⟨b, hbt⟩ : ∃ b, b = t / E := ⟨_, rfl⟩
      rw [← haq] at a1 a2 ha hab ⊢
      rw [← hbt] at b1 b2 hb hab ⊢
      have a1' : (a : ℝ) * E ≤ q := by exact_mod_cast a1
      have a2' : (q : ℝ) < (a + 1) * E := by exact_mod_cast a2
      have b1' : (b : ℝ) * E ≤ t := by exact_mod_cast b1
      have b2' : (t : ℝ) < (b + 1) * E := by exact_mod_cast b2
      have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
      have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      have hE' : (0 : ℝ) < E := by exact_mod_cast hE
      have h' : (G : ℝ) * E ≤ 2 * q := by exact_mod_cast h
      have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast hG
      have ht' : 13591408 * (q : ℝ) ≤ t := by exact_mod_cast ht
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have ht0 : (0 : ℝ) < t := by linarith
      have hb0 : (0 : ℝ) < b := by linarith
      have hG0 : (0 : ℝ) < G := by linarith
      rw [← hG']
      have e1 : (a : ℝ) / b - (q : ℝ) / t = ((a : ℝ) * t - b * q) / (b * t) :=
        div_sub_div _ _ hb0.ne' ht0.ne'
      have n1 : |(a : ℝ) * t - b * q| ≤ b * E := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · nlinarith [mul_nonneg ha' (sub_nonneg.mpr b1'),
            mul_nonneg hb0.le (sub_nonneg.mpr a2'.le)]
        · nlinarith [mul_nonneg ha' (sub_nonneg.mpr b2'.le),
            mul_nonneg hb0.le (sub_nonneg.mpr a1'),
            mul_nonneg (sub_nonneg.mpr hab') hE'.le]
      rw [e1, abs_div, abs_of_pos (mul_pos hb0 ht0),
        div_le_div_iff₀ (mul_pos hb0 ht0) (by positivity)]
      calc |(a : ℝ) * t - b * q| * (13591408 * (G : ℝ))
          ≤ b * E * (13591408 * (G : ℝ)) := mul_le_mul_of_nonneg_right n1 (by positivity)
        _ = (b * 13591408) * ((G : ℝ) * E) := by ring
        _ ≤ (b * 13591408) * (2 * q) := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = (2 * b) * (13591408 * (q : ℝ)) := by ring
        _ ≤ (2 * b) * t := mul_le_mul_of_nonneg_left ht' (by positivity)
        _ = 2 * (b * t) := by ring
    exact key (2 ^ e) (2 ^ g) (2 ^ g) hE2 hG2 h5 (by norm_num)

/-- The last calculation of both programs, in whole numbers. It gives `426880 * √10005 * q / t` in
units of `1 / 2 ^ w`, wrong by less than 1.07 units and a part that comes from the dropped bits.
With `g = w`, as in Python, the whole error is below 7.4 units; with `g = w + 64`, as in Rust, it is
below 1.1. -/
theorem PiDigits.fixed_point (q t : ℤ) (w g e : ℕ) (hq : 0 < q) (ht : 13591408 * q ≤ t) (hg : 1 ≤ g)
    (he : e ≤ Nat.size q.natAbs - g) :
    |((426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ e) / (t / 2 ^ e) : ℤ) : ℝ) -
        426880 * √10005 * ((q : ℝ) / t) * 2 ^ w| < 107 / 100 + 629 / 100 * 2 ^ w / 2 ^ g := by
  have key : ∀ X S s W v ρ r : ℝ, 0 ≤ s → s ≤ 4001 / 40 → 0 < W → 0 < v → v ≤ 1 / 2 →
      0 ≤ ρ → r ≤ 1 / 13591408 → |ρ - r| ≤ 2 / 13591408 * v → S ≤ s * W → s * W < S + 1 →
      426880 * S * ρ - 1 < X → X ≤ 426880 * S * ρ →
      |X - 426880 * s * r * W| < 107 / 100 + 629 / 100 * (W * v) := by
    intro X S s W v ρ r hs0 hs hW hv0 hv hρ0 hr hd hS1 hS2 hX1 hX2
    obtain ⟨d1, d2⟩ := abs_le.mp hd
    have hρ : ρ ≤ 2 / 13591408 := by linarith
    have hP : 0 ≤ s * W := mul_nonneg hs0 hW.le
    have hcv : 0 ≤ 2 / 13591408 * v := by positivity
    have e1 : S * ρ ≤ s * W * ρ := mul_le_mul_of_nonneg_right hS1 hρ0
    have e2 : s * W * ρ ≤ (S + 1) * ρ := mul_le_mul_of_nonneg_right hS2.le hρ0
    have m1 : s * W * (ρ - r) ≤ s * W * (2 / 13591408 * v) :=
      mul_le_mul_of_nonneg_left d2 hP
    have m2 : s * W * (-(2 / 13591408 * v)) ≤ s * W * (ρ - r) :=
      mul_le_mul_of_nonneg_left d1 hP
    have m3 : s * W * (2 / 13591408 * v) ≤ 4001 / 40 * W * (2 / 13591408 * v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hW.le) hcv
    have m4 : 0 < W * v := mul_pos hW hv0
    rw [abs_lt]
    constructor
    · nlinarith [e1, e2, m1, m2, m3, m4, hρ, hX1, hX2]
    · nlinarith [e1, e2, m1, m2, m3, m4, hρ, hX1, hX2]
  have hcn : ∀ z : ℤ, 0 ≤ z → (0 : ℝ) ≤ (z : ℝ) := fun z hz => by exact_mod_cast hz
  have hc : ∀ (S : ℕ) (a b : ℤ), ((426880 * (S : ℤ) * a : ℤ) : ℝ) / (b : ℝ) =
      426880 * (S : ℝ) * ((a : ℝ) / (b : ℝ)) := by
    intro S a b
    push_cast
    ring
  have hδ : ∀ y : ℝ, 2 / (13591408 * y) = 2 / 13591408 * (1 / y) := by
    intro y
    rw [div_mul_div_comm, mul_one]
  have hend : ∀ x y : ℝ, 629 / 100 * x / y = 629 / 100 * (x * (1 / y)) := by
    intro x y
    ring
  have hE : (0 : ℤ) < 2 ^ e := by positivity
  have ht0 : 0 < t := by linarith
  have ha : 0 ≤ q / 2 ^ e := Int.ediv_nonneg hq.le hE.le
  have hb : 0 ≤ t / 2 ^ e := Int.ediv_nonneg ht0.le hE.le
  have hd := PiDigits.drop_bits q t g e hq ht he
  obtain ⟨hs1, hs2⟩ := PiDigits.sqrt_units w
  obtain ⟨hu1, hu2⟩ := PiDigits.div_units
    (426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ e)) (t / 2 ^ e) hb
  rw [hc] at hu1 hu2
  rw [hδ] at hd
  have ht' : 13591408 * (q : ℝ) ≤ t := by exact_mod_cast ht
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have hr : (q : ℝ) / t ≤ 1 / 13591408 := by
    rw [div_le_div_iff₀ ht0' (by norm_num)]
    linarith
  have hsq : √(10005 : ℝ) ≤ 4001 / 40 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hG : (2 : ℝ) ≤ 2 ^ g := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hg
  have hv : 1 / (2 : ℝ) ^ g ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hG
  have hv0 : 0 < 1 / (2 : ℝ) ^ g := by positivity
  have hW : (0 : ℝ) < 2 ^ w := by positivity
  rw [hend]
  exact key _ _ _ _ _ _ _ (Real.sqrt_nonneg _) hsq hW hv0 hv
    (div_nonneg (hcn _ ha) (hcn _ hb)) hr hd hs1 hs2 hu1 hu2

/-- The sum of the first `D / 14 + 10` terms, put into `426880 * √10005 / sum`, gives one over
`chudnovskySum` with more than 100 digits to spare. -/
theorem PiDigits.cut_off (D : ℕ) :
    13591408 < ∑ k ∈ Finset.range (D / 14 + 10), (chudnovskyTerm k : ℝ) ∧
    |426880 * √10005 / (∑ k ∈ Finset.range (D / 14 + 10), (chudnovskyTerm k : ℝ)) -
      chudnovskySum⁻¹| < 1 / 10 ^ (D + 117) := by
  have key : ∀ S P c X T δ : ℝ, 0 < c → c < 10 ^ 8 → X * c = S → 13591408 + 1 / 2 < S →
      |S - P| < T → T < δ → δ ≤ 1 / 2 → 13591408 < P ∧ |c / P - X⁻¹| < δ := by
    intro S P c X T δ hc0 hc1 hXc hS hT hTd hd
    obtain ⟨a1, a2⟩ := abs_lt.mp hT
    have hP : 13591408 < P := by linarith
    refine ⟨hP, ?_⟩
    have hP0 : 0 < P := by linarith
    have hS0 : 0 < S := by linarith
    have hPS0 : 0 < P * S := mul_pos hP0 hS0
    have hX0 : X ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hXc
      linarith
    have hX : X⁻¹ = c / S := by
      rw [eq_div_iff hS0.ne', ← hXc, ← mul_assoc, inv_mul_cancel₀ hX0, one_mul]
    have e : c / P - c / S = c * (S - P) / (P * S) := by
      rw [div_sub_div _ _ hP0.ne' hS0.ne']
      ring
    have hm : (13591408 : ℝ) * 13591408 ≤ P * S :=
      mul_le_mul hP.le (by linarith) (by norm_num) hP0.le
    have hPS : c ≤ P * S := by
      norm_num at hm hc1
      linarith
    rw [hX, e, abs_div, abs_mul, abs_of_pos hc0, abs_of_pos hPS0, div_lt_iff₀ hPS0]
    calc c * |S - P| ≤ (P * S) * |S - P| := mul_le_mul_of_nonneg_right hPS (abs_nonneg _)
      _ < (P * S) * δ := mul_lt_mul_of_pos_left (hT.trans hTd) hPS0
      _ = δ * (P * S) := by ring
  have hE := PiDigits.enough D
  obtain ⟨N, hN⟩ : ∃ N, N = D / 14 + 10 := ⟨_, rfl⟩
  rw [← hN] at hE ⊢
  have hE' : |(chudnovskyTerm N : ℝ)| < 1 / 10 ^ (D + 117) := by
    have h : ((|chudnovskyTerm N| : ℚ) : ℝ) < ((1 / 10 ^ (D + 117) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hE
    push_cast at h
    exact h
  have hT : |∑' k, (chudnovskyTerm k : ℝ) - ∑ k ∈ Finset.range N, (chudnovskyTerm k : ℝ)| <
      |(chudnovskyTerm N : ℝ)| := by
    obtain ⟨h1, h2⟩ := PiDigits.tail N
    rcases neg_one_pow_eq_or ℝ N with h | h
    · rw [h] at h1 h2
      refine abs_lt.mpr ⟨?_, ?_⟩ <;> linarith
    · rw [h] at h1 h2
      refine abs_lt.mpr ⟨?_, ?_⟩ <;> linarith
  have h2 : (2 : ℝ) ≤ 10 ^ (D + 117) := by
    calc (2 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (D + 117) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : 1 / (10 : ℝ) ^ (D + 117) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h2
  have hs0 : (0 : ℝ) < √10005 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √(10005 : ℝ) ≤ 4001 / 40 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc0 : (0 : ℝ) < 426880 * √10005 := by positivity
  have hc1 : (426880 : ℝ) * √10005 < 10 ^ 8 := by
    norm_num
    linarith
  exact key _ _ _ _ _ _ hc0 hc1 PiDigits.constant PiDigits.sum_size.1 hT hE' hd

/-- The number that both programs reach before they change to decimals, divided by `2 ^ w`, is
closer to one over `chudnovskySum` than `1 / 10 ^ (D + 28)`. So there are 28 digits to spare after
the `D` decimals. Here `w` is the number of bits in the calculation, and `e` is how many low bits of
`q` and `t` the program drops. -/
theorem PiDigits.close (D w e : ℕ) (q t : ℤ) (hq : 0 < q)
    (ht : (t : ℚ) / q = ∑ k ∈ Finset.range (D / 14 + 10), chudnovskyTerm k)
    (hw : 2 ^ 97 * 10 ^ D ≤ 2 ^ w) (he : e ≤ Nat.size q.natAbs - w) :
    |((426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ e) / (t / 2 ^ e) : ℤ) : ℝ) / 2 ^ w -
      chudnovskySum⁻¹| < 1 / 10 ^ (D + 28) := by
  have key : ∀ X c r W I T : ℝ, 0 < W → 0 < T → 2 ^ 97 * T ≤ W →
      |X - c * r * W| < 107 / 100 + 629 / 100 * W / W →
      |c * r - I| < 1 / (10 ^ 117 * T) → |X / W - I| < 1 / (10 ^ 28 * T) := by
    intro X c r W I T hW hT hTW hf a2
    have h1 : 629 / 100 * W / W = 629 / 100 := mul_div_cancel_right₀ _ hW.ne'
    have hf' : |X - c * r * W| < 736 / 100 := by
      rw [h1] at hf
      linarith
    have hX : X / W - c * r = (X - c * r * W) / W := by
      rw [sub_div, mul_div_cancel_right₀ _ hW.ne']
    have hB : (0 : ℝ) < 2 ^ 97 * T := mul_pos (by positivity) hT
    have a1 : |X / W - c * r| < 736 / 100 / (2 ^ 97 * T) := by
      rw [hX, abs_div, abs_of_pos hW, div_lt_div_iff₀ hW hB]
      calc |X - c * r * W| * (2 ^ 97 * T) ≤ |X - c * r * W| * W :=
            mul_le_mul_of_nonneg_left hTW (abs_nonneg _)
        _ < 736 / 100 * W := mul_lt_mul_of_pos_right hf' hW
    have hδ : ∀ a b : ℝ, a / (b * T) = a / b * (1 / T) := by
      intro a b
      rw [div_mul_div_comm, mul_one]
    have hu : 0 < 1 / T := one_div_pos.mpr hT
    have hnum : (736 / 100 / 2 ^ 97 + 1 / 10 ^ 117 : ℝ) < 1 / 10 ^ 28 := by norm_num
    have hsum := mul_lt_mul_of_pos_right hnum hu
    rw [add_mul] at hsum
    rw [hδ (736 / 100) (2 ^ 97)] at a1
    rw [hδ 1 (10 ^ 117)] at a2
    rw [hδ 1 (10 ^ 28)]
    exact lt_of_le_of_lt (abs_sub_le _ (c * r) _) (lt_trans (add_lt_add a1 a2) hsum)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨c1, c2⟩ := PiDigits.cut_off D
  have htR : (t : ℝ) / q = ∑ k ∈ Finset.range (D / 14 + 10), (chudnovskyTerm k : ℝ) := by
    have h : (((t : ℚ) / q : ℚ) : ℝ) =
        ((∑ k ∈ Finset.range (D / 14 + 10), chudnovskyTerm k : ℚ) : ℝ) := by rw [ht]
    push_cast at h
    exact h
  rw [← htR] at c1 c2
  have ht' : 13591408 * q ≤ t := by
    have h := (lt_div_iff₀ hqR).mp c1
    have h' : 13591408 * q < t := by exact_mod_cast h
    exact h'.le
  have hr : 426880 * √10005 / ((t : ℝ) / q) = 426880 * √10005 * ((q : ℝ) / t) := by
    rw [div_div_eq_mul_div, mul_div_assoc]
  have hp : ∀ n : ℕ, (10 : ℝ) ^ (D + n) = 10 ^ n * 10 ^ D := by
    intro n
    rw [pow_add, mul_comm]
  rw [hr, hp 117] at c2
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at hw
      have h0 : 1 ≤ 10 ^ D := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h2 : 2 ^ 97 * 1 ≤ 2 ^ 0 := le_trans (Nat.mul_le_mul le_rfl h0) hw
      exact absurd h2 (by norm_num)
    · exact h
  have hwR : (2 : ℝ) ^ 97 * 10 ^ D ≤ 2 ^ w := by exact_mod_cast hw
  have hW : (0 : ℝ) < 2 ^ w := by positivity
  have hT : (0 : ℝ) < 10 ^ D := by positivity
  have hf := PiDigits.fixed_point q t w w e hq ht' hw1 he
  rw [hp 28]
  exact key _ _ _ _ _ _ hW hT hwR hf c2

/-- The change to decimals: to multiply the whole number `X` by `10 ^ D` and shift it right by `w`
bits is to cut off `X / 2 ^ w` after `D` decimals. -/
theorem PiDigits.to_decimal (X : ℤ) (w D : ℕ) :
    X * 10 ^ D / 2 ^ w = ⌊(X : ℝ) / 2 ^ w * 10 ^ D⌋ := by
  have h := PiDigits.div_units (X * 10 ^ D) (2 ^ w) (by positivity)
  have e : ((X * 10 ^ D : ℤ) : ℝ) / ((2 ^ w : ℤ) : ℝ) = (X : ℝ) / 2 ^ w * 10 ^ D := by
    push_cast
    exact mul_div_right_comm _ _ _
  rw [e] at h
  symm
  rw [Int.floor_eq_iff]
  exact ⟨h.2, sub_lt_iff_lt_add.mp h.1⟩

/-- Two numbers that differ by less than 1 have whole parts that differ by 1 at most. -/
theorem PiDigits.cut_one (y z : ℝ) (h : |y - z| < 1) : |⌊y⌋ - ⌊z⌋| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have y1 := Int.floor_le y
  have y2 := Int.lt_floor_add_one y
  have z1 := Int.floor_le z
  have z2 := Int.lt_floor_add_one z
  have a1 : ((⌊y⌋ : ℤ) : ℝ) < ((⌊z⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have a2 : ((⌊z⌋ : ℤ) : ℝ) < ((⌊y⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have b1 : ⌊y⌋ < ⌊z⌋ + 2 := Int.cast_lt.mp a1
  have b2 : ⌊z⌋ < ⌊y⌋ + 2 := Int.cast_lt.mp a2
  exact abs_le.mpr ⟨by linarith [Int.add_one_le_iff.mpr b2], by linarith [Int.add_one_le_iff.mpr b1]⟩

/-- Two numbers closer than `δ` have the same whole part when the part of one of them after the
point is neither below `δ` nor above `1 - δ`. -/
theorem PiDigits.cut_same (y z δ : ℝ) (h : |y - z| < δ) (h1 : δ ≤ Int.fract z)
    (h2 : Int.fract z ≤ 1 - δ) : ⌊y⌋ = ⌊z⌋ := by
  obtain ⟨a1, a2⟩ := abs_lt.mp h
  have e : ((⌊z⌋ : ℤ) : ℝ) + Int.fract z = z := Int.floor_add_fract z
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- `PiDigits.cut_same` needs its condition: `4 / 5` and `1` are closer than `1 / 4`. -/
theorem PiDigits.cut_needs_room :
    |(4 / 5 : ℝ) - 1| < 1 / 4 ∧ ⌊(4 / 5 : ℝ)⌋ ≠ ⌊(1 : ℝ)⌋ := by
  have h : ⌊(4 / 5 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [abs_lt]
    constructor <;> norm_num
  · rw [h, Int.floor_one]
    exact zero_ne_one

/-- One over `chudnovskySum` begins 3.14. This uses no fact about `π`. -/
theorem PiDigits.near : 314 / 100 < chudnovskySum⁻¹ ∧ chudnovskySum⁻¹ < 315 / 100 := by
  have key : ∀ X s : ℝ, 10002 / 100 < s → s < 10003 / 100 →
      13591408 + 1 / 2 < X * (426880 * s) → X * (426880 * s) < 13591409 →
      314 / 100 < X⁻¹ ∧ X⁻¹ < 315 / 100 := by
    intro X s a b c d
    have hs : 0 < 426880 * s := by linarith
    have hX : 0 < X := by
      by_contra hn
      have h := mul_nonneg (sub_nonneg.mpr (not_lt.mp hn)) hs.le
      nlinarith [h]
    have m1 : 0 < X * (s - 10002 / 100) := mul_pos hX (sub_pos.mpr a)
    have m2 : 0 < X * (10003 / 100 - s) := mul_pos hX (sub_pos.mpr b)
    constructor
    · rw [← one_div, lt_div_iff₀ hX]
      nlinarith [m1, d]
    · rw [← one_div, div_lt_iff₀ hX]
      nlinarith [m2, c]
  have hs1 : (10002 / 100 : ℝ) < √10005 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2 : √(10005 : ℝ) < 10003 / 100 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  obtain ⟨h1, h2⟩ := PiDigits.sum_size
  exact key chudnovskySum √10005 hs1 hs2
    (by rw [PiDigits.constant]; exact h1) (by rw [PiDigits.constant]; exact h2)

/-- **Chudnovsky's formula is not assumed, and nothing is said about `π`.** The whole number that
Python (with the library `gmpy2`) and Rust turn into text for `D` decimals is one over
`chudnovskySum`, cut off after `D` decimals, or differs from that by 1 in the last place. It holds
wherever the ranges are cut. `w`, the number of bits, must be large enough,
`2 ^ 97 * 10 ^ D ≤ 2 ^ w`. `PiDigits.bits` shows this up to 4,294,967,295 decimals for the `w` that
the programs calculate, if their 64-bit product is at most 1 too low, which is tested and not
proved. `chudnovskySum` is Mathlib's name for the sum of Chudnovsky's series with its constant in
front. `D / 14 + 10` is the number of terms, and `e` is how many low bits of `q` and `t` are
dropped: in Python as many as `q` has beyond `w`, in Rust as many as it has beyond `w + 64`. That
the programs calculate this number was read in their code and tested; it is not proved. -/
theorem PiDigits.value (R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (hR : ∀ a b p q t, R a b p q t →
      (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
      (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
        q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
      ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
        p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂)
    (D w e : ℕ) (p q t : ℤ) (h : R 0 (D / 14 + 10) p q t)
    (hw : 2 ^ 97 * 10 ^ D ≤ 2 ^ w) (he : e ≤ Nat.size q.natAbs - w) :
    |426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ e) / (t / 2 ^ e) * 10 ^ D / 2 ^ w -
      ⌊chudnovskySum⁻¹ * 10 ^ D⌋| ≤ 1 := by
  obtain ⟨hq, ht⟩ := PiDigits.split R hR (D / 14 + 10) p q t h
  have hc := PiDigits.close D w e q t hq ht hw he
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) *
      (q / 2 ^ e) / (t / 2 ^ e) := ⟨_, rfl⟩
  rw [← hX] at hc ⊢
  rw [PiDigits.to_decimal X w D]
  apply PiDigits.cut_one
  have hT : (0 : ℝ) < 10 ^ D := by positivity
  have hT2 : (0 : ℝ) < 10 ^ (D + 28) := by positivity
  have hle : (10 : ℝ) ^ D ≤ 10 ^ (D + 28) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right D 28)
  rw [← sub_mul, abs_mul, abs_of_pos hT]
  have h1 := mul_lt_mul_of_pos_right hc hT
  have h2 : 1 / (10 : ℝ) ^ (D + 28) * 10 ^ D ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hT2]
    exact hle
  exact lt_of_lt_of_le h1 h2

/-- **If Chudnovsky's formula holds**, which is the assumption `hF`: the whole number that Python
(with the library `gmpy2`) and Rust turn into text for `D` decimals is `π` cut off after `D`
decimals, or differs from that by 1 in the last place. `w`, the number of bits, must be large
enough, `2 ^ 97 * 10 ^ D ≤ 2 ^ w`. `PiDigits.bits` shows this up to 4,294,967,295 decimals for the
`w` that the programs calculate, if their 64-bit product is at most 1 too low, which is tested and
not proved. The formula is a published theorem, but Mathlib only states it and has no proof.
`PiDigits.thousand` does without the assumption, up to 1000 decimals. That the programs calculate
this number was read in their code and tested; it is not proved. -/
theorem PiDigits.program (hF : chudnovskySum = Real.pi⁻¹)
    (R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (hR : ∀ a b p q t, R a b p q t →
      (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
      (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
        q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
      ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
        p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂)
    (D w e : ℕ) (p q t : ℤ) (h : R 0 (D / 14 + 10) p q t)
    (hw : 2 ^ 97 * 10 ^ D ≤ 2 ^ w) (he : e ≤ Nat.size q.natAbs - w) :
    |426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ e) / (t / 2 ^ e) * 10 ^ D / 2 ^ w -
      ⌊Real.pi * 10 ^ D⌋| ≤ 1 := by
  have hv := PiDigits.value R hR D w e p q t h hw he
  have hpi : chudnovskySum⁻¹ = Real.pi := by
    rw [hF, inv_inv]
  rw [hpi] at hv
  exact hv

/-- **If Chudnovsky's formula holds**, which is the assumption `hF`: the whole number that Python
(with the library `gmpy2`) and Rust turn into text for `D` decimals is exactly `π` cut off after `D`
decimals, when what follows in `π` is from `1 / 10 ^ 28` to `1 - 1 / 10 ^ 28` of the last place. It
is outside these bounds only when the next 28 digits of `π` are all 0 or all 9. `w`, the number of
bits, must be large enough, `2 ^ 97 * 10 ^ D ≤ 2 ^ w`. `PiDigits.bits` shows this up to
4,294,967,295 decimals for the `w` that the programs calculate, if their 64-bit product is at most 1
too low, which is tested and not proved. That the programs calculate this number was read in their
code and tested; it is not proved. -/
theorem PiDigits.exact (hF : chudnovskySum = Real.pi⁻¹)
    (R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (hR : ∀ a b p q t, R a b p q t →
      (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
      (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
        q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
      ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
        p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂)
    (D w e : ℕ) (p q t : ℤ) (h : R 0 (D / 14 + 10) p q t)
    (hw : 2 ^ 97 * 10 ^ D ≤ 2 ^ w) (he : e ≤ Nat.size q.natAbs - w)
    (h1 : 1 / 10 ^ 28 ≤ Int.fract (Real.pi * 10 ^ D))
    (h2 : Int.fract (Real.pi * 10 ^ D) ≤ 1 - 1 / 10 ^ 28) :
    426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ e) / (t / 2 ^ e) * 10 ^ D / 2 ^ w =
      ⌊Real.pi * 10 ^ D⌋ := by
  obtain ⟨hq, ht⟩ := PiDigits.split R hR (D / 14 + 10) p q t h
  have hc := PiDigits.close D w e q t hq ht hw he
  have hpi : chudnovskySum⁻¹ = Real.pi := by
    rw [hF, inv_inv]
  rw [hpi] at hc
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) *
      (q / 2 ^ e) / (t / 2 ^ e) := ⟨_, rfl⟩
  rw [← hX] at hc ⊢
  rw [PiDigits.to_decimal X w D]
  have hT : (0 : ℝ) < 10 ^ D := by positivity
  have h3 := mul_lt_mul_of_pos_right hc hT
  have h4 : 1 / (10 : ℝ) ^ (D + 28) * 10 ^ D = 1 / 10 ^ 28 := by
    rw [pow_add (10 : ℝ) D 28, div_mul_eq_mul_div,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [h4] at h3
  have h5 : |(X : ℝ) / 2 ^ w * 10 ^ D - Real.pi * 10 ^ D| < 1 / 10 ^ 28 := by
    rw [← sub_mul, abs_mul, abs_of_pos hT]
    exact h3
  exact PiDigits.cut_same _ _ _ h5 h1 h2

/-- The bound on `e` is needed. A program that drops all bits of `q` writes 0 for no decimals at
all, whatever `q`, `t` and `w` are. One over `chudnovskySum` and `π` both give 3. -/
theorem PiDigits.needs_shift (q t : ℤ) (w : ℕ) (hq : 0 ≤ q) :
    426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ Nat.size q.natAbs) /
        (t / 2 ^ Nat.size q.natAbs) * 10 ^ 0 / 2 ^ w = 0 ∧
      ⌊chudnovskySum⁻¹ * 10 ^ 0⌋ = 3 ∧ ⌊Real.pi * 10 ^ 0⌋ = 3 := by
  have h2 : q < 2 ^ Nat.size q.natAbs := by
    have h : ((q.natAbs : ℕ) : ℤ) < ((2 ^ Nat.size q.natAbs : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr (Nat.size_le.mp le_rfl)
    rw [Int.natAbs_of_nonneg hq] at h
    push_cast at h
    exact h
  have h3 : q / 2 ^ Nat.size q.natAbs = 0 := Int.ediv_eq_zero_of_lt hq h2
  obtain ⟨n1, n2⟩ := PiDigits.near
  have p1 := Real.pi_gt_three
  have p2 := Real.pi_lt_d2
  refine ⟨?_, ?_, ?_⟩
  · simp only [h3, mul_zero, Int.zero_ediv, zero_mul]
  · rw [pow_zero, mul_one]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · rw [pow_zero, mul_one]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      norm_num at p2 ⊢
      linarith

/-- The bound on `w` is needed. With no bits after the point, 2 decimals come out as 300 in place of
314, whatever `q` and `t` the program has for its 10 terms. -/
theorem PiDigits.needs_bits (q t : ℤ) (hq : 0 < q)
    (ht : (t : ℚ) / q = ∑ k ∈ Finset.range (2 / 14 + 10), chudnovskyTerm k) :
    426880 * (Nat.sqrt (10005 * 2 ^ (2 * 0)) : ℤ) * (q / 2 ^ 0) / (t / 2 ^ 0) * 10 ^ 2 / 2 ^ 0 =
        300 ∧
      ⌊chudnovskySum⁻¹ * 10 ^ 2⌋ = 314 ∧ ⌊Real.pi * 10 ^ 2⌋ = 314 := by
  have key : ∀ N : ℕ, N = 10 →
      (t : ℚ) / q = ∑ k ∈ Finset.range N, chudnovskyTerm k →
      13591408 < ∑ k ∈ Finset.range N, (chudnovskyTerm k : ℝ) →
      13591408 * q < t ∧ t < 13591409 * q := by
    intro N hN h c1
    have htR : (t : ℝ) / q = ∑ k ∈ Finset.range N, (chudnovskyTerm k : ℝ) := by
      have h' : (((t : ℚ) / q : ℚ) : ℝ) =
          ((∑ k ∈ Finset.range N, chudnovskyTerm k : ℚ) : ℝ) := by rw [h]
      push_cast at h'
      exact h'
    have hpow : (-1 : ℝ) ^ N = 1 := by
      rw [hN]
      norm_num
    have t1 := (PiDigits.tail N).1
    rw [hpow, one_mul] at t1
    have s := PiDigits.sum_size.2
    rw [← htR] at c1 t1
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have c2 : (t : ℝ) / q < 13591409 := by linarith
    have a := (lt_div_iff₀ hqR).mp c1
    have b := (div_lt_iff₀ hqR).mp c2
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  obtain ⟨b1, b2⟩ := key _ (by norm_num) ht (PiDigits.cut_off 2).1
  have ht0 : 0 < t := by linarith
  have hs : Nat.sqrt (10005 * 2 ^ (2 * 0)) = 100 := by
    have h1 : Nat.sqrt (10005 * 2 ^ (2 * 0)) < 101 := Nat.sqrt_lt.mpr (by norm_num)
    have h2 : 100 ≤ Nat.sqrt (10005 * 2 ^ (2 * 0)) := Nat.le_sqrt.mpr (by norm_num)
    exact le_antisymm (Nat.le_of_lt_succ h1) h2
  have h3 : 42688000 * q / t = 3 := by
    have l : 3 ≤ 42688000 * q / t := Int.le_ediv_of_mul_le ht0 (by linarith)
    have u : 42688000 * q / t < 4 := Int.ediv_lt_of_lt_mul ht0 (by linarith)
    exact le_antisymm (by linarith) l
  have e : 426880 * ((100 : ℕ) : ℤ) * (q / 2 ^ 0) / (t / 2 ^ 0) = 3 := by
    simp only [pow_zero, Int.ediv_one]
    rw [show 426880 * ((100 : ℕ) : ℤ) * q = 42688000 * q by push_cast; ring]
    exact h3
  obtain ⟨n1, n2⟩ := PiDigits.near
  have p1 : (314 / 100 : ℝ) < Real.pi := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d2
  have p2 : Real.pi < (315 / 100 : ℝ) := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, e]
    norm_num
  · refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith

/-- The series for an angle from its tangent `1 / x`, added in pairs: one piece with a plus and one
with a minus. After `n` pairs it is wrong by at most `1 / x ^ (4 n)`. -/
theorem PiDigits.arctan_pairs (x n : ℕ) (hx : 2 ≤ x) :
    |Real.arctan (x : ℝ)⁻¹ - ∑ j ∈ Finset.range n, (1 / ((4 * j + 1) * (x : ℝ) ^ (4 * j + 1)) -
      1 / ((4 * j + 3) * (x : ℝ) ^ (4 * j + 3)))| ≤ 1 / (x : ℝ) ^ (4 * n) := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (x : ℝ)⁻¹ := ⟨_, rfl⟩
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hy0 : 0 < y := by
    rw [hy]
    exact inv_pos.mpr hx0
  have hy1 : y ≤ 1 / 2 := by
    rw [hy, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hx'
  have hyn : ‖y‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hy0]
    linarith
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ,
      ∀ k : ℕ, f k = (-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) :=
    ⟨fun k => (-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ), fun _ => rfl⟩
  have hs : HasSum f (Real.arctan y) := by
    have hfe : f = fun k : ℕ => (-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) :=
      funext hf
    rw [hfe]
    exact Real.hasSum_arctan hyn
  have key : ∀ S a b u v : ℝ,
      S + (1 / (a * u) - 1 / (b * v)) = S + 1 * u⁻¹ / a + -1 * v⁻¹ / b := by
    intro S a b u v
    simp only [one_div, mul_inv]
    ring
  have hpart : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / ((4 * j + 1) * (x : ℝ) ^ (4 * j + 1)) -
      1 / ((4 * j + 3) * (x : ℝ) ^ (4 * j + 3))) = ∑ k ∈ Finset.range (2 * m), f k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by
        rw [pow_mul]
        norm_num
      have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, h1]
        norm_num
      have hc1 : ((4 * m + 1 : ℕ) : ℝ) = 4 * (m : ℝ) + 1 := by norm_num
      have hc3 : ((4 * m + 3 : ℕ) : ℝ) = 4 * (m : ℝ) + 3 := by norm_num
      rw [Finset.sum_range_succ _ m, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Finset.sum_range_succ _ (2 * m + 1), Finset.sum_range_succ _ (2 * m),
        hf (2 * m), hf (2 * m + 1), h1, h2, hy,
        show 2 * (2 * m) + 1 = 4 * m + 1 by ring,
        show 2 * (2 * m + 1) + 1 = 4 * m + 3 by ring, inv_pow, inv_pow, hc1, hc3]
      exact key _ _ _ _ _
  have hbound : ∀ k : ℕ, ‖f (k + 2 * n)‖ ≤ y ^ (4 * n) * (1 / 2) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hd : (1 : ℝ) ≤ ((2 * (k + 2 * n) + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hd0 : (0 : ℝ) < ((2 * (k + 2 * n) + 1 : ℕ) : ℝ) := by linarith
    have hp : 0 < y ^ (2 * (k + 2 * n) + 1) := pow_pos hy0 _
    have h1 : y ^ k ≤ 1 := pow_le_one₀ hy0.le (by linarith)
    have h2 : y ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_le_pow_left₀ hy0.le hy1 _
    have habs : ‖f (k + 2 * n)‖ =
        y ^ (2 * (k + 2 * n) + 1) / ((2 * (k + 2 * n) + 1 : ℕ) : ℝ) := by
      rw [Real.norm_eq_abs, hf, abs_div, abs_mul, abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos hp, abs_of_pos hd0]
    rw [habs]
    calc y ^ (2 * (k + 2 * n) + 1) / ((2 * (k + 2 * n) + 1 : ℕ) : ℝ)
        ≤ y ^ (2 * (k + 2 * n) + 1) := div_le_self hp.le hd
      _ = y ^ (4 * n) * (y ^ k * y ^ (k + 1)) := by ring
      _ ≤ y ^ (4 * n) * (1 * (1 / 2 : ℝ) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (pow_nonneg hy0.le _) zero_le_one) (pow_nonneg hy0.le _)
      _ = y ^ (4 * n) * (1 / 2) * (1 / 2 : ℝ) ^ k := by ring
  have ht : HasSum (fun k : ℕ => f (k + 2 * n))
      (Real.arctan y - ∑ k ∈ Finset.range (2 * n), f k) :=
    (hasSum_nat_add_iff' (f := f) (2 * n)).mpr hs
  have hg : HasSum (fun k : ℕ => y ^ (4 * n) * (1 / 2) * (1 / 2 : ℝ) ^ k)
      (y ^ (4 * n) * (1 / 2) * 2) := hasSum_geometric_two.mul_left _
  have hb : ‖∑' k : ℕ, f (k + 2 * n)‖ ≤ y ^ (4 * n) * (1 / 2) * 2 :=
    tsum_of_norm_bounded hg hbound
  rw [ht.tsum_eq, Real.norm_eq_abs] at hb
  have hlast : 1 / (x : ℝ) ^ (4 * n) = y ^ (4 * n) := by
    rw [hy, inv_pow, one_div]
  rw [hpart n, ← hy, hlast]
  linarith

/-- Rounding down: a sum of fractions `a k / b k`, each taken in whole units of `1 / M` and rounded
down, is too small by less than one unit for each piece. -/
theorem PiDigits.round_down (a b : ℕ → ℕ) (M n : ℕ) :
    ((∑ k ∈ Finset.range n, a k * M / b k : ℕ) : ℝ) ≤
        (∑ k ∈ Finset.range n, (a k : ℝ) / b k) * M ∧
      (∑ k ∈ Finset.range n, (a k : ℝ) / b k) * M ≤
        ((∑ k ∈ Finset.range n, a k * M / b k : ℕ) : ℝ) + n := by
  have key0 : ∀ z y : ℕ, ((z / y : ℕ) : ℝ) ≤ (z : ℝ) / y ∧
      (z : ℝ) / y ≤ ((z / y : ℕ) : ℝ) + 1 := by
    intro z y
    rcases Nat.eq_zero_or_pos y with h | h
    · subst h
      simp
    · have h0 : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr h
      have h1 : z / y * y ≤ z := Nat.div_mul_le_self z y
      have h2 : z < (z / y + 1) * y :=
        (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
      have h1' : ((z / y : ℕ) : ℝ) * (y : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
      have h2' : (z : ℝ) < (((z / y : ℕ) : ℝ) + 1) * (y : ℝ) := by exact_mod_cast h2
      constructor
      · rw [le_div_iff₀ h0]
        exact h1'
      · rw [div_le_iff₀ h0]
        exact h2'.le
  have key : ∀ x y : ℕ, ((x * M / y : ℕ) : ℝ) ≤ (x : ℝ) / y * M ∧
      (x : ℝ) / y * M ≤ ((x * M / y : ℕ) : ℝ) + 1 := by
    intro x y
    have e : (x : ℝ) / y * M = ((x * M : ℕ) : ℝ) / y := by
      rw [Nat.cast_mul]
      exact div_mul_eq_mul_div _ _ _
    rw [e]
    exact key0 (x * M) y
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨k1, k2⟩ := key (a n) (b n)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add,
      Nat.cast_one, add_mul]
    constructor <;> linarith

/-- `π` from Machin's formula in whole numbers, without Chudnovsky's formula: `M` is the unit, such
as `10 ^ 1070`, and every division is rounded down. After `n` pairs of pieces for `1 / 5` and `m`
pairs for `1 / 239`, the result is wrong by at most `16 n + 4 m` units for the rounding, and by the
rest of the two series. -/
theorem PiDigits.machin (M n m : ℕ) :
    |Real.pi * M - (16 * (((∑ j ∈ Finset.range n, M / ((4 * j + 1) * 5 ^ (4 * j + 1)) : ℕ) : ℝ) -
        ((∑ j ∈ Finset.range n, M / ((4 * j + 3) * 5 ^ (4 * j + 3)) : ℕ) : ℝ)) -
      4 * (((∑ j ∈ Finset.range m, M / ((4 * j + 1) * 239 ^ (4 * j + 1)) : ℕ) : ℝ) -
        ((∑ j ∈ Finset.range m, M / ((4 * j + 3) * 239 ^ (4 * j + 3)) : ℕ) : ℝ)))| ≤
      16 * (n + (M : ℝ) / 5 ^ (4 * n)) + 4 * (m + (M : ℝ) / 239 ^ (4 * m)) := by
  have key0 : ∀ T A B a b k W E : ℝ, 0 ≤ W → |T - (A - B)| ≤ E → a ≤ A * W → A * W ≤ a + k →
      b ≤ B * W → B * W ≤ b + k → |T * W - (a - b)| ≤ k + W * E := by
    intro T A B a b k W E hW h a1 a2 b1 b2
    obtain ⟨c1, c2⟩ := abs_le.mp h
    have d1 := mul_le_mul_of_nonneg_right c1 hW
    have d2 := mul_le_mul_of_nonneg_right c2 hW
    rw [abs_le]
    constructor
    · nlinarith [d1, d2, a1, a2, b1, b2]
    · nlinarith [d1, d2, a1, a2, b1, b2]
  have fin : ∀ P T U W u v E F : ℝ, 4 * T - U = P / 4 → |T * W - u| ≤ E → |U * W - v| ≤ F →
      |P * W - (16 * u - 4 * v)| ≤ 16 * E + 4 * F := by
    intro P T U W u v E F h h1 h2
    have hP : P = 16 * T - 4 * U := by linarith
    obtain ⟨c1, c2⟩ := abs_le.mp h1
    obtain ⟨d1, d2⟩ := abs_le.mp h2
    have e : P * W = 16 * (T * W) - 4 * (U * W) := by
      rw [hP]
      ring
    rw [e, abs_le]
    constructor
    · linarith
    · linarith
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have key : ∀ (x k : ℕ) (y : ℝ), 2 ≤ x → (x : ℝ) = y →
      |Real.arctan y⁻¹ * M -
        (((∑ j ∈ Finset.range k, M / ((4 * j + 1) * x ^ (4 * j + 1)) : ℕ) : ℝ) -
          ((∑ j ∈ Finset.range k, M / ((4 * j + 3) * x ^ (4 * j + 3)) : ℕ) : ℝ))| ≤
        k + (M : ℝ) / y ^ (4 * k) := by
    intro x k y hx hy
    subst hy
    have h := PiDigits.arctan_pairs x k hx
    have r : ∀ (c : ℕ) (d : ℝ), (c : ℝ) = d →
        ((∑ j ∈ Finset.range k, M / ((4 * j + c) * x ^ (4 * j + c)) : ℕ) : ℝ) ≤
          (∑ j ∈ Finset.range k, 1 / ((4 * (j : ℝ) + d) * (x : ℝ) ^ (4 * j + c))) * M ∧
        (∑ j ∈ Finset.range k, 1 / ((4 * (j : ℝ) + d) * (x : ℝ) ^ (4 * j + c))) * M ≤
          ((∑ j ∈ Finset.range k, M / ((4 * j + c) * x ^ (4 * j + c)) : ℕ) : ℝ) + k := by
      intro c d hd
      subst hd
      have h := PiDigits.round_down (fun _ => 1) (fun j => (4 * j + c) * x ^ (4 * j + c)) M k
      have e : ∑ j ∈ Finset.range k, 1 / ((4 * (j : ℝ) + (c : ℝ)) * (x : ℝ) ^ (4 * j + c)) =
          ∑ j ∈ Finset.range k,
            ((1 : ℕ) : ℝ) / (((4 * j + c) * x ^ (4 * j + c) : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      rw [e]
      simpa only [one_mul] using h
    rw [Finset.sum_sub_distrib] at h
    obtain ⟨a1, a2⟩ := r 1 1 (by norm_num)
    obtain ⟨b1, b2⟩ := r 3 3 (by norm_num)
    have h5 := key0 _ _ _ _ _ _ _ _ hM h a1 a2 b1 b2
    rw [mul_one_div] at h5
    exact h5
  have h5 := key 5 n 5 (by norm_num) (by norm_num)
  have h239 := key 239 m 239 (by norm_num) (by norm_num)
  exact fin _ _ _ _ _ _ _ _ Real.four_mul_arctan_inv_5_sub_arctan_inv_239 h5 h239

/-- The sum of the Chudnovsky terms in whole units of `1 / Z`, every division rounded down: after
`n` pairs of terms it is wrong by at most `n` units and twice the first term left out. -/
theorem PiDigits.sum_units (Z n : ℕ) :
    |(∑' k, (chudnovskyTerm k : ℝ)) * Z -
      (((∑ j ∈ Finset.range n, (6 * (2 * j)).factorial * (545140134 * (2 * j) + 13591409) * Z /
          ((3 * (2 * j)).factorial * (2 * j).factorial ^ 3 * 640320 ^ (3 * (2 * j))) : ℕ) : ℝ) -
        ((∑ j ∈ Finset.range n,
          (6 * (2 * j + 1)).factorial * (545140134 * (2 * j + 1) + 13591409) * Z /
            ((3 * (2 * j + 1)).factorial * (2 * j + 1).factorial ^ 3 *
              640320 ^ (3 * (2 * j + 1))) : ℕ) : ℝ))| ≤
      n + 2 * |(chudnovskyTerm (2 * n) : ℝ)| * Z := by
  have key0 : ∀ T A B a b k W E : ℝ, 0 ≤ W → |T - (A - B)| ≤ E → a ≤ A * W → A * W ≤ a + k →
      b ≤ B * W → B * W ≤ b + k → |T * W - (a - b)| ≤ k + E * W := by
    intro T A B a b k W E hW h a1 a2 b1 b2
    obtain ⟨c1, c2⟩ := abs_le.mp h
    have d1 := mul_le_mul_of_nonneg_right c1 hW
    have d2 := mul_le_mul_of_nonneg_right c2 hW
    have e : (T - (A - B)) * W = T * W - (A * W - B * W) := by ring
    have e' : -E * W = -(E * W) := by ring
    rw [e, e'] at d1
    rw [e] at d2
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hpair : ∀ f g : ℕ → ℝ, (∀ k, f k = (-1 : ℝ) ^ k * g k) → ∀ m : ℕ,
      ∑ k ∈ Finset.range (2 * m), f k =
        ∑ j ∈ Finset.range m, g (2 * j) - ∑ j ∈ Finset.range m, g (2 * j + 1) := by
    intro f g hf m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by
        rw [pow_mul]
        norm_num
      have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, h1]
        norm_num
      have e1 : f (2 * m) = g (2 * m) := by
        rw [hf, h1, one_mul]
      have e2 : f (2 * m + 1) = -g (2 * m + 1) := by
        rw [hf, h2, neg_one_mul]
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Finset.sum_range_succ _ (2 * m + 1), Finset.sum_range_succ _ (2 * m), ih, e1, e2,
        Finset.sum_range_succ (fun j => g (2 * j)) m,
        Finset.sum_range_succ (fun j => g (2 * j + 1)) m]
      ring
  have hcast : ∀ (k N M : ℕ), chudnovskyTerm k = (-1) ^ k * ((N : ℚ) / (M : ℚ)) →
      (chudnovskyTerm k : ℝ) = (-1 : ℝ) ^ k * ((N : ℝ) / (M : ℝ)) := by
    intro k N M h
    rw [h]
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_div,
      Rat.cast_natCast]
  have hterm : ∀ k : ℕ, (chudnovskyTerm k : ℝ) = (-1 : ℝ) ^ k *
      ((((6 * k).factorial * (545140134 * k + 13591409) : ℕ) : ℝ) /
        (((3 * k).factorial * k.factorial ^ 3 * 640320 ^ (3 * k) : ℕ) : ℝ)) := by
    intro k
    apply hcast
    rw [(PiDigits.term_sign k).1, (PiDigits.term_sign k).2]
    push_cast
    ring
  have hs : ∑ k ∈ Finset.range (2 * n), (chudnovskyTerm k : ℝ) =
      ∑ j ∈ Finset.range n,
        (((6 * (2 * j)).factorial * (545140134 * (2 * j) + 13591409) : ℕ) : ℝ) /
          (((3 * (2 * j)).factorial * (2 * j).factorial ^ 3 * 640320 ^ (3 * (2 * j)) : ℕ) : ℝ) -
      ∑ j ∈ Finset.range n,
        (((6 * (2 * j + 1)).factorial * (545140134 * (2 * j + 1) + 13591409) : ℕ) : ℝ) /
          (((3 * (2 * j + 1)).factorial * (2 * j + 1).factorial ^ 3 *
            640320 ^ (3 * (2 * j + 1)) : ℕ) : ℝ) :=
    hpair (fun k => (chudnovskyTerm k : ℝ))
      (fun k => (((6 * k).factorial * (545140134 * k + 13591409) : ℕ) : ℝ) /
        (((3 * k).factorial * k.factorial ^ 3 * 640320 ^ (3 * k) : ℕ) : ℝ)) hterm n
  have hrest := PiDigits.rest (2 * n)
  rw [hs] at hrest
  obtain ⟨a1, a2⟩ := PiDigits.round_down
    (fun j => (6 * (2 * j)).factorial * (545140134 * (2 * j) + 13591409))
    (fun j => (3 * (2 * j)).factorial * (2 * j).factorial ^ 3 * 640320 ^ (3 * (2 * j))) Z n
  obtain ⟨b1, b2⟩ := PiDigits.round_down
    (fun j => (6 * (2 * j + 1)).factorial * (545140134 * (2 * j + 1) + 13591409))
    (fun j => (3 * (2 * j + 1)).factorial * (2 * j + 1).factorial ^ 3 *
      640320 ^ (3 * (2 * j + 1))) Z n
  exact key0 _ _ _ _ _ _ _ _ (Nat.cast_nonneg Z) hrest a1 a2 b1 b2

/-- Lean's `π` in units of `1 / 10 ^ 1070`, to within 7000 units: `PiDigits.machin` with 390 pairs
for `1 / 5` and 115 pairs for `1 / 239`. The number is written as what is added less what is taken
away, so that it is a whole number from 0 on. -/
theorem PiDigits.pi_units :
    |Real.pi * 10 ^ 1070 -
      (((16 * (∑ j ∈ Finset.range 390, 10 ^ 1070 / ((4 * j + 1) * 5 ^ (4 * j + 1))) +
        4 * (∑ j ∈ Finset.range 115, 10 ^ 1070 / ((4 * j + 3) * 239 ^ (4 * j + 3)))) -
      (16 * (∑ j ∈ Finset.range 390, 10 ^ 1070 / ((4 * j + 3) * 5 ^ (4 * j + 3))) +
        4 * (∑ j ∈ Finset.range 115, 10 ^ 1070 / ((4 * j + 1) * 239 ^ (4 * j + 1)))) : ℕ) : ℝ)| ≤ 7000 := by
  have key : ∀ (A B C D : ℕ) (P W E : ℝ), 7000 ≤ P * W →
      |P * W - (16 * ((A : ℝ) - (B : ℝ)) - 4 * ((C : ℝ) - (D : ℝ)))| ≤ E → E ≤ 7000 →
      |P * W - (((16 * A + 4 * D) - (16 * B + 4 * C) : ℕ) : ℝ)| ≤ 7000 := by
    intro A B C D P W E h0 h hE
    obtain ⟨h1, h2⟩ := abs_le.mp h
    have hle : 16 * B + 4 * C ≤ 16 * A + 4 * D := by
      have h4 : ((16 * B + 4 * C : ℕ) : ℝ) ≤ ((16 * A + 4 * D : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_le.mp h4
    rw [Nat.cast_sub hle]
    push_cast
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have gen : ∀ (M : ℕ) (T : ℝ), (M : ℝ) = T → 7000 ≤ Real.pi * T →
      16 * (((390 : ℕ) : ℝ) + T / 5 ^ (4 * 390)) +
        4 * (((115 : ℕ) : ℝ) + T / 239 ^ (4 * 115)) ≤ 7000 →
      |Real.pi * T -
        (((16 * (∑ j ∈ Finset.range 390, M / ((4 * j + 1) * 5 ^ (4 * j + 1))) +
          4 * (∑ j ∈ Finset.range 115, M / ((4 * j + 3) * 239 ^ (4 * j + 3)))) -
        (16 * (∑ j ∈ Finset.range 390, M / ((4 * j + 3) * 5 ^ (4 * j + 3))) +
          4 * (∑ j ∈ Finset.range 115, M / ((4 * j + 1) * 239 ^ (4 * j + 1)))) : ℕ) : ℝ)| ≤
        7000 := by
    intro M T hT h1 h2
    subst hT
    exact key _ _ _ _ _ _ _ h1 (PiDigits.machin M 390 115) h2
  have hc : ∀ k : ℕ, ((10 ^ k : ℕ) : ℝ) = (10 : ℝ) ^ k := by
    intro k
    simp
  have hpi : ∀ T : ℝ, 10 ^ 4 ≤ T → 7000 ≤ Real.pi * T := by
    intro T h
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sub_nonneg.mpr h),
      Real.pi_gt_three]
  have pw : ∀ (x y : ℝ) (a b n k l : ℕ), 0 ≤ x → x ^ a ≤ y ^ b → k = a * n → l = b * n →
      x ^ k ≤ y ^ l := by
    intro x y a b n k l hx h hk hl
    subst hk
    subst hl
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hx a) h n
  have fin : ∀ u v : ℝ, u ≤ 1 → v ≤ 1 →
      16 * (((390 : ℕ) : ℝ) + u) + 4 * (((115 : ℕ) : ℝ) + v) ≤ 7000 := by
    intro u v hu hv
    push_cast
    linarith
  have b0 : (10 : ℝ) ^ 4 ≤ 10 ^ 1070 :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b1 : (10 : ℝ) ^ 1070 ≤ 5 ^ (4 * 390) :=
    pw 10 5 107 156 10 1070 (4 * 390) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 : (10 : ℝ) ^ 1070 ≤ 239 ^ (4 * 115) :=
    pw 10 239 107 46 10 1070 (4 * 115) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p1 : (0 : ℝ) < 5 ^ (4 * 390) := pow_pos (by norm_num) _
  have p2 : (0 : ℝ) < 239 ^ (4 * 115) := pow_pos (by norm_num) _
  have h := gen (10 ^ 1070) (10 ^ 1070) (hc 1070) (hpi _ b0)
    (fin _ _ ((div_le_one p1).mpr b1) ((div_le_one p2).mpr b2))
  exact h

/-- What is left out after 86 terms of the series is below one unit of `1 / 10 ^ 1100`. This is the
last part of the bound in `PiDigits.sum_units` for 43 pairs. -/
theorem PiDigits.last_term : 2 * |(chudnovskyTerm (2 * 43) : ℝ)| * (10 ^ 1100 : ℕ) ≤ 1 := by
  have alg : ∀ x A B : ℝ, 0 ≤ x → 0 ≤ A → A * 10 ≤ B → x * B < 1 → 2 * x * A ≤ 1 := by
    intro x A B hx hA h1 h2
    nlinarith [mul_le_mul_of_nonneg_left h1 hx, mul_nonneg hx hA]
  have key : ∀ N a b : ℕ, |chudnovskyTerm N| < 1 / 10 ^ b → a + 1 ≤ b →
      2 * |(chudnovskyTerm N : ℝ)| * (10 ^ a : ℕ) ≤ 1 := by
    intro N a b h hab
    have h' : ((|chudnovskyTerm N| : ℚ) : ℝ) < ((1 / 10 ^ b : ℚ) : ℝ) := Rat.cast_lt.mpr h
    push_cast at h'
    have hb : (0 : ℝ) < 10 ^ b := pow_pos (by norm_num) _
    have ha : (0 : ℝ) < 10 ^ a := pow_pos (by norm_num) _
    have h1 : |(chudnovskyTerm N : ℝ)| * 10 ^ b < 1 := (lt_div_iff₀ hb).mp h'
    have h2 : (10 : ℝ) ^ (a + 1) ≤ 10 ^ b := pow_le_pow_right₀ (by norm_num) hab
    rw [pow_succ] at h2
    have hc : ((10 ^ a : ℕ) : ℝ) = (10 : ℝ) ^ a := by simp
    rw [hc]
    exact alg _ _ _ (abs_nonneg _) ha.le h2 h1
  have h := PiDigits.enough 1077
  have hN : (1077 / 14 + 10 : ℕ) = 2 * 43 := by norm_num
  rw [hN] at h
  exact key (2 * 43) 1100 (1077 + 117) h (by norm_num)

/-- A bound as in `PiDigits.sum_units`, for the two sums `a` and `b` joined into the one whole
number `a - b`. The numbers are letters here, so that no large number gets in the way;
`PiDigits.series_units` puts them in. -/
theorem PiDigits.join_units (S x : ℝ) (Z n a b : ℕ) (hab : b ≤ a)
    (h : |S * Z - ((a : ℝ) - b)| ≤ n + x * Z) (hx : x * Z ≤ 1) :
    |S * Z - ((a - b : ℕ) : ℝ)| ≤ n + 1 := by
  rw [Nat.cast_sub hab]
  exact h.trans (by linarith)

/-- The sum of the Chudnovsky terms in units of `1 / 10 ^ 1100`, to within 44 units:
`PiDigits.sum_units` with 43 pairs of terms, put into `PiDigits.join_units` with
`PiDigits.last_term`. -/
theorem PiDigits.series_units :
    |(∑' k, (chudnovskyTerm k : ℝ)) * 10 ^ 1100 -
      (((∑ j ∈ Finset.range 43, (6 * (2 * j)).factorial * (545140134 * (2 * j) + 13591409) *
        10 ^ 1100 / ((3 * (2 * j)).factorial * (2 * j).factorial ^ 3 * 640320 ^ (3 * (2 * j)))) -
      (∑ j ∈ Finset.range 43, (6 * (2 * j + 1)).factorial * (545140134 * (2 * j + 1) + 13591409) *
        10 ^ 1100 / ((3 * (2 * j + 1)).factorial * (2 * j + 1).factorial ^ 3 * 640320 ^ (3 * (2 * j + 1)))) : ℕ) : ℝ)| ≤ 44 := by
  have key : ∀ (a b Z : ℕ) (S x : ℝ), 13591408 + 1 / 2 < S → (1 : ℝ) ≤ (Z : ℝ) →
      |S * Z - ((a : ℝ) - (b : ℝ))| ≤ ((43 : ℕ) : ℝ) + x * Z → x * Z ≤ 1 →
      |S * Z - ((a - b : ℕ) : ℝ)| ≤ 44 := by
    intro a b Z S x hS hZ h hx
    have hab : b ≤ a := by
      obtain ⟨h1, h2⟩ := abs_le.mp h
      have h3 : (13591408 : ℝ) * 1 ≤ S * Z :=
        mul_le_mul (by linarith) hZ (by norm_num) (by linarith)
      have h4 : (b : ℝ) ≤ (a : ℝ) := by
        push_cast at h1 h2
        linarith
      exact Nat.cast_le.mp h4
    have h5 := PiDigits.join_units S x Z 43 a b hab h hx
    refine h5.trans (le_of_eq ?_)
    norm_num
  have gen : ∀ (M : ℕ) (T : ℝ), (M : ℝ) = T → 1 ≤ T →
      2 * |(chudnovskyTerm (2 * 43) : ℝ)| * (M : ℝ) ≤ 1 →
      |(∑' k, (chudnovskyTerm k : ℝ)) * T -
        (((∑ j ∈ Finset.range 43, (6 * (2 * j)).factorial * (545140134 * (2 * j) + 13591409) *
          M / ((3 * (2 * j)).factorial * (2 * j).factorial ^ 3 * 640320 ^ (3 * (2 * j)))) -
        (∑ j ∈ Finset.range 43, (6 * (2 * j + 1)).factorial *
          (545140134 * (2 * j + 1) + 13591409) *
          M / ((3 * (2 * j + 1)).factorial * (2 * j + 1).factorial ^ 3 *
            640320 ^ (3 * (2 * j + 1)))) : ℕ) : ℝ)| ≤ 44 := by
    intro M T hT h1 hx
    subst hT
    exact key _ _ M _ _ PiDigits.sum_size.1 h1 (PiDigits.sum_units M 43) hx
  have hc : ∀ k : ℕ, ((10 ^ k : ℕ) : ℝ) = (10 : ℝ) ^ k := by
    intro k
    simp
  have h1 : ∀ k : ℕ, (1 : ℝ) ≤ (10 : ℝ) ^ k := fun k => one_le_pow₀ (by norm_num)
  have h := gen (10 ^ 1100) (10 ^ 1100) (hc 1100) (h1 1100) PiDigits.last_term
  exact h

/-- A calculation on the two numbers `L` of `PiDigits.pi_units` and `G` of `PiDigits.series_units`.
None of the decimals 0 to 1000 in `L` is followed by almost only 0s or 9s, and `L * G` is
`426880 * √10005` in the units of both, nearly; that is written with squares, so that all numbers
are whole. The kernel can do all of it at once. Put the two values in with `rw`; `subst` runs into
Lean's limit of recursion. -/
theorem PiDigits.check_units (L G : ℕ)
    (hL : L = (16 * (∑ j ∈ Finset.range 390, 10 ^ 1070 / ((4 * j + 1) * 5 ^ (4 * j + 1))) +
        4 * (∑ j ∈ Finset.range 115, 10 ^ 1070 / ((4 * j + 3) * 239 ^ (4 * j + 3)))) -
      (16 * (∑ j ∈ Finset.range 390, 10 ^ 1070 / ((4 * j + 3) * 5 ^ (4 * j + 3))) +
        4 * (∑ j ∈ Finset.range 115, 10 ^ 1070 / ((4 * j + 1) * 239 ^ (4 * j + 1)))))
    (hG : G = (∑ j ∈ Finset.range 43, (6 * (2 * j)).factorial * (545140134 * (2 * j) + 13591409) *
        10 ^ 1100 / ((3 * (2 * j)).factorial * (2 * j).factorial ^ 3 * 640320 ^ (3 * (2 * j)))) -
      (∑ j ∈ Finset.range 43, (6 * (2 * j + 1)).factorial * (545140134 * (2 * j + 1) + 13591409) *
        10 ^ 1100 / ((3 * (2 * j + 1)).factorial * (2 * j + 1).factorial ^ 3 * 640320 ^ (3 * (2 * j + 1))))) :
    (∀ D < 1001, 7000 + 2 * 10 ^ (1042 - D) ≤ L % 10 ^ (1070 - D) ∧
      L % 10 ^ (1070 - D) + 7000 + 2 * 10 ^ (1042 - D) ≤ 10 ^ (1070 - D)) ∧
    ((L - 10 ^ 9) * (G + 44)) ^ 2 < 426880 ^ 2 * 10005 * (10 ^ 1070 * 10 ^ 1100) ^ 2 ∧
    426880 ^ 2 * 10005 * (10 ^ 1070 * 10 ^ 1100) ^ 2 < ((L + 10 ^ 9) * (G - 44)) ^ 2 ∧
    10 ^ 9 ≤ L ∧ 44 ≤ G := by
  rw [hL, hG]
  decide +kernel

/-- The three theorems above in one: there are whole numbers `L` and `G` that stand for `π` and for
the sum of the Chudnovsky terms, and that pass the calculation of `PiDigits.check_units`. -/
theorem PiDigits.two_numbers : ∃ L G : ℕ,
    |Real.pi * 10 ^ 1070 - L| ≤ 7000 ∧
    |(∑' k, (chudnovskyTerm k : ℝ)) * 10 ^ 1100 - G| ≤ 44 ∧
    (∀ D < 1001, 7000 + 2 * 10 ^ (1042 - D) ≤ L % 10 ^ (1070 - D) ∧
      L % 10 ^ (1070 - D) + 7000 + 2 * 10 ^ (1042 - D) ≤ 10 ^ (1070 - D)) ∧
    ((L - 10 ^ 9) * (G + 44)) ^ 2 < 426880 ^ 2 * 10005 * (10 ^ 1070 * 10 ^ 1100) ^ 2 ∧
    426880 ^ 2 * 10005 * (10 ^ 1070 * 10 ^ 1100) ^ 2 < ((L + 10 ^ 9) * (G - 44)) ^ 2 ∧
    10 ^ 9 ≤ L ∧ 44 ≤ G := by
  have key : ∀ (P Q : ℕ → Prop) (R : ℕ → ℕ → Prop) (X Y : ℕ), P X → Q Y →
      (∀ L G : ℕ, L = X → G = Y → R L G) → ∃ L G : ℕ, P L ∧ Q G ∧ R L G :=
    fun P Q R X Y hp hq h => ⟨X, Y, hp, hq, h X Y rfl rfl⟩
  exact key (fun L => |Real.pi * 10 ^ 1070 - L| ≤ 7000)
    (fun G => |(∑' k, (chudnovskyTerm k : ℝ)) * 10 ^ 1100 - G| ≤ 44) _ _ _
    PiDigits.pi_units PiDigits.series_units PiDigits.check_units

/-- One over `chudnovskySum` and `π` differ by less than `1 / 10 ^ 1060`. Chudnovsky's formula,
which says that they are equal, is not assumed here, and this is no proof of it. -/
theorem PiDigits.formula_thousand : |chudnovskySum⁻¹ - Real.pi| < 1 / 10 ^ 1060 := by
  have key : ∀ (L G A B : ℕ) (a b P S X s : ℝ), (A : ℝ) = a → (B : ℝ) = b → 0 < a → 0 < b →
      0 < s → s ^ 2 = 10005 → 0 < S → X * (426880 * s) = S →
      |P * a - L| ≤ 7000 → |S * b - G| ≤ 44 →
      ((L - 10 ^ 9) * (G + 44)) ^ 2 < 426880 ^ 2 * 10005 * (A * B) ^ 2 →
      426880 ^ 2 * 10005 * (A * B) ^ 2 < ((L + 10 ^ 9) * (G - 44)) ^ 2 →
      10 ^ 9 ≤ L → 44 ≤ G → |X⁻¹ - P| * a < 10 ^ 10 := by
    intro L G A B a b P S X s hA hB ha hb hs hs2 hS hX h1 h2 h3 h4 hL hG
    obtain ⟨l, rfl⟩ : ∃ l, L = l + 10 ^ 9 := ⟨L - 10 ^ 9, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, G = g + 44 := ⟨G - 44, by omega⟩
    rw [Nat.add_sub_cancel] at h3 h4
    have h3' : ((l : ℝ) * ((g : ℝ) + 44 + 44)) ^ 2 <
        426880 ^ 2 * 10005 * ((A : ℝ) * (B : ℝ)) ^ 2 := by exact_mod_cast h3
    have h4' : 426880 ^ 2 * 10005 * ((A : ℝ) * (B : ℝ)) ^ 2 <
        (((l : ℝ) + 10 ^ 9 + 10 ^ 9) * (g : ℝ)) ^ 2 := by exact_mod_cast h4
    rw [hA, hB] at h3' h4'
    push_cast at h1 h2
    obtain ⟨p1, p2⟩ := abs_le.mp h1
    obtain ⟨g1, g2⟩ := abs_le.mp h2
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    have hK : 0 < 426880 * s * (a * b) :=
      mul_pos (mul_pos (by norm_num) hs) (mul_pos ha hb)
    have hK2 : (426880 * s * (a * b)) ^ 2 = 426880 ^ 2 * 10005 * (a * b) ^ 2 := by
      linear_combination 426880 ^ 2 * (a * b) ^ 2 * hs2
    have k1 : (l : ℝ) * ((g : ℝ) + 44 + 44) < 426880 * s * (a * b) :=
      lt_of_pow_lt_pow_left₀ 2 hK.le (by rw [hK2]; exact h3')
    have k2 : 426880 * s * (a * b) < ((l : ℝ) + 10 ^ 9 + 10 ^ 9) * (g : ℝ) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [hK2]; exact h4')
    have hX0 : X ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hX
      linarith
    have hXS : X⁻¹ * S = 426880 * s := by
      rw [← hX]
      exact inv_mul_cancel_left₀ hX0 _
    have hK3 : X⁻¹ * a * (S * b) = 426880 * s * (a * b) := by
      linear_combination (a * b) * hXS
    have hy : 0 < S * b := mul_pos hS hb
    have y1 : (g : ℝ) ≤ S * b := by linarith
    have y2 : S * b ≤ (g : ℝ) + 44 + 44 := by linarith
    have z1 : (l : ℝ) < X⁻¹ * a := by
      refine lt_of_mul_lt_mul_right ?_ hy.le
      rw [hK3]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left y2 hl0) k1
    have z2 : X⁻¹ * a < (l : ℝ) + 10 ^ 9 + 10 ^ 9 := by
      refine lt_of_mul_lt_mul_right ?_ hy.le
      rw [hK3]
      exact lt_of_lt_of_le k2 (mul_le_mul_of_nonneg_left y1 (by positivity))
    have e : |X⁻¹ - P| * a = |X⁻¹ * a - P * a| := by
      rw [← sub_mul, abs_mul, abs_of_pos ha]
    rw [e, abs_lt]
    constructor
    · linarith
    · linarith
  have fin : ∀ x a c : ℝ, 0 < a → c = a * 10 ^ 10 → x * c < 10 ^ 10 → x < 1 / a := by
    intro x a c ha hc h
    rw [lt_div_iff₀ ha]
    rw [hc] at h
    nlinarith [h]
  have hp : ∀ n m k : ℕ, k = n + m → (10 : ℝ) ^ k = 10 ^ n * 10 ^ m := by
    intro n m k h
    rw [h, pow_add]
  have hc : ∀ k : ℕ, ((10 ^ k : ℕ) : ℝ) = (10 : ℝ) ^ k := by
    intro k
    simp
  have h0 : ∀ k : ℕ, (0 : ℝ) < (10 : ℝ) ^ k := fun k => pow_pos (by norm_num) k
  have hs : (0 : ℝ) < √10005 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (√10005 : ℝ) ^ 2 = 10005 := Real.sq_sqrt (by norm_num)
  have hS : 0 < ∑' k, (chudnovskyTerm k : ℝ) := by
    have h := PiDigits.sum_size.1
    linarith
  have hk : (1070 : ℕ) = 1060 + 10 := by norm_num
  obtain ⟨L, G, h1, h2, _, h3, h4, hL, hG⟩ := PiDigits.two_numbers
  have h := key L G (10 ^ 1070) (10 ^ 1100) (10 ^ 1070) (10 ^ 1100) Real.pi _ chudnovskySum _
    (hc 1070) (hc 1100) (h0 1070) (h0 1100) hs hs2 hS PiDigits.constant h1 h2 h3 h4 hL hG
  exact fin _ _ _ (h0 1060) (hp 1060 10 1070 hk) h

/-- What follows any of the first 1000 decimals of `π` is not close to 0 or to 1 of the last place.
So none of those places is followed by 28 digits 0 or 28 digits 9. -/
theorem PiDigits.room_thousand (D : ℕ) (hD : D ≤ 1000) :
    2 / 10 ^ 28 ≤ Int.fract (Real.pi * 10 ^ D) ∧
      Int.fract (Real.pi * 10 ^ D) ≤ 1 - 2 / 10 ^ 28 := by
  have key : ∀ (L M E : ℕ) (y P : ℝ), (0 : ℝ) < (E : ℝ) → (M : ℝ) = 10 ^ 28 * (E : ℝ) →
      y * (M : ℝ) = P → |P - L| ≤ 7000 → 7000 + 2 * E ≤ L % M → L % M + 7000 + 2 * E ≤ M →
      2 / 10 ^ 28 ≤ Int.fract y ∧ Int.fract y ≤ 1 - 2 / 10 ^ 28 := by
    intro L M E y P hE hM hy h h1 h2
    obtain ⟨a1, a2⟩ := abs_le.mp h
    obtain ⟨k, hk⟩ : ∃ k, k = L / M := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = L % M := ⟨_, rfl⟩
    have hL : M * k + r = L := by
      rw [hk, hr]
      exact Nat.div_add_mod L M
    rw [← hr] at h1 h2
    have h1' : (7000 : ℝ) + 2 * (E : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
    have h2' : (r : ℝ) + 7000 + 2 * (E : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
    have hL' : (M : ℝ) * (k : ℝ) + (r : ℝ) = (L : ℝ) := by exact_mod_cast hL
    have hM0 : (0 : ℝ) < (M : ℝ) := by
      rw [hM]
      exact mul_pos (by norm_num) hE
    have e : 2 / 10 ^ 28 * (M : ℝ) = 2 * (E : ℝ) := by
      rw [hM]
      ring
    have e2 : (y - (k : ℝ)) * (M : ℝ) = P - (M : ℝ) * (k : ℝ) := by
      rw [← hy]
      ring
    have b1 : 2 / 10 ^ 28 ≤ y - (k : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hM0
      rw [e, e2]
      linarith
    have b2 : y - (k : ℝ) ≤ 1 - 2 / 10 ^ 28 := by
      refine le_of_mul_le_mul_right ?_ hM0
      rw [sub_mul 1, e, e2, one_mul]
      linarith
    have c : (0 : ℝ) < 2 / 10 ^ 28 := by positivity
    have hf : Int.fract y = y - (k : ℝ) :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, (k : ℤ), by push_cast; ring⟩
    rw [hf]
    exact ⟨b1, b2⟩
  have hc : ∀ k : ℕ, ((10 ^ k : ℕ) : ℝ) = (10 : ℝ) ^ k := by
    intro k
    simp
  have hE : ∀ k : ℕ, (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) := by
    intro k
    rw [hc k]
    exact pow_pos (by norm_num) k
  have hM : ∀ n k : ℕ, k = 28 + n →
      ((10 ^ k : ℕ) : ℝ) = 10 ^ 28 * ((10 ^ n : ℕ) : ℝ) := by
    intro n k h
    rw [hc k, hc n, h, pow_add (10 : ℝ) 28 n]
  have hy : ∀ n k : ℕ, k = D + n →
      Real.pi * 10 ^ D * ((10 ^ n : ℕ) : ℝ) = Real.pi * 10 ^ k := by
    intro n k h
    rw [hc n, h, pow_add (10 : ℝ) D n, mul_assoc]
  obtain ⟨L, G, h1, _, h3, _⟩ := PiDigits.two_numbers
  obtain ⟨c1, c2⟩ := h3 D (by omega)
  exact key L (10 ^ (1070 - D)) (10 ^ (1042 - D)) (Real.pi * 10 ^ D) (Real.pi * 10 ^ 1070)
    (hE (1042 - D)) (hM (1042 - D) (1070 - D) (by omega))
    (hy (1070 - D) 1070 (by omega)) h1 c1 c2

/-- **Chudnovsky's formula is not assumed, and `D` is at most 1000**: the whole number that Python
(with the library `gmpy2`) and Rust turn into text for `D` decimals is exactly `π` cut off after `D`
decimals, wherever the ranges are cut. `w`, the number of bits, must be large enough,
`2 ^ 97 * 10 ^ D ≤ 2 ^ w`. `PiDigits.bits` shows this up to 4,294,967,295 decimals for the `w` that
the programs calculate, if their 64-bit product is at most 1 too low, which is tested and not
proved. Machin's formula, which Mathlib proves, takes the place of Chudnovsky's. That the programs
calculate this number was read in their code and tested; it is not proved. -/
theorem PiDigits.thousand (R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (hR : ∀ a b p q t, R a b p q t →
      (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
      (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
        q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
      ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
        p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂)
    (D w e : ℕ) (p q t : ℤ) (h : R 0 (D / 14 + 10) p q t)
    (hw : 2 ^ 97 * 10 ^ D ≤ 2 ^ w) (he : e ≤ Nat.size q.natAbs - w) (hD : D ≤ 1000) :
    426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ e) / (t / 2 ^ e) * 10 ^ D / 2 ^ w =
      ⌊Real.pi * 10 ^ D⌋ := by
  obtain ⟨hq, ht⟩ := PiDigits.split R hR (D / 14 + 10) p q t h
  have hc := PiDigits.close D w e q t hq ht hw he
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) *
      (q / 2 ^ e) / (t / 2 ^ e) := ⟨_, rfl⟩
  rw [← hX] at hc ⊢
  rw [PiDigits.to_decimal X w D]
  have hpow : ∀ n : ℕ, D + 28 ≤ n → |chudnovskySum⁻¹ - Real.pi| < 1 / (10 : ℝ) ^ n →
      |chudnovskySum⁻¹ - Real.pi| < 1 / (10 : ℝ) ^ (D + 28) := by
    intro n hn h1
    have a1 : (0 : ℝ) < 10 ^ (D + 28) := pow_pos (by norm_num) _
    have a2 : (10 : ℝ) ^ (D + 28) ≤ 10 ^ n := pow_le_pow_right₀ (by norm_num) hn
    exact lt_of_lt_of_le h1 (one_div_le_one_div_of_le a1 a2)
  have hf := hpow 1060 (le_trans (Nat.add_le_add_right hD 28) (by norm_num))
    PiDigits.formula_thousand
  have hT : (0 : ℝ) < 10 ^ D := pow_pos (by norm_num) D
  have key : ∀ x c P T : ℝ, 0 < T → |x - c| < 1 / (T * 10 ^ 28) →
      |c - P| < 1 / (T * 10 ^ 28) → |x * T - P * T| < 2 / 10 ^ 28 := by
    intro x c P T hT h1 h2
    have h3 : |x - P| < 1 / (T * 10 ^ 28) + 1 / (T * 10 ^ 28) :=
      lt_of_le_of_lt (abs_sub_le x c P) (add_lt_add h1 h2)
    have h4 := mul_lt_mul_of_pos_right h3 hT
    have hden : T * 10 ^ 28 ≠ 0 := by positivity
    have h10 : (10 : ℝ) ^ 28 ≠ 0 := by positivity
    have e : (1 / (T * 10 ^ 28) + 1 / (T * 10 ^ 28)) * T = 2 / 10 ^ 28 := by
      rw [← add_div, div_mul_eq_mul_div, div_eq_div_iff hden h10]
      ring
    rw [e] at h4
    rw [← sub_mul, abs_mul, abs_of_pos hT]
    exact h4
  rw [pow_add (10 : ℝ) D 28] at hc hf
  obtain ⟨r1, r2⟩ := PiDigits.room_thousand D hD
  exact PiDigits.cut_same _ _ _ (key _ _ _ _ hT hc hf) r1 r2

/-- A number of bits `w` is large enough for `D` decimals, up to 4,294,967,295, the most that the
Rust program takes, when it is at least `D * 7480317065143154 / 2 ^ 51 + 99`. The fraction
`7480317065143154 / 2 ^ 51` is the exact value of the constant 3.3219280948873626 in a computer's
64-bit number. Both programs multiply `D` by it in 64 bits, round down and add 100. So their `w` is
large enough, if their 64-bit product is at most 1 too low. That was tested, and it is not
proved. -/
theorem PiDigits.bits (D w : ℕ) (hD : D ≤ 4294967295)
    (hw : D * 7480317065143154 / 2 ^ 51 + 99 ≤ w) : 2 ^ 97 * 10 ^ D ≤ 2 ^ w := by
  have key : ∀ a b n : ℕ, b ≠ 0 → 10 ^ b ≤ 2 ^ a → a * D ≤ b * n → 10 ^ D ≤ 2 ^ n := by
    intro a b n hb h h1
    have h2 : ((10 : ℕ) ^ D) ^ b ≤ ((2 : ℕ) ^ n) ^ b := by
      calc ((10 : ℕ) ^ D) ^ b = ((10 : ℕ) ^ b) ^ D := by
            rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((2 : ℕ) ^ a) ^ D := Nat.pow_le_pow_left h D
        _ = (2 : ℕ) ^ (a * D) := (pow_mul 2 a D).symm
        _ ≤ (2 : ℕ) ^ (b * n) := Nat.pow_le_pow_right (by norm_num) h1
        _ = ((2 : ℕ) ^ n) ^ b := by rw [← pow_mul, mul_comm]
    by_contra h3
    exact absurd h2 (not_le.mpr (Nat.pow_lt_pow_left (not_le.mp h3) hb))
  have e : (2 : ℕ) ^ 51 = 2251799813685248 := by norm_num
  rw [e] at hw
  obtain ⟨n, hn⟩ : ∃ n, w = 97 + n := ⟨w - 97, by omega⟩
  have h1 : 325147 * D ≤ 97879 * n := by omega
  rw [hn, pow_add 2 97 n]
  exact Nat.mul_le_mul_left _
    (key 325147 97879 n (by norm_num) (by decide +kernel) h1)

/-- The number of terms matters. With one term in place of 11, and 160 bits, 15 decimals come out 59
too small in the last place. That is so for `π` and for one over `chudnovskySum`, which have the
same 15 decimals. -/
theorem PiDigits.needs_terms :
    426880 * (Nat.sqrt (10005 * 2 ^ (2 * 160)) : ℤ) * (1 / 2 ^ 0) / (13591409 / 2 ^ 0) * 10 ^ 15 /
        2 ^ 160 + 59 = ⌊Real.pi * 10 ^ 15⌋ ∧
      ⌊chudnovskySum⁻¹ * 10 ^ 15⌋ = ⌊Real.pi * 10 ^ 15⌋ := by
  have key : ∀ s lo hi : ℕ, lo ≤ s → s ≤ hi →
      426880 * (lo : ℤ) / 13591409 * 10 ^ 15 / 2 ^ 160 = 3141592653589734 →
      426880 * (hi : ℤ) / 13591409 * 10 ^ 15 / 2 ^ 160 = 3141592653589734 →
      426880 * (s : ℤ) * (1 / 2 ^ 0) / (13591409 / 2 ^ 0) * 10 ^ 15 / 2 ^ 160 + 59 =
        3141592653589793 := by
    intro s lo hi h1 h2 e1 e2
    have m : ∀ a b : ℤ, a ≤ b → 426880 * a / 13591409 * 10 ^ 15 / 2 ^ 160 ≤
        426880 * b / 13591409 * 10 ^ 15 / 2 ^ 160 := by
      intro a b h
      exact Int.ediv_le_ediv (by positivity)
        (mul_le_mul_of_nonneg_right (Int.ediv_le_ediv (by norm_num) (by linarith))
          (by positivity))
    have a1 := m (lo : ℤ) (s : ℤ) (Int.ofNat_le.mpr h1)
    have a2 := m (s : ℤ) (hi : ℤ) (Int.ofNat_le.mpr h2)
    rw [e1] at a1
    rw [e2] at a2
    have e : 426880 * (s : ℤ) / 13591409 * 10 ^ 15 / 2 ^ 160 = 3141592653589734 :=
      le_antisymm a2 a1
    have z : 426880 * (s : ℤ) * (1 / 2 ^ 0) / (13591409 / 2 ^ 0) =
        426880 * (s : ℤ) / 13591409 := by
      simp only [pow_zero, Int.ediv_one, mul_one]
    rw [z, e]
    norm_num
  have h1 : (100024996875781005 * 2 ^ 160 / 10 ^ 15 : ℕ) ≤ Nat.sqrt (10005 * 2 ^ (2 * 160)) :=
    Nat.le_sqrt.mpr (by decide +kernel)
  have h2 : Nat.sqrt (10005 * 2 ^ (2 * 160)) < (100024996875781006 * 2 ^ 160 / 10 ^ 15 : ℕ) :=
    Nat.sqrt_lt.mpr (by decide +kernel)
  have hk := key _ _ _ h1 h2.le (by norm_num) (by norm_num)
  have e15 : (10 : ℝ) ^ 15 = 1000000000000000 := by norm_num
  have hfl : ∀ x : ℝ, (314159265358979323845 / 100000000000000000000 : ℝ) < x →
      x < (314159265358979323848 / 100000000000000000000 : ℝ) →
      ⌊x * 10 ^ 15⌋ = 3141592653589793 := by
    intro x l u
    rw [e15]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
  have p1 : (314159265358979323846 / 100000000000000000000 : ℝ) < Real.pi :=
    lt_of_eq_of_lt (by norm_num) Real.pi_gt_d20
  have p2 : Real.pi < (314159265358979323847 / 100000000000000000000 : ℝ) :=
    lt_of_lt_of_eq Real.pi_lt_d20 (by norm_num)
  have hp : ∀ n : ℕ, 20 ≤ n → |chudnovskySum⁻¹ - Real.pi| < 1 / (10 : ℝ) ^ n →
      |chudnovskySum⁻¹ - Real.pi| < 1 / (10 : ℝ) ^ 20 := by
    intro n hn h
    have b1 : (0 : ℝ) < 10 ^ 20 := pow_pos (by norm_num) _
    have b2 : (10 : ℝ) ^ 20 ≤ 10 ^ n := pow_le_pow_right₀ (by norm_num) hn
    exact lt_of_lt_of_le h (one_div_le_one_div_of_le b1 b2)
  have hf := hp 1060 (by norm_num) PiDigits.formula_thousand
  have e20 : 1 / (10 : ℝ) ^ 20 = 1 / 100000000000000000000 := by norm_num
  rw [e20] at hf
  obtain ⟨c1, c2⟩ := abs_lt.mp hf
  have hpi : ⌊Real.pi * 10 ^ 15⌋ = 3141592653589793 :=
    hfl Real.pi (by linarith) (by linarith)
  have hch : ⌊chudnovskySum⁻¹ * 10 ^ 15⌋ = 3141592653589793 :=
    hfl chudnovskySum⁻¹ (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [hpi]
    exact hk
  · exact hch.trans hpi.symm

/-- The first 50 decimals of `π`, from Machin's formula. -/
theorem PiDigits.fifty :
    ⌊Real.pi * 10 ^ 50⌋ = 314159265358979323846264338327950288419716939937510 := by
  have key : ∀ (A B C D M : ℕ) (E y : ℝ),
      |Real.pi * (M : ℝ) - (16 * ((A : ℝ) - (B : ℝ)) - 4 * ((C : ℝ) - (D : ℝ)))| ≤ E →
      E ≤ 400 → Real.pi * (M : ℝ) = y * 10000000000 →
      314159265358979323846264338327950288419716939937510 * 10000000000 + 1000000000 +
        (16 * B + 4 * C) ≤ 16 * A + 4 * D →
      16 * A + 4 * D ≤
        314159265358979323846264338327950288419716939937510 * 10000000000 + 9000000000 +
        (16 * B + 4 * C) →
      ⌊y⌋ = 314159265358979323846264338327950288419716939937510 := by
    intro A B C D M E y h hE hy h1 h2
    rw [hy] at h
    obtain ⟨a, b⟩ := abs_le.mp h
    have h1' : ((314159265358979323846264338327950288419716939937510 * 10000000000 + 1000000000 +
        (16 * B + 4 * C) : ℕ) : ℝ) ≤ ((16 * A + 4 * D : ℕ) : ℝ) := Nat.cast_le.mpr h1
    have h2' : ((16 * A + 4 * D : ℕ) : ℝ) ≤
        ((314159265358979323846264338327950288419716939937510 * 10000000000 + 9000000000 +
        (16 * B + 4 * C) : ℕ) : ℝ) := Nat.cast_le.mpr h2
    push_cast at h1' h2'
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
  have h := PiDigits.machin (10 ^ 60) 22 7
  refine key _ _ _ _ _ _ _ h ?_ ?_ ?_ ?_
  · norm_num
  · push_cast
    ring
  · decide +kernel
  · decide +kernel
