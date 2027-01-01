import EChallenge
import Mathlib.Analysis.SpecialFunctions.Exponential

-- Sanity theorems for the audit of `e`. Each statement below is a hand restatement of the
-- challenge, so a change in the audited text cannot silently change what these theorems
-- check. None of them cites the sorry-bodied challenge theorems as proofs.

-- `Real.exp 1` is the number e: the sum of 1/k! over all k.
theorem exp_one_is_the_series :
    HasSum (fun k : ℕ => 1 / (Nat.factorial k : ℝ)) (Real.exp 1) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)

-- `Nat.factorial` is the product 1 * 2 * ... * n.
theorem factorial_defining_equations :
    Nat.factorial 0 = 1 ∧ ∀ n : ℕ, Nat.factorial (n + 1) = (n + 1) * Nat.factorial n :=
  ⟨rfl, fun _ => rfl⟩

-- `⌊x⌋₊` cuts off: for x ≥ 0 it is the whole number m with m ≤ x < m + 1.
theorem floor_cuts_off (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    ⌊x⌋₊ = m ↔ (m : ℝ) ≤ x ∧ x < (m : ℝ) + 1 :=
  Nat.floor_eq_iff hx

-- The statement about the error has the hand-written type.
theorem tail_unfold :
    (type_of% @E.tail) =
      (∀ N : ℕ, 1 ≤ N →
        1 / (Nat.factorial N : ℝ) <
            Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) ∧
          Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) <
            ((N : ℝ) + 1) / ((N : ℝ) * (Nat.factorial N : ℝ))) :=
  rfl

-- The statement about binary splitting has the hand-written type.
theorem split_unfold :
    (type_of% @E.split) =
      (∀ R : ℕ → ℕ → ℕ → ℕ → Prop,
        (∀ a b p q, R a b p q →
          (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
            ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
              p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂) →
        ∀ a b p q : ℕ, R a b p q →
          p = Nat.factorial b / Nat.factorial a ∧
            q = ∑ k ∈ Finset.Ico a b, Nat.factorial b / Nat.factorial k) :=
  rfl

-- The rule for `R` can be met by a program that does merge: the pairs (1, 1) and (2, 2) of the
-- indices 0 and 1 give (2, 4) for the range from 0 up to 2, and 4 is 2!/0! + 2!/1!.
theorem split_instance :
    ∃ R : ℕ → ℕ → ℕ → ℕ → Prop,
      (∀ a b p q, R a b p q →
        (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
          ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
            p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂) ∧
      R 0 2 2 4 ∧ Nat.factorial 2 / Nat.factorial 0 = 2 ∧
        ∑ k ∈ Finset.Ico 0 2, Nat.factorial 2 / Nat.factorial k = 4 := by
  refine ⟨fun a b p q =>
    (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1) ∨ (a = 1 ∧ b = 2 ∧ p = 2 ∧ q = 2) ∨
      (a = 0 ∧ b = 2 ∧ p = 2 ∧ q = 4), ?_, by simp, by decide, by decide⟩
  rintro a b p q (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨1, 1, 1, 2, 2, by simp⟩

-- The statement about the digits has the hand-written type.
theorem digits_unfold :
    (type_of% @E.digits) =
      (∀ N D : ℕ, (N + 1) * 10 ^ D ≤ N * Nat.factorial N →
        ⌊Real.exp 1 * 10 ^ D⌋₊ =
            (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D /
              Nat.factorial N ∨
          ⌊Real.exp 1 * 10 ^ D⌋₊ =
            (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D /
              Nat.factorial N + 1) :=
  rfl

-- Ten terms are enough for five decimals, and the printed number is then 271828.
theorem digits_instance :
    (10 + 1) * 10 ^ 5 ≤ 10 * Nat.factorial 10 ∧
      (∑ k ∈ Finset.range 10, Nat.factorial 10 / Nat.factorial k) * 10 ^ 5 /
        Nat.factorial 10 = 271828 := by
  decide

-- The statement about exact digits has the hand-written type.
theorem digits_exact_unfold :
    (type_of% @E.digits_exact) =
      (∀ N D : ℕ, 1 ≤ N →
        ((N : ℝ) + 1) * 10 ^ D / ((N : ℝ) * (Nat.factorial N : ℝ)) ≤
          Int.fract (Real.exp 1 * 10 ^ D) →
        ⌊Real.exp 1 * 10 ^ D⌋₊ =
          (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D /
            Nat.factorial N) :=
  rfl

-- `Int.fract x` is what is left of x after a whole number is taken away, from 0 up to below 1.
theorem fract_is_the_rest (x : ℝ) :
    0 ≤ Int.fract x ∧ Int.fract x < 1 ∧ ∃ z : ℤ, x = z + Int.fract x :=
  ⟨Int.fract_nonneg x, Int.fract_lt_one x, ⌊x⌋, (Int.floor_add_fract x).symm⟩

-- The statement about the zeros has the hand-written type.
theorem digits_zeros_unfold :
    (type_of% @E.digits_zeros) =
      (∀ N D j : ℕ, (N + 1) * 10 ^ (D + j) ≤ N * Nat.factorial N →
        ⌊Real.exp 1 * 10 ^ D⌋₊ ≠
          (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D /
            Nat.factorial N →
        ⌊Real.exp 1 * 10 ^ (D + j)⌋₊ = ⌊Real.exp 1 * 10 ^ D⌋₊ * 10 ^ j) :=
  rfl

-- The statement about the whole program has the hand-written type.
theorem program_unfold :
    (type_of% @E.program) =
      (∀ R : ℕ → ℕ → ℕ → ℕ → Prop,
        (∀ a b p q, R a b p q →
          (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
            ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
              p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂) →
        ∀ N D p q : ℕ, R 0 N p q → (N + 1) * 10 ^ D ≤ N * Nat.factorial N →
          ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p ∨
            ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p + 1) :=
  rfl

-- The statement about irrationality has the hand-written type: e is no fraction.
theorem irrational_unfold :
    (type_of% @E.irrational) = (¬ ∃ r : ℚ, (r : ℝ) = Real.exp 1) :=
  rfl

-- `Irrational` is a real restriction: a fraction does not meet it.
theorem irrational_excludes_fractions : ¬ Irrational ((271828 / 100000 : ℚ) : ℝ) :=
  fun h => h ⟨_, rfl⟩

#print axioms exp_one_is_the_series
#print axioms factorial_defining_equations
#print axioms floor_cuts_off
#print axioms tail_unfold
#print axioms split_unfold
#print axioms split_instance
#print axioms digits_unfold
#print axioms digits_instance
#print axioms digits_exact_unfold
#print axioms fract_is_the_rest
#print axioms digits_zeros_unfold
#print axioms program_unfold
#print axioms irrational_unfold
#print axioms irrational_excludes_fractions
