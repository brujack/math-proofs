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
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂) ∧ R 0 4 24 64 := sorry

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
      q = ∑ k ∈ Finset.Ico a b, Nat.factorial b / Nat.factorial k := sorry

/-- `E.split` is false when the cut may lie at the end of the range or after it. -/
theorem E.split_needs_cut : ¬ ∀ R : ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂) →
    ∀ a b p q, R a b p q → p = Nat.factorial b / Nat.factorial a ∧
      q = ∑ k ∈ Finset.Ico a b, Nat.factorial b / Nat.factorial k := sorry

/-- After `N` terms of the series, `e` is larger than the partial sum by more than `1 / N!` and by
less than `(N + 1) / (N * N!)`. -/
theorem E.tail (N : ℕ) (hN : 1 ≤ N) :
    1 / (Nat.factorial N : ℝ) <
        Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) ∧
      Real.exp 1 - ∑ k ∈ Finset.range N, 1 / (Nat.factorial k : ℝ) <
        ((N : ℝ) + 1) / ((N : ℝ) * (Nat.factorial N : ℝ)) := sorry

/-- The upper bound of `E.tail` needs `1 ≤ N`: for `N = 0` it is `1 / 0`, which is `0` in Lean. -/
theorem E.tail_zero :
    ¬ (Real.exp 1 - ∑ k ∈ Finset.range 0, 1 / (Nat.factorial k : ℝ) <
      (((0 : ℕ) : ℝ) + 1) / (((0 : ℕ) : ℝ) * (Nat.factorial 0 : ℝ))) := sorry

/-- `E.tail` for one term: `e - 1` lies between 1 and 2. -/
theorem E.tail_one : 1 < Real.exp 1 - 1 ∧ Real.exp 1 - 1 < 2 := sorry

/-- `e` cut off after five decimals is 2.71828. -/
theorem E.five_decimals : ⌊Real.exp 1 * 10 ^ 5⌋₊ = 271828 := sorry

/-- With enough terms, `e` cut off after `D` decimals is `Q * 10 ^ D / P` in integer division, or one
more than that. Here `P = N!` and `Q` is the sum of `N! / k!`, where each division is exact. -/
theorem E.digits (N D : ℕ) (hD : (N + 1) * 10 ^ D ≤ N * Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ =
        (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N ∨
      ⌊Real.exp 1 * 10 ^ D⌋₊ =
        (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N + 1 := sorry

/-- `E.digits` needs enough terms: one term gives 10 for one decimal, and `e` gives 27. -/
theorem E.digits_too_few :
    ¬ (⌊Real.exp 1 * 10 ^ 1⌋₊ =
        (∑ k ∈ Finset.range 1, Nat.factorial 1 / Nat.factorial k) * 10 ^ 1 / Nat.factorial 1 ∨
      ⌊Real.exp 1 * 10 ^ 1⌋₊ =
        (∑ k ∈ Finset.range 1, Nat.factorial 1 / Nat.factorial k) * 10 ^ 1 / Nat.factorial 1 +
          1) := sorry

/-- The second case of `E.digits` occurs: 4 terms and one decimal give 26, and `e` gives 27. -/
theorem E.digits_one_short : (4 + 1) * 10 ^ 1 ≤ 4 * Nat.factorial 4 ∧ ⌊Real.exp 1 * 10 ^ 1⌋₊ =
    (∑ k ∈ Finset.range 4, Nat.factorial 4 / Nat.factorial k) * 10 ^ 1 / Nat.factorial 4 + 1 := sorry

/-- The number is exactly `e` cut off after `D` decimals when what follows place `D` in `e` is at least
the error bound. -/
theorem E.digits_exact (N D : ℕ) (hN : 1 ≤ N)
    (h : ((N : ℝ) + 1) * 10 ^ D / ((N : ℝ) * (Nat.factorial N : ℝ)) ≤
      Int.fract (Real.exp 1 * 10 ^ D)) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ =
      (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N := sorry

/-- `E.digits_exact` needs `1 ≤ N`. -/
theorem E.digits_exact_zero :
    (((0 : ℕ) : ℝ) + 1) * 10 ^ 0 / (((0 : ℕ) : ℝ) * (Nat.factorial 0 : ℝ)) ≤
        Int.fract (Real.exp 1 * 10 ^ 0) ∧
      ⌊Real.exp 1 * 10 ^ 0⌋₊ ≠
        (∑ k ∈ Finset.range 0, Nat.factorial 0 / Nat.factorial k) * 10 ^ 0 / Nat.factorial 0 := sorry

/-- With `j` places to spare, a number that is not exact means that the next `j` digits of `e` are
all 0. -/
theorem E.digits_zeros (N D j : ℕ) (hD : (N + 1) * 10 ^ (D + j) ≤ N * Nat.factorial N)
    (h : ⌊Real.exp 1 * 10 ^ D⌋₊ ≠
      (∑ k ∈ Finset.range N, Nat.factorial N / Nat.factorial k) * 10 ^ D / Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ (D + j)⌋₊ = ⌊Real.exp 1 * 10 ^ D⌋₊ * 10 ^ j := sorry

/-- `E.digits_zeros` needs the spare places: 4 terms and one decimal give 26, `e` gives 27, and its
next digit is 1. -/
theorem E.zeros_need_spare : (4 + 1) * 10 ^ 1 ≤ 4 * Nat.factorial 4 ∧ ⌊Real.exp 1 * 10 ^ 1⌋₊ ≠
    (∑ k ∈ Finset.range 4, Nat.factorial 4 / Nat.factorial k) * 10 ^ 1 / Nat.factorial 4 ∧
    ⌊Real.exp 1 * 10 ^ (1 + 1)⌋₊ ≠ ⌊Real.exp 1 * 10 ^ 1⌋₊ * 10 ^ 1 := sorry

/-- `E.digits_zeros` needs a number that is not exact: for 6 terms and one decimal it is, and the next
digit of `e` is 1. -/
theorem E.zeros_need_short : (6 + 1) * 10 ^ (1 + 1) ≤ 6 * Nat.factorial 6 ∧
    ⌊Real.exp 1 * 10 ^ (1 + 1)⌋₊ ≠ ⌊Real.exp 1 * 10 ^ 1⌋₊ * 10 ^ 1 := sorry

/-- The case of `E.digits_zeros` occurs: 16 terms give 2.718281828458, and `e` cut off after 12
decimals is 2.718281828459. -/
theorem E.zeros_occur : (16 + 1) * 10 ^ (12 + 1) ≤ 16 * Nat.factorial 16 ∧
    ⌊Real.exp 1 * 10 ^ 12⌋₊ = 2718281828459 ∧
    (∑ k ∈ Finset.range 16, Nat.factorial 16 / Nat.factorial k) * 10 ^ 12 / Nat.factorial 16 =
      2718281828458 := sorry

/-- The whole program: whatever pair `(p, q)` it forms for all `N` terms, with any cuts, the number
`q * 10 ^ D / p` that it prints is `e` cut off after `D` decimals, or one less than it. -/
theorem E.program (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hR : ∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂)
    (N D p q : ℕ) (h : R 0 N p q) (hD : (N + 1) * 10 ^ D ≤ N * Nat.factorial N) :
    ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p ∨ ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p + 1 := sorry

/-- `E.program` is false when the cut may lie at the end of the range or after it. -/
theorem E.program_needs_cut : ¬ ∀ R : ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂) →
    ∀ N D p q, R 0 N p q → (N + 1) * 10 ^ D ≤ N * Nat.factorial N →
      ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p ∨ ⌊Real.exp 1 * 10 ^ D⌋₊ = q * 10 ^ D / p + 1 := sorry

/-- `E.program` needs enough terms: one term gives 10 for one decimal, and `e` gives 27. -/
theorem E.program_too_few : ∃ R : ℕ → ℕ → ℕ → ℕ → Prop,
    (∀ a b p q, R a b p q →
      (b = a + 1 ∧ p = a + 1 ∧ q = a + 1) ∨
        ∃ m p₁ q₁ p₂ q₂, m < b ∧ R a m p₁ q₁ ∧ R m b p₂ q₂ ∧
          p = p₁ * p₂ ∧ q = q₁ * p₂ + q₂) ∧ R 0 1 1 1 ∧
    ¬ (⌊Real.exp 1 * 10 ^ 1⌋₊ = 1 * 10 ^ 1 / 1 ∨ ⌊Real.exp 1 * 10 ^ 1⌋₊ = 1 * 10 ^ 1 / 1 + 1) := sorry

/-- `e` is irrational. -/
theorem E.irrational : Irrational (Real.exp 1) := sorry

end
