import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.GCD.Basic

/-- The sum of the first `n` Fibonacci numbers, plus one, is the `(n + 1)`-th Fibonacci number. -/
theorem Fib.sum_add_one (n : ℕ) : (∑ k ∈ Finset.range n, Nat.fib k) + 1 = Nat.fib (n + 1) := sorry

/-- Consecutive Fibonacci numbers are coprime. -/
theorem Fib.coprime_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := sorry

/-- The Fibonacci number at the gcd of `m` and `n` is the gcd of their Fibonacci numbers. -/
theorem Fib.fib_gcd (m n : ℕ) : Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n) := sorry

/-- The statement of Mathlib's `Nat.fib_succ_eq_succ_sum`, proved here without citing it. -/
theorem Fib.sum_mathlib_form : type_of% @Nat.fib_succ_eq_succ_sum := sorry

/-- The statement of Mathlib's `Nat.fib_coprime_fib_succ`, proved here without citing it. -/
theorem Fib.coprime_mathlib_form : type_of% @Nat.fib_coprime_fib_succ := sorry

/-- The statement of Mathlib's `Nat.fib_gcd`, proved here without citing it. -/
theorem Fib.gcd_mathlib_form : type_of% @Nat.fib_gcd := sorry
