import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Basic

/-- For every natural number `n` there is a prime larger than `n`. -/
theorem Euclid.exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p := sorry

/-- There are infinitely many primes. -/
theorem Euclid.infinite_primes : {p : ℕ | Nat.Prime p}.Infinite := sorry

/-- The statement of Mathlib's `Nat.exists_infinite_primes`, proved here without citing it. -/
theorem Euclid.mathlib_form : type_of% @Nat.exists_infinite_primes := sorry
