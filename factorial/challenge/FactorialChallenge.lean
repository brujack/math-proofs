import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat

/-- `n!` is the square of `(n / 2)!` times the swing of `n`: the product over the primes `p` up to `n`,
each as often as there are odd numbers among `n / p`, `n / p ^ 2`, `n / p ^ 3` and so on. -/
theorem Factorial.swing (n : ℕ) :
    Nat.factorial n = Nat.factorial (n / 2) ^ 2 *
      ∏ p ∈ Finset.Icc 1 n with p.Prime,
        p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)}) :=
  sorry

/-- No prime's share of the swing of `n` is larger than `n`. -/
theorem Factorial.share (n p : ℕ)
    (hn : 1 ≤ n) :
    p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)}) ≤ n :=
  sorry

/-- The Rust program's sieve. `S k` is what is crossed out when the sieve comes to `k`. If `k` is not
crossed out, it crosses out the multiples of `k` from `k * k` up to `n`. Stopped at any `r` with
`n < r * r`, it leaves exactly the primes up to `n`. -/
theorem Factorial.sieve (n r : ℕ) (S : ℕ → Finset ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (hr : n < r * r) :
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S r) ↔ p.Prime ∧ p ≤ n :=
  sorry

/-- The Python program's sieve. It crosses out from `k` itself, and lists each number that is not
crossed out when its turn comes. The list is exactly the primes up to `n`. -/
theorem Factorial.sieve_list (n : ℕ) (S : ℕ → Finset ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m}) :
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S p) ↔ p.Prime ∧ p ≤ n :=
  sorry

/-- The whole Rust program gives `n!`: its sieve, stopped at `r`, leaves the primes, `x` counts
odd quotients, `c m` splits the primes up to `m` into groups in any way that puts each in exactly
one, and `F` is the recursion. -/
theorem Factorial.rust (n r : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (hr : n < r * r)
    (hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r)
    (hF : ∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) :
    F n = Nat.factorial n :=
  sorry

/-- The whole Python program gives `n!`: its sieve lists the primes, `x` counts
odd quotients, `c m` splits the primes up to `m` into groups in any way that puts each in exactly
one, and `F` is the recursion. -/
theorem Factorial.python (n : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m})
    (hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p)
    (hF : ∀ m, m ≤ n → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) :
    F n = Nat.factorial n :=
  sorry
