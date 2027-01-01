module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The prime swing factorial

`n!` from the primes up to `n`: the swing formula, the sieves of the two programs, and the whole method.
Small checks show that the statements mean what they claim and that their hypotheses are needed.
-/

public section

/-- The README's example: the swing of 10 is 252, and `10! = 252 * (5!)^2`. -/
theorem Factorial.swing_ten :
    (∏ p ∈ Finset.Icc 1 10 with p.Prime,
        p ^ (Finset.card {j ∈ Finset.Icc 1 10 | Odd (10 / p ^ j)})) = 252 ∧
      Nat.factorial 10 = Nat.factorial 5 ^ 2 * 252 := by
  sorry

/-- `n!` is the square of `(n / 2)!` times the swing of `n`: the product over the primes `p` up to `n`,
each as often as there are odd numbers among `n / p`, `n / p ^ 2`, `n / p ^ 3` and so on. -/
theorem Factorial.swing (n : ℕ) :
    Nat.factorial n = Nat.factorial (n / 2) ^ 2 *
      ∏ p ∈ Finset.Icc 1 n with p.Prime,
        p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)}) := by
  sorry

/-- No prime's share of the swing of `n` is larger than `n`. -/
theorem Factorial.share (n p : ℕ)
    (hn : 1 ≤ n) :
    p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)}) ≤ n := by
  sorry

/-- `Factorial.share` without `hn`: for `n = 0` the share is 1. -/
theorem Factorial.share_zero :
    ¬ ∀ (n p : ℕ),
    p ^ (Finset.card {j ∈ Finset.Icc 1 n | Odd (n / p ^ j)}) ≤ n := by
  sorry

/-- The programs' loop that counts odd quotients exists. -/
theorem Factorial.loop_exists : ∃ x : ℕ → ℕ → ℕ,
    ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2 := by
  sorry

/-- For `p = 1` there is no such loop, so the statements ask for `2 ≤ p`. -/
theorem Factorial.loop_one :
    ¬ ∃ x : ℕ → ℕ, ∀ q, x q = if q < 1 then 0 else x (q / 1) + q / 1 % 2 := by
  sorry

/-- A sieve that starts to cross out at `f k` exists, for every `n`. -/
theorem Factorial.sieve_exists (n : ℕ) (f : ℕ → ℕ) : ∃ S : ℕ → Finset ℕ, S 2 = ∅ ∧
    ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (f k) n | k ∣ m} := by
  sorry

/-- For every split `c` of numbers into groups, the loop and the recursion exist. -/
theorem Factorial.run_exists (t : ℕ) (c : ℕ → List (List ℕ)) :
    ∃ (x : ℕ → ℕ → ℕ) (F : ℕ → ℕ),
      (∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2) ∧
      ∀ m, F m = if m ≤ t then 1 else
        F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod := by
  sorry

/-- The Rust program's sieve. `S k` is what is crossed out when the sieve comes to `k`. If `k` is not
crossed out, it crosses out the multiples of `k` from `k * k` up to `n`. Stopped at any `r` with
`n < r * r`, it leaves exactly the primes up to `n`. -/
theorem Factorial.sieve (n r : ℕ) (S : ℕ → Finset ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (hr : n < r * r) :
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S r) ↔ p.Prime ∧ p ≤ n := by
  sorry

/-- `Factorial.sieve` without `h₀`: with 2 crossed out from the start, 2 is missing. -/
theorem Factorial.sieve_start :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (_hr : n < r * r),
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S r) ↔ p.Prime ∧ p ≤ n := by
  sorry

/-- `Factorial.sieve` without `hr`: for `n = 4`, stopped at 2, the number 4 is left. -/
theorem Factorial.sieve_too_early :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m}),
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S r) ↔ p.Prime ∧ p ≤ n := by
  sorry

/-- The Python program's sieve. It crosses out from `k` itself, and lists each number that is not
crossed out when its turn comes. The list is exactly the primes up to `n`. -/
theorem Factorial.sieve_list (n : ℕ) (S : ℕ → Finset ℕ)
    (h₀ : S 2 = ∅)
    (hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m}) :
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S p) ↔ p.Prime ∧ p ≤ n := by
  sorry

/-- `Factorial.sieve_list` without `h₀`: with 2 crossed out from the start, 2 is missing. -/
theorem Factorial.sieve_list_start :
    ¬ ∀ (n : ℕ) (S : ℕ → Finset ℕ)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m}),
    ∀ p, (2 ≤ p ∧ p ≤ n ∧ p ∉ S p) ↔ p.Prime ∧ p ≤ n := by
  sorry

/-- The recursion gives `n!` for every way `P` to know the primes and every split into groups. -/
theorem Factorial.program (n : ℕ) (P : ℕ → Prop) (hP : ∀ p, P p ↔ p.Prime ∧ p ≤ n)
    (x : ℕ → ℕ → ℕ) (hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (c : ℕ → List (List ℕ))
    (hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧ ∀ p, p ∈ (c m).flatten ↔ P p ∧ p ≤ m)
    (F : ℕ → ℕ) (h₀ : F 0 = 1)
    (hF : ∀ m, 1 ≤ m → m ≤ n → F m = F (m / 2) * F (m / 2) *
      ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) :
    F n = Nat.factorial n := by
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
    F n = Nat.factorial n := by
  sorry

/-- `Factorial.rust` is about something: for every `n` all its hypotheses hold together. -/
theorem Factorial.rust_met (n : ℕ) :
    ∃ (r : ℕ) (S : ℕ → Finset ℕ) (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ),
      (S 2 = ∅) ∧
      (∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m}) ∧
      (n < r * r) ∧
      (∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2) ∧
      (∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r) ∧
      (∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) := by
  sorry

/-- `Factorial.rust` without `h₀`: with 2 crossed out from the start, `2!` comes out as 1. -/
theorem Factorial.rust_start :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (_hr : n < r * r)
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r)
    (_hF : ∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  sorry

/-- `Factorial.rust` without `hr`: for `n = 4`, stopped at 2, `4!` comes out as 96. -/
theorem Factorial.rust_too_early :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r)
    (_hF : ∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  sorry

/-- `Factorial.rust` without `Nodup`: with 2 in two groups, `2!` comes out as 4. -/
theorem Factorial.rust_once :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (_hr : n < r * r)
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S r)
    (_hF : ∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  sorry

/-- `Factorial.rust` without the second half of `hc`: with 2 in no group, `2!` comes out as 1. -/
theorem Factorial.rust_all :
    ¬ ∀ (n r : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc (k * k) n | k ∣ m})
    (_hr : n < r * r)
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → (c m).flatten.Nodup)
    (_hF : ∀ m, m ≤ n → F m = if m ≤ 1 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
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
    F n = Nat.factorial n := by
  sorry

/-- `Factorial.python` is about something: for every `n` all its hypotheses hold together. -/
theorem Factorial.python_met (n : ℕ) :
    ∃ (S : ℕ → Finset ℕ) (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ),
      (S 2 = ∅) ∧
      (∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m}) ∧
      (∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2) ∧
      (∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p) ∧
      (∀ m, m ≤ n → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod) := by
  sorry

/-- `Factorial.python` without `h₀`: with 2 crossed out from the start, `2!` comes out as 1. -/
theorem Factorial.python_start :
    ¬ ∀ (n : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m})
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → (c m).flatten.Nodup ∧
      ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p)
    (_hF : ∀ m, m ≤ n → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  sorry

/-- `Factorial.python` without `Nodup`: with 2 in two groups, `2!` comes out as 4. -/
theorem Factorial.python_once :
    ¬ ∀ (n : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m})
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → ∀ p, p ∈ (c m).flatten ↔ 2 ≤ p ∧ p ≤ m ∧ p ∉ S p)
    (_hF : ∀ m, m ≤ n → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  sorry

/-- `Factorial.python` without the second half of `hc`: with 2 in no group, `2!` comes out as 1. -/
theorem Factorial.python_all :
    ¬ ∀ (n : ℕ) (S : ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ) (c : ℕ → List (List ℕ)) (F : ℕ → ℕ)
    (_h₀ : S 2 = ∅)
    (_hS : ∀ k, 2 ≤ k → S (k + 1) =
      if k ∈ S k then S k else S k ∪ {m ∈ Finset.Icc k n | k ∣ m})
    (_hx : ∀ p q, 2 ≤ p → x p q = if q < p then 0 else x p (q / p) + q / p % 2)
    (_hc : ∀ m, m ≤ n → (c m).flatten.Nodup)
    (_hF : ∀ m, m ≤ n → F m = if m = 0 then 1 else
      F (m / 2) * F (m / 2) * ((c m).map fun l => (l.map fun p => p ^ x p m).prod).prod),
    F n = Nat.factorial n := by
  sorry
