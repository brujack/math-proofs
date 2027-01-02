import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.NumberTheory.Divisors

/-- The table of the Python program, for every limit `L`. It has the places 0 to `L` and no other, so a program
that reads or writes outside it cannot be written this way. At first each entry is 0. Then every `d` from 1 to
half of `L`, rounded down, walks: it adds itself to the entries at `2 * d`, `3 * d` and so on, up to `L`. `W` is
this walk, one step at a time, and `S d` is the table before `d` walks. At the end the entry under each `n` is
the sum of the proper divisors of `n`. -/
theorem Amicable.table (L : ℕ) (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
    (S : ℕ → Fin (L + 1) → ℕ)
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) :
    ∀ n : Fin (L + 1), S (L / 2 + 1) n = ∑ d ∈ n.val.properDivisors, d :=
  sorry

/-- The Python program's search, for every limit `L`. `W` and `S` fill the table as in `Amicable.table`, and `P`
is the list of pairs that the program finds when it reads the table from 0 to `L`. It looks at the entry of the
second number only after the test that this number is a place of the table. The first numbers of the pairs in
`P` increase, so no pair stands there twice. And `(a, b)` is in `P` exactly when `a < b ≤ L` and each of `a` and
`b` is the sum of the proper divisors of the other. A pair is up to `L` when both its numbers are. -/
theorem Amicable.python (L : ℕ) (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
    (S : ℕ → Fin (L + 1) → ℕ) (P : List (ℕ × ℕ))
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = ((List.finRange (L + 1)).map fun a => (a.val, S (L / 2 + 1) a)).filter
      fun x => x.1 < x.2 ∧ ∃ h : x.2 < L + 1, S (L / 2 + 1) ⟨x.2, h⟩ = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a :=
  sorry

/-- The Rust program's search, for every limit `L` up to 100,000,000. `W` and `S` fill the table, with the
places 0 to `L` and no other, as in `Amicable.table`, but each addition keeps only the remainder by `2 ^ 32`, as
32-bit numbers do. `P` is the list of pairs that the program writes when it reads the table from 2 to `L`; `drop
2` leaves 0 and 1 out. It looks at the entry of the second number only after the test that this number is a
place of the table. The first numbers of the pairs in `P` increase, and `(a, b)` is in `P` exactly when `a < b ≤
L` and each of `a` and `b` is the sum of the proper divisors of the other. A pair is up to `L` when both its
numbers are. -/
theorem Amicable.rust (L : ℕ) (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
    (S : ℕ → Fin (L + 1) → ℕ) (P : List (ℕ × ℕ)) (hL : L ≤ 10 ^ 8)
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ ((t ⟨m, h⟩ + d) % 2 ^ 32)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = (((List.finRange (L + 1)).drop 2).map fun a => (a.val, S (L / 2 + 1) a)).filter
      fun x => x.2 > x.1 ∧ ∃ h : x.2 < L + 1, S (L / 2 + 1) ⟨x.2, h⟩ = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a :=
  sorry

/-- Euler's wider rule. Take `m` and `n` with `0 < m < n`, and work out the three numbers `p`, `q` and `r`. If
all three are primes, then `2 ^ n * (p * q)` and `2 ^ n * r` are an amicable pair, and the first is the smaller
one. No subtraction here goes below 0, where Lean would stop at 0. -/
theorem Amicable.euler (m n p q r : ℕ) (hm : 0 < m) (hmn : m < n)
    (hp : p = (2 ^ (n - m) + 1) * 2 ^ m - 1) (hq : q = (2 ^ (n - m) + 1) * 2 ^ n - 1)
    (hr : r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) :
    2 ^ n * (p * q) < 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d = 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * r).properDivisors, d = 2 ^ n * (p * q) :=
  sorry

/-- There are exactly five amicable pairs with both numbers up to 10,000: 220 and 284, 1184 and 1210, 2620 and
2924, 5020 and 5564, 6232 and 6368. -/
theorem Amicable.five (a b : ℕ) :
    (a < b ∧ b ≤ 10 ^ 4 ∧ ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) ↔
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] :
        List (ℕ × ℕ)) :=
  sorry
