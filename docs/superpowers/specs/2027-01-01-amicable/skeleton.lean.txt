module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Amicable numbers

Two different numbers are amicable when each is the sum of the proper divisors of the other. The tables of the Python
and the Rust program hold these sums, and the two lists hold every pair up to the limit once. The rules of Thabit and
Euler make pairs. Small checks show that the statements mean what they claim and that their conditions are needed.
-/

public section

/-- One walk over a table. `W d m t` is the table `t` after the divisor `d` has walked over it, from place `m`
on in steps of `d`, while the place is not above `L`. At each place `g` makes the new entry from the old one and
`d`. In the end the places `m`, `m + d`, `m + 2 * d` and so on up to `L` have changed once, and no other place
has. `x - m` is used only for `m ≤ x`. -/
theorem Amicable.walk (L : ℕ) (g : ℕ → ℕ → ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (g (t m) d)) else t)
    (d m : ℕ) (t : ℕ → ℕ) (x : ℕ) (hd : 1 ≤ d) :
    W d m t x = if m ≤ x ∧ x ≤ L ∧ d ∣ x - m then g (t x) d else t x := by
  sorry

/-- For every limit and every `g` there are functions `W` and `S` that meet the same equations as in the
theorems on the programs, but on a table with a place for every number. `S d` is the table before `d` walks. -/
theorem Amicable.walk_exists (L : ℕ) (g : ℕ → ℕ → ℕ) :
    ∃ (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ),
      (∀ d m t, 1 ≤ d →
        W d m t = if m ≤ L then W d (m + d) (Function.update t m (g (t m) d)) else t) ∧
      S 1 = (fun _ => 0) ∧ ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d) := by
  sorry

/-- The numbers up to `L` that stand at `2 * d` or a number of steps of `d` after it are those of which `d` is a
proper divisor. `n - 2 * d` is used only for `2 * d ≤ n`. -/
theorem Amicable.place (d n L : ℕ) (hd : 1 ≤ d) :
    (2 * d ≤ n ∧ n ≤ L ∧ d ∣ n - 2 * d) ↔ n ≤ L ∧ d ∈ n.properDivisors := by
  sorry

/-- After the walks of 1, 2, ..., `k` with plain addition, the entry under each `n` up to `L` is the sum of the
proper divisors of `n` that are not above `k`. -/
theorem Amicable.rounds (L : ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (k n : ℕ) (hn : n ≤ L) :
    S (k + 1) n = ∑ d ∈ n.properDivisors with d ≤ k, d := by
  sorry

/-- No number up to `L` has a proper divisor above half of `L`, rounded down. -/
theorem Amicable.half (n L : ℕ) (hn : n ≤ L) :
    ∀ d ∈ n.properDivisors, d ≤ L / 2 := by
  sorry

/-- The table of the Python program, written over a table with a place for every number, where the places above
`L` stay 0. After all walks the entry under each `n` up to `L` is the sum of the proper divisors of `n`. -/
theorem Amicable.table_open (L : ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) :
    ∀ n ≤ L, S (L / 2 + 1) n = ∑ d ∈ n.properDivisors, d := by
  sorry

/-- Without the last of the walks, the entry at twice the half of `L` is too small by that half, rounded down. -/
theorem Amicable.table_early (L : ℕ) (hL : 2 ≤ L) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) :
    S (L / 2) (2 * (L / 2)) + L / 2 = ∑ d ∈ (2 * (L / 2)).properDivisors, d := by
  sorry

/-- Reading the table. Take any table `t` that is right up to `L`, and read it from `c` to `L`, where `c` is 0,
1 or 2. Keep `(a, t a)` when `t a` is above `a` and not above `L` and the entry under it is `a`. This lists
every amicable pair with both numbers up to `L`, each once, in increasing order of the smaller number, and
nothing else. `L + 1 - c` is how many numbers are read; for `c` above `L` there are none. -/
theorem Amicable.scan (L c : ℕ) (hc : c ≤ 2) (t : ℕ → ℕ)
    (ht : ∀ n ≤ L, t n = ∑ d ∈ n.properDivisors, d) (P : List (ℕ × ℕ))
    (hP : P = ((List.range' c (L + 1 - c)).map fun a => (a, t a)).filter
      fun x => x.1 < x.2 ∧ x.2 ≤ L ∧ t x.2 = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a := by
  sorry

/-- The search of the Python program, written over a table with a place for every number. `P` holds every
amicable pair up to `L`, that is with both numbers up to `L`, each once, in increasing order of the smaller
number, and nothing else. -/
theorem Amicable.python_open (L : ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (P : List (ℕ × ℕ))
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = ((List.range (L + 1)).map fun a => (a, S (L / 2 + 1) a)).filter
      fun x => x.1 < x.2 ∧ x.2 ≤ L ∧ S (L / 2 + 1) x.2 = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a := by
  sorry

/-- A table with the places 0 to `L` alone, filled by `W` and `S`, and a table with a place for every number,
filled by `V` and `T` in the same way. After any number of walks the two have the same entries under the numbers
up to `L`. -/
theorem Amicable.same_table (L : ℕ) (g : ℕ → ℕ → ℕ) (V : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (T : ℕ → ℕ → ℕ)
    (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
    (S : ℕ → Fin (L + 1) → ℕ)
    (hV : ∀ d m t, 1 ≤ d →
      V d m t = if m ≤ L then V d (m + d) (Function.update t m (g (t m) d)) else t)
    (h₁ : T 1 = fun _ => 0)
    (hT : ∀ d, 1 ≤ d → T (d + 1) = V d (2 * d) (T d))
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (g (t ⟨m, h⟩) d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (k : ℕ) (n : Fin (L + 1)) :
    S (k + 1) n = T (k + 1) n := by
  sorry

/-- For every limit and every `g` there are functions `W` and `S` on a table with the places 0 to `L` alone that
meet the equations in the theorems on the programs. -/
theorem Amicable.table_exists (L : ℕ) (g : ℕ → ℕ → ℕ) :
    ∃ (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ)
      (S : ℕ → Fin (L + 1) → ℕ),
      (∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
        W d (m + d) (Function.update t ⟨m, h⟩ (g (t ⟨m, h⟩) d)) else t) ∧
      S 1 = (fun _ => 0) ∧ ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d) := by
  sorry

/-- Reading from `c` on gives the same list for a table with the places 0 to `L` alone as for one with a place
for every number, when the two have the same entries under the numbers up to `L`. -/
theorem Amicable.same_list (L c : ℕ) (s : Fin (L + 1) → ℕ) (t : ℕ → ℕ) (h : ∀ n : Fin (L + 1), s n = t n) :
    ((((List.finRange (L + 1)).drop c).map fun a => (a.val, s a)).filter
      fun x => x.1 < x.2 ∧ ∃ h : x.2 < L + 1, s ⟨x.2, h⟩ = x.1) =
    (((List.range' c (L + 1 - c)).map fun a => (a, t a)).filter
      fun x => x.1 < x.2 ∧ x.2 ≤ L ∧ t x.2 = x.1) := by
  sorry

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
    ∀ n : Fin (L + 1), S (L / 2 + 1) n = ∑ d ∈ n.val.properDivisors, d := by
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
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a := by
  sorry

/-- The sum of the proper divisors of `n`, for `n` from 2 on, from the numbers up to the square root of `n`
alone: 1, and for every `d` from 2 on that divides `n`, both `d` and `n / d`. When the two are the same number,
it counts once. -/
theorem Amicable.root (n : ℕ) (hn : 2 ≤ n) :
    ∑ d ∈ n.properDivisors, d =
      1 + ∑ d ∈ Finset.Icc 2 n.sqrt with d ∣ n, if n / d = d then d else d + n / d := by
  sorry

/-- The formula of `Amicable.root` is wrong for `n = 1`. -/
theorem Amicable.root_one :
    ∑ d ∈ Nat.properDivisors 1, d ≠
      1 + ∑ d ∈ Finset.Icc 2 (Nat.sqrt 1) with d ∣ 1, if 1 / d = d then d else d + 1 / d := by
  sorry

/-- Sums of proper divisors: for the numbers 1 to 12, for 15 and 16, and for 220 and 284. -/
theorem Amicable.first_sums :
    ∀ x ∈ ([(1, 0), (2, 1), (3, 1), (4, 3), (5, 1), (6, 6), (7, 1), (8, 7), (9, 4), (10, 8),
      (11, 1), (12, 16), (15, 9), (16, 15), (220, 284), (284, 220)] : List (ℕ × ℕ)),
      ∑ d ∈ x.1.properDivisors, d = x.2 := by
  sorry

/-- The same sum from `d` on, as a recursion over a list: the numbers from `d` on, `k` of them, far enough to
pass the square root of `n`. It stops at the first number whose square is above `n`. `List.rec` and `bif` are
used because Lean's kernel computes them faster than `List.foldr` and `if`. -/
theorem Amicable.by_list_from (n k d : ℕ) (h : n.sqrt < d + k) :
    List.rec (motive := fun _ => ℕ) 1
      (fun d _ r => bif Nat.blt n (d * d) then 1 else bif Nat.beq (n % d) 0 then
        (bif Nat.beq (n / d) d then d else d + n / d) + r else r) (List.range' d k) =
      1 + ∑ e ∈ Finset.Icc d n.sqrt with e ∣ n, if n / e = e then e else e + n / e := by
  sorry

/-- The sum of the proper divisors of `n`, for `n` from 2 up to 10,000, by the recursion of
`Amicable.by_list_from` over the 99 numbers from 2 to 100. -/
theorem Amicable.by_list (n : ℕ) (h2 : 2 ≤ n) (hn : n ≤ 10 ^ 4) :
    ∑ d ∈ n.properDivisors, d = List.rec (motive := fun _ => ℕ) 1
      (fun d _ r => bif Nat.blt n (d * d) then 1 else bif Nat.beq (n % d) 0 then
        (bif Nat.beq (n / d) d then d else d + n / d) + r else r) (List.range' 2 99) := by
  sorry

/-- Add up `n / d`, each rounded down, for all `d` from 1 to `2 ^ j - 1`. The result is at most `j * n`. -/
theorem Amicable.layers (n j : ℕ) : ∑ d ∈ Finset.Ico 1 (2 ^ j), n / d ≤ j * n := by
  sorry

/-- For every `n` up to 100,000,000 the sum of the proper divisors is below `2 ^ 32`. -/
theorem Amicable.small (n : ℕ) (hn : n ≤ 10 ^ 8) : ∑ d ∈ n.properDivisors, d < 2 ^ 32 := by
  sorry

/-- With plain addition and a limit up to 100,000,000, no entry up to the limit reaches `2 ^ 32` after any
number of walks. -/
theorem Amicable.no_overflow (L : ℕ) (hL : L ≤ 10 ^ 8)
    (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) (k n : ℕ) (hn : n ≤ L) :
    S (k + 1) n < 2 ^ 32 := by
  sorry

/-- `S` is the table with plain addition, and `T` the one where every addition keeps only the remainder by `2 ^
32`, as 32-bit numbers do. After any number of walks each entry of `T` is the remainder of the entry of `S`. -/
theorem Amicable.rounds_rust (L : ℕ) (W V : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S T : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m (t m + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hV : ∀ d m t, 1 ≤ d →
      V d m t = if m ≤ L then V d (m + d) (Function.update t m ((t m + d) % 2 ^ 32)) else t)
    (h₁ : T 1 = fun _ => 0)
    (hT : ∀ d, 1 ≤ d → T (d + 1) = V d (2 * d) (T d)) (k n : ℕ) :
    T (k + 1) n = S (k + 1) n % 2 ^ 32 := by
  sorry

/-- The table of the Rust program, written over a table with a place for every number, for every limit up to
100,000,000. Each addition keeps only the remainder by `2 ^ 32`. At the end the entry under each `n` up to `L`
is the sum of the proper divisors of `n`. -/
theorem Amicable.table_rust (L : ℕ) (hL : L ≤ 10 ^ 8)
    (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m ((t m + d) % 2 ^ 32)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) :
    ∀ n ≤ L, S (L / 2 + 1) n = ∑ d ∈ n.properDivisors, d := by
  sorry

/-- The search of the Rust program, written over a table with a place for every number, for every limit up to
100,000,000. `P` holds every amicable pair up to `L`, that is with both numbers up to `L`, each once, in
increasing order of the smaller number, and nothing else. -/
theorem Amicable.rust_open (L : ℕ) (W : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (S : ℕ → ℕ → ℕ)
    (P : List (ℕ × ℕ)) (hL : L ≤ 10 ^ 8)
    (hW : ∀ d m t, 1 ≤ d →
      W d m t = if m ≤ L then W d (m + d) (Function.update t m ((t m + d) % 2 ^ 32)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = ((List.range' 2 (L - 1)).map fun a => (a, S (L / 2 + 1) a)).filter
      fun x => x.2 > x.1 ∧ x.2 ≤ L ∧ S (L / 2 + 1) x.2 = x.1) :
    (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a := by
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
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a := by
  sorry

/-- Two numbers are each the sum of the other's proper divisors exactly when for both of them the sum of all
divisors, the number itself included, is the two numbers together. -/
theorem Amicable.same_sum (a b : ℕ) :
    (∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) ↔
      ∑ d ∈ a.divisors, d = a + b ∧ ∑ d ∈ b.divisors, d = a + b := by
  sorry

/-- The sum of all divisors of `2 ^ n * r` for a prime `r` other than 2. -/
theorem Amicable.sum_one_prime (n r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) :
    ∑ d ∈ (2 ^ n * r).divisors, d = (2 ^ (n + 1) - 1) * (r + 1) := by
  sorry

/-- The sum of all divisors of `2 ^ n * (p * q)` for two different primes `p` and `q`, both other than 2. -/
theorem Amicable.sum_two_primes (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ∑ d ∈ (2 ^ n * (p * q)).divisors, d = (2 ^ (n + 1) - 1) * ((p + 1) * (q + 1)) := by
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
      ∑ d ∈ (2 ^ n * r).properDivisors, d = 2 ^ n * (p * q) := by
  sorry

/-- The rule of Thabit ibn Qurra: the same for `n` from 2 on and one choice of the three numbers.
No subtraction here goes below 0. -/
theorem Amicable.thabit (n p q r : ℕ) (hn : 2 ≤ n) (hp : p = 3 * 2 ^ (n - 1) - 1)
    (hq : q = 3 * 2 ^ n - 1) (hr : r = 9 * 2 ^ (2 * n - 1) - 1)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) :
    2 ^ n * (p * q) < 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d = 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * r).properDivisors, d = 2 ^ n * (p * q) := by
  sorry

/-- Without `2 ≤ n` the rule of Thabit is wrong: for `n = 1` its three numbers are primes, but the sum of the
proper divisors of the first number is not the second. -/
theorem Amicable.thabit_one :
    Nat.Prime (3 * 2 ^ (1 - 1) - 1) ∧ Nat.Prime (3 * 2 ^ 1 - 1) ∧ Nat.Prime (9 * 2 ^ (2 * 1 - 1) - 1) ∧
      ∑ d ∈ (2 ^ 1 * ((3 * 2 ^ (1 - 1) - 1) * (3 * 2 ^ 1 - 1))).properDivisors, d ≠
        2 ^ 1 * (9 * 2 ^ (2 * 1 - 1) - 1) := by
  sorry

/-- Euler's rule needs `0 < m` and `m < n`. First a case with `m = 0`, then one with `n < m`, where Lean reads
`n - m` as 0. In both the three numbers are primes, and the sum of the proper divisors of the first number is
not the second. -/
theorem Amicable.euler_order :
    (∃ n p q r : ℕ, 0 < n ∧ p = (2 ^ (n - 0) + 1) * 2 ^ 0 - 1 ∧ q = (2 ^ (n - 0) + 1) * 2 ^ n - 1 ∧
      r = (2 ^ (n - 0) + 1) ^ 2 * 2 ^ (0 + n) - 1 ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d ≠ 2 ^ n * r) ∧
    ∃ m n p q r : ℕ, 0 < m ∧ n < m ∧ p = (2 ^ (n - m) + 1) * 2 ^ m - 1 ∧
      q = (2 ^ (n - m) + 1) * 2 ^ n - 1 ∧
      r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1 ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d ≠ 2 ^ n * r := by
  sorry

/-- Euler's rule needs all three primes. In each of three cases only two of `p`, `q` and `r` are said to be
primes, and one of the two sums does not come out: first without `p`, then without `q`, then without `r`. -/
theorem Amicable.euler_primes :
    (∃ m n p q r : ℕ, 0 < m ∧ m < n ∧ p = (2 ^ (n - m) + 1) * 2 ^ m - 1 ∧
      q = (2 ^ (n - m) + 1) * 2 ^ n - 1 ∧ r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1 ∧
      q.Prime ∧ r.Prime ∧ ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d ≠ 2 ^ n * r) ∧
    (∃ m n p q r : ℕ, 0 < m ∧ m < n ∧ p = (2 ^ (n - m) + 1) * 2 ^ m - 1 ∧
      q = (2 ^ (n - m) + 1) * 2 ^ n - 1 ∧ r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1 ∧
      p.Prime ∧ r.Prime ∧ ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d ≠ 2 ^ n * r) ∧
    ∃ m n p q r : ℕ, 0 < m ∧ m < n ∧ p = (2 ^ (n - m) + 1) * 2 ^ m - 1 ∧
      q = (2 ^ (n - m) + 1) * 2 ^ n - 1 ∧ r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1 ∧
      p.Prime ∧ q.Prime ∧ ∑ d ∈ (2 ^ n * r).properDivisors, d ≠ 2 ^ n * (p * q) := by
  sorry

/-- For `n` from 2 to 20, the three numbers of Thabit's rule are all primes only when `n` is 2, 4 or 7. -/
theorem Amicable.silent (n : ℕ) (h2 : 2 ≤ n) (hn : n ≤ 20) :
    (Nat.Prime (3 * 2 ^ (n - 1) - 1) ∧ Nat.Prime (3 * 2 ^ n - 1) ∧
      Nat.Prime (9 * 2 ^ (2 * n - 1) - 1)) ↔ n ∈ ([2, 4, 7] : List ℕ) := by
  sorry

/-- 220 and 284, 17,296 and 18,416, and 9,363,584 and 9,437,056: in each pair, each number is the sum of the
proper divisors of the other. -/
theorem Amicable.three :
    ∀ x ∈ ([(220, 284), (17296, 18416), (9363584, 9437056)] : List (ℕ × ℕ)),
      ∑ d ∈ x.1.properDivisors, d = x.2 ∧ ∑ d ∈ x.2.properDivisors, d = x.1 := by
  sorry

/-- For `0 < m < n`, the product `p * q` and the number `r` of Euler's rule are odd, primes or not. -/
theorem Amicable.same_twos (m n : ℕ) (hm : 0 < m) (hmn : m < n) :
    Odd (((2 ^ (n - m) + 1) * 2 ^ m - 1) * ((2 ^ (n - m) + 1) * 2 ^ n - 1)) ∧
      Odd ((2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1) := by
  sorry

/-- 1184 and 1210, Paganini's pair, are amicable. For no `m` and `n` with `0 < m < n` are they the two numbers
of Euler's rule, in either order, primes or not. -/
theorem Amicable.paganini :
    (∑ d ∈ Nat.properDivisors 1184, d = 1210 ∧ ∑ d ∈ Nat.properDivisors 1210, d = 1184) ∧
      ∀ m n a b : ℕ, 0 < m → m < n →
        a = 2 ^ n * (((2 ^ (n - m) + 1) * 2 ^ m - 1) * ((2 ^ (n - m) + 1) * 2 ^ n - 1)) →
        b = 2 ^ n * ((2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1) →
        (a, b) ≠ (1184, 1210) ∧ (a, b) ≠ (1210, 1184) := by
  sorry

/-- `Amicable.rust` needs its bound on `L`. Take the equations of that theorem for the limit 4,346,519,768. Then
the list `P` does not hold 4,312,833,832 and 4,346,519,768, although each of the two is the sum of the proper
divisors of the other. -/
theorem Amicable.rust_limit (W : ℕ → ℕ → (Fin (4346519768 + 1) → ℕ) → Fin (4346519768 + 1) → ℕ)
    (S : ℕ → Fin (4346519768 + 1) → ℕ) (P : List (ℕ × ℕ))
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < 4346519768 + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ ((t ⟨m, h⟩ + d) % 2 ^ 32)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = (((List.finRange (4346519768 + 1)).drop 2).map fun a => (a.val, S (4346519768 / 2 + 1) a)).filter
      fun x => x.2 > x.1 ∧ ∃ h : x.2 < 4346519768 + 1, S (4346519768 / 2 + 1) ⟨x.2, h⟩ = x.1) :
    (4312833832, 4346519768) ∉ P ∧
      ∑ d ∈ Nat.properDivisors 4312833832, d = 4346519768 ∧
      ∑ d ∈ Nat.properDivisors 4346519768, d = 4312833832 := by
  sorry

/-- The numbers `a` from 2 to 2,499. Let `b` be what the recursion of `Amicable.by_list` gives for `a`. If `b`
is above `a` and not above 10,000, and the recursion gives `a` for `b`, then `(a, b)` is one of five pairs.
`decide +kernel` can settle this, within the usual limits. -/
theorem Amicable.first_part :
    ∀ a ∈ List.range' 2 2498, (fun b => a < b → b ≤ 10 ^ 4 →
      List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt b (d * d) then 1 else
        bif Nat.beq (b % d) 0 then (bif Nat.beq (b / d) d then d else d + b / d) + r else r) (List.range' 2 99) = a →
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] : List (ℕ × ℕ)))
      (List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt a (d * d) then 1 else
        bif Nat.beq (a % d) 0 then (bif Nat.beq (a / d) d then d else d + a / d) + r else r) (List.range' 2 99)) := by
  sorry

/-- The same as `Amicable.first_part`, for the numbers `a` from 2,500 to 4,999. -/
theorem Amicable.second_part :
    ∀ a ∈ List.range' 2500 2500, (fun b => a < b → b ≤ 10 ^ 4 →
      List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt b (d * d) then 1 else
        bif Nat.beq (b % d) 0 then (bif Nat.beq (b / d) d then d else d + b / d) + r else r) (List.range' 2 99) = a →
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] : List (ℕ × ℕ)))
      (List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt a (d * d) then 1 else
        bif Nat.beq (a % d) 0 then (bif Nat.beq (a / d) d then d else d + a / d) + r else r) (List.range' 2 99)) := by
  sorry

/-- The same as `Amicable.first_part`, for the numbers `a` from 5,000 to 7,499. -/
theorem Amicable.third_part :
    ∀ a ∈ List.range' 5000 2500, (fun b => a < b → b ≤ 10 ^ 4 →
      List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt b (d * d) then 1 else
        bif Nat.beq (b % d) 0 then (bif Nat.beq (b / d) d then d else d + b / d) + r else r) (List.range' 2 99) = a →
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] : List (ℕ × ℕ)))
      (List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt a (d * d) then 1 else
        bif Nat.beq (a % d) 0 then (bif Nat.beq (a / d) d then d else d + a / d) + r else r) (List.range' 2 99)) := by
  sorry

/-- The same as `Amicable.first_part`, for the numbers `a` from 7,500 to 9,999. -/
theorem Amicable.fourth_part :
    ∀ a ∈ List.range' 7500 2500, (fun b => a < b → b ≤ 10 ^ 4 →
      List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt b (d * d) then 1 else
        bif Nat.beq (b % d) 0 then (bif Nat.beq (b / d) d then d else d + b / d) + r else r) (List.range' 2 99) = a →
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] : List (ℕ × ℕ)))
      (List.rec (motive := fun _ => ℕ) 1 (fun d _ r => bif Nat.blt a (d * d) then 1 else
        bif Nat.beq (a % d) 0 then (bif Nat.beq (a / d) d then d else d + a / d) + r else r) (List.range' 2 99)) := by
  sorry

/-- There are exactly five amicable pairs with both numbers up to 10,000: 220 and 284, 1184 and 1210, 2620 and
2924, 5020 and 5564, 6232 and 6368. -/
theorem Amicable.five (a b : ℕ) :
    (a < b ∧ b ≤ 10 ^ 4 ∧ ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) ↔
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] :
        List (ℕ × ℕ)) := by
  sorry

/-- The list `P` of the Python program for the limit 10,000, with the equations of `Amicable.python`: these five
pairs, in this order. -/
theorem Amicable.printed (W : ℕ → ℕ → (Fin (10 ^ 4 + 1) → ℕ) → Fin (10 ^ 4 + 1) → ℕ)
    (S : ℕ → Fin (10 ^ 4 + 1) → ℕ) (P : List (ℕ × ℕ))
    (hW : ∀ d m t, 1 ≤ d → W d m t = if h : m < 10 ^ 4 + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t)
    (h₀ : S 1 = fun _ => 0)
    (hS : ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d))
    (hP : P = ((List.finRange (10 ^ 4 + 1)).map fun a => (a.val, S (10 ^ 4 / 2 + 1) a)).filter
      fun x => x.1 < x.2 ∧ ∃ h : x.2 < 10 ^ 4 + 1, S (10 ^ 4 / 2 + 1) ⟨x.2, h⟩ = x.1) :
    P = [(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] := by
  sorry
