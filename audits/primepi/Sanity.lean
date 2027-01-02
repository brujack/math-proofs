import PrimepiChallenge
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

-- Sanity theorems for the audit of `primepi`. Each `_unfold` theorem writes a challenge statement out
-- again, so a change in the audited text cannot pass silently. Each `_applied` theorem takes a challenge
-- statement as its hypothesis and draws published values from it: it would have no proof if the
-- statement were empty or gave another value. Each `_numbers` theorem works the method out for the same
-- x, without the statement, and finds the published value. Each `_can_run` theorem shows that all the
-- conditions of a statement can hold together. None of them cites the sorry-bodied challenge theorems
-- as proofs.
--
-- The published values are from the On-Line Encyclopedia of Integer Sequences, https://oeis.org, as it
-- stood on 2027-01-02: A006880 (the number of primes up to 10^n: 25, 168 and 1229 for n = 2, 3 and 4),
-- A000720 (the number of primes up to n), A000040 (the primes), A008683 (the Möbius function) and
-- A020639 (the smallest prime factor).

-- A000040, the primes up to 97.
def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

-- A000720, the number of primes up to n, for n from 0 to 500.
def counts : List ℕ :=
  [0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10,
  11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16,
  16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21,
  22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26,
  27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30,
  31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35,
  36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40,
  40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45,
  46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47,
  48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53,
  53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57,
  58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62,
  62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66,
  66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68,
  68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72,
  73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77,
  77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80,
  80, 80, 80, 80, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 84, 84, 84, 84, 84, 84,
  85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 88, 88, 88, 88, 89, 89,
  90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92,
  93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95]

-- A008683 for 1 to 42. The 0 at the front is for the number 0.
def signs : List ℤ :=
  [0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 0,
  -1, -1, -1, 0, 1, 1, 1, 0, -1, 1, 1, 0, -1, -1]

-- A020639 for 1 to 42. The 2 at the front is for the number 0, as in Mathlib.
def factors : List ℕ :=
  [2, 1, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 13, 2, 3, 2, 17, 2, 19, 2, 3, 2, 23, 2, 5, 2, 3, 2, 29,
  2, 31, 2, 3, 2, 5, 2, 37, 2, 3, 2, 41, 2]

-- Mathlib's functions, with the published values where the tables have them. The kernel can compute with
-- these, and the four theorems below show that they are Mathlib's functions everywhere.
noncomputable def prime (i : ℕ) : ℕ := if i < 25 then primes.getD i 0 else Nat.nth Nat.Prime i
noncomputable def count (n : ℕ) : ℕ := if n ≤ 500 then counts.getD n 0 else Nat.primeCounting n
noncomputable def sign (n : ℕ) : ℤ :=
  if n ≤ 42 then signs.getD n 0 else ArithmeticFunction.moebius n
def factor (n : ℕ) : ℕ := if n ≤ 42 then factors.getD n 0 else n.minFac

theorem counts_published : ∀ n ≤ 500, Nat.primeCounting n = counts.getD n 0 := by
  have step : ∀ n < 500, counts.getD (n + 1) 0 =
      counts.getD n 0 + if (n + 1).Prime then 1 else 0 := by decide +kernel
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [step n (by omega), ← ih (by omega)]
    exact Nat.count_succ _ _

theorem count_is : Nat.primeCounting = count := by
  funext n
  unfold count
  split_ifs with h
  · exact counts_published n h
  · rfl

theorem prime_is : Nat.nth Nat.Prime = prime := by
  funext i
  unfold prime
  split_ifs with h
  · have a : ∀ i < 25, (primes.getD i 0).Prime ∧ counts.getD (primes.getD i 0) 0 = i + 1 ∧
        primes.getD i 0 ≤ 500 := by decide +kernel
    obtain ⟨b, c, d⟩ := a i h
    have e := counts_published _ d
    have f : Nat.primeCounting (primes.getD i 0) = Nat.count Nat.Prime (primes.getD i 0) + 1 := by
      change Nat.count Nat.Prime (primes.getD i 0 + 1) = _
      rw [Nat.count_succ, ite_eq_left b]
    have g : Nat.count Nat.Prime (primes.getD i 0) = i := by omega
    have k := Nat.nth_count b
    rw [g] at k
    exact k
  · rfl

theorem sign_is : (ArithmeticFunction.moebius : ℕ → ℤ) = sign := by
  funext n
  unfold sign
  split_ifs with h
  · revert n; decide +kernel
  · rfl

theorem factor_is : Nat.minFac = factor := by
  funext n
  unfold factor
  split_ifs with h
  · revert n; decide +kernel
  · rfl

theorem root_100 : Nat.sqrt 100 = 10 := (Nat.eq_sqrt.2 ⟨by omega, by omega⟩).symm
theorem root_1000 : Nat.sqrt 1000 = 31 := (Nat.eq_sqrt.2 ⟨by omega, by omega⟩).symm
theorem root_10000 : Nat.sqrt 10000 = 100 := (Nat.eq_sqrt.2 ⟨by omega, by omega⟩).symm

-- The method `legendre`, written out again.
theorem legendre_unfold :
    (type_of% @Primepi.legendre) =
      (∀ (x : ℕ),
      (1 ≤ x) →
      ∀ (D : ℕ → ℕ → ℕ → ℤ),
      (∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) →
      (x : ℤ) - D x (Nat.primeCounting x.sqrt) 0 + Nat.primeCounting x.sqrt - 1 =
      Nat.primeCounting x) :=
  rfl

-- The method `meissel`, written out again.
theorem meissel_unfold :
    (type_of% @Primepi.meissel) =
      (∀ (x c : ℕ),
      (0 < c) →
      (c * c * c ≤ x) →
      ∀ (T : ℕ → ℤ),
      (∀ z ≤ x / c, T z = Nat.primeCounting z) →
      ∀ (D : ℕ → ℕ → ℕ → ℤ),
      (∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + D y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) →
      (x : ℤ) - D x (Nat.primeCounting x.sqrt) 0 + Nat.primeCounting x.sqrt - 1 =
      Nat.primeCounting x) :=
  rfl

-- The method `table`, written out again.
theorem table_unfold :
    (type_of% @Primepi.table) =
      (∀ (x : ℕ),
      (1 ≤ x) →
      ∀ (S : ℕ → (ℕ → ℤ) × (ℕ → ℤ)),
      (∀ v, 1 ≤ v → v ≤ x.sqrt → (S 1).1 v = v - 1) →
      (∀ k, 1 ≤ k → k ≤ x.sqrt → (S 1).2 k = ((x / k : ℕ) : ℤ) - 1) →
      (∀ p, 2 ≤ p → p ≤ x.sqrt → S p =
      if (S (p - 1)).1 p = (S (p - 1)).1 (p - 1) then S (p - 1)
      else
        ((List.range' (p * p) (x.sqrt + 1 - p * p)).reverse.foldl
            (fun L v => Function.update L v (L v - (L (v / p) - (S (p - 1)).1 (p - 1))))
            (S (p - 1)).1,
          (List.range' 1 (min x.sqrt (x / (p * p)))).foldl
            (fun L k => Function.update L k
              (L k - ((if k * p ≤ x.sqrt then L (k * p) else (S (p - 1)).1 (x / (k * p))) -
                (S (p - 1)).1 (p - 1))))
            (S (p - 1)).2)) →
      (S x.sqrt).2 1 = Nat.primeCounting x) :=
  rfl

-- The method `lmo`, written out again.
theorem lmo_unfold :
    (type_of% @Primepi.lmo) =
      (∀ (x y : ℕ),
      (1 ≤ x) →
      (x < (y + 1) * (y + 1) * (y + 1)) →
      (y * y ≤ x) →
      ∀ (T : ℕ → ℤ),
      (∀ n ≤ x / y, T n = Nat.primeCounting n) →
      ∀ (C : ℕ → ℕ → ℕ → ℕ),
      (∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card) →
      ∀ (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ),
      (∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1)) →
      ∑ n ∈ Finset.Icc 1 y, ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) +
      ∑ b ∈ Finset.range (Nat.primeCounting y),
        ((if b < Nat.primeCounting y.sqrt then
            (A b (((List.range' (y / Nat.nth Nat.Prime b + 1) (y - y / Nat.nth Nat.Prime b)).reverse.filter
                fun m => ArithmeticFunction.moebius m ≠ 0 ∧ Nat.nth Nat.Prime b < m.minFac).map
              fun m => (x / Nat.nth Nat.Prime b / m, ArithmeticFunction.moebius m))).1
          else
            (A b ((List.range' (b + 1) (Nat.primeCounting
                (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b))) - (b + 1))).reverse.map
              fun j => (x / Nat.nth Nat.Prime b / Nat.nth Nat.Prime j, (-1 : ℤ)))).1) +
          ((Nat.primeCounting y : ℤ) - (max (b + 1) (Nat.primeCounting
            (min y (x / (Nat.nth Nat.Prime b * Nat.nth Nat.Prime b)))) : ℕ))) +
      Nat.primeCounting y - 1 -
      ∑ q ∈ (Finset.Ioc y x.sqrt).filter Nat.Prime, (T (x / q) - T q + 1) =
      Nat.primeCounting x) :=
  rfl

-- The recursion of `legendre` (`look` is false) and of `meissel` (`look` is true), cut off after `n`
-- calls. `p` is the list of primes, and `T` the sheet.
def loop (look : Bool) (T : ℕ → ℤ) (p : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | n + 1, y, b, i =>
    if b ≤ i then 0
    else if y / p i < p i then (b : ℤ) - i
    else if look = true ∧ y / p i < p i * p i then T (y / p i) - i + 1 + loop look T p n y b (i + 1)
    else ((y / p i : ℕ) : ℤ) - loop look T p n (y / p i) i 0 + loop look T p n y b (i + 1)

theorem loop_succ (look : Bool) (T : ℕ → ℤ) (p : ℕ → ℕ) (n y b i : ℕ) :
    loop look T p (n + 1) y b i =
      if b ≤ i then 0
      else if y / p i < p i then (b : ℤ) - i
      else if look = true ∧ y / p i < p i * p i then
        T (y / p i) - i + 1 + loop look T p n y b (i + 1)
      else ((y / p i : ℕ) : ℤ) - loop look T p n (y / p i) i 0 + loop look T p n y b (i + 1) := rfl

-- With enough calls, more of them change nothing.
theorem loop_enough (look : Bool) (T : ℕ → ℤ) (n y b i : ℕ) (h : y + (b - i) < n) :
    loop look T (Nat.nth Nat.Prime) (n + 1) y b i = loop look T (Nat.nth Nat.Prime) n y b i := by
  induction n generalizing y b i with
  | zero => omega
  | succ n ih =>
    rw [loop_succ look T _ (n + 1) y b i, loop_succ look T _ n y b i]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · rw [ih y b (i + 1) (by omega)]
    · have p2 := (Nat.prime_nth_prime i).two_le
      have a := Nat.add_two_le_nth_prime i
      have c := Nat.div_mul_le_self y (Nat.nth Nat.Prime i)
      have d := Nat.mul_le_mul_left (y / Nat.nth Nat.Prime i) p2
      rw [ih _ i 0 (by omega), ih y b (i + 1) (by omega)]

theorem loop_more (look : Bool) (T : ℕ → ℤ) (k n y b i : ℕ) (h : y + (b - i) < n) :
    loop look T (Nat.nth Nat.Prime) (n + k) y b i = loop look T (Nat.nth Nat.Prime) n y b i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, loop_enough _ _ _ _ _ _ (by omega), ih]

-- The whole recursion: as many calls as it can need.
def run (look : Bool) (T : ℕ → ℤ) (p : ℕ → ℕ) (y b i : ℕ) : ℤ := loop look T p (y + (b - i) + 1) y b i

theorem run_is (look : Bool) (T : ℕ → ℤ) (y b i : ℕ) :
    run look T (Nat.nth Nat.Prime) y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if look = true ∧ y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + run look T (Nat.nth Nat.Prime) y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) -
        run look T (Nat.nth Nat.Prime) (y / Nat.nth Nat.Prime i) i 0 +
        run look T (Nat.nth Nat.Prime) y b (i + 1) := by
  have up : ∀ y' b' i', y' + (b' - i') < y + (b - i) →
      loop look T (Nat.nth Nat.Prime) (y + (b - i)) y' b' i' =
        run look T (Nat.nth Nat.Prime) y' b' i' := by
    intro y' b' i' h
    have := loop_more look T (y + (b - i) - (y' + (b' - i') + 1)) (y' + (b' - i') + 1) y' b' i'
      (by omega)
    rw [show y' + (b' - i') + 1 + (y + (b - i) - (y' + (b' - i') + 1)) = y + (b - i) by omega]
      at this
    exact this
  conv_lhs => rw [run, loop_succ]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rw [up y b (i + 1) (by omega)]
  · have p2 := (Nat.prime_nth_prime i).two_le
    have a := Nat.add_two_le_nth_prime i
    have c := Nat.div_mul_le_self y (Nat.nth Nat.Prime i)
    have d := Nat.mul_le_mul_left (y / Nat.nth Nat.Prime i) p2
    rw [up _ i 0 (by omega), up y b (i + 1) (by omega)]

theorem legendre_run : ∀ y b i, run false (fun _ => 0) (Nat.nth Nat.Prime) y b i =
    if b ≤ i then 0
    else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
    else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) -
      run false (fun _ => 0) (Nat.nth Nat.Prime) (y / Nat.nth Nat.Prime i) i 0 +
      run false (fun _ => 0) (Nat.nth Nat.Prime) y b (i + 1) := by
  intro y b i
  rw [run_is]
  simp

theorem meissel_run (T : ℕ → ℤ) : ∀ y b i, run true T (Nat.nth Nat.Prime) y b i =
    if b ≤ i then 0
    else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
    else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
      T (y / Nat.nth Nat.Prime i) - i + 1 + run true T (Nat.nth Nat.Prime) y b (i + 1)
    else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) -
      run true T (Nat.nth Nat.Prime) (y / Nat.nth Nat.Prime i) i 0 +
      run true T (Nat.nth Nat.Prime) y b (i + 1) := by
  intro y b i
  rw [run_is]
  simp

theorem legendre_numbers :
    (100 : ℤ) - run false (fun _ => 0) prime 100 4 0 + 4 - 1 = 25 ∧
    (1000 : ℤ) - run false (fun _ => 0) prime 1000 11 0 + 11 - 1 = 168 ∧
    (10000 : ℤ) - run false (fun _ => 0) prime 10000 25 0 + 25 - 1 = 1229 := by
  decide +kernel

theorem legendre_applied (h : type_of% @Primepi.legendre) :
    Nat.primeCounting 100 = 25 ∧ Nat.primeCounting 1000 = 168 ∧ Nat.primeCounting 10000 = 1229 := by
  have a := h 100 (by omega) _ legendre_run
  have b := h 1000 (by omega) _ legendre_run
  have c := h 10000 (by omega) _ legendre_run
  have n := legendre_numbers
  rw [root_100, counts_published 10 (by omega), prime_is] at a
  rw [root_1000, counts_published 31 (by omega), prime_is] at b
  rw [root_10000, counts_published 100 (by omega), prime_is] at c
  change (100 : ℤ) - run false (fun _ => 0) prime 100 4 0 + 4 - 1 = _ at a
  change (1000 : ℤ) - run false (fun _ => 0) prime 1000 11 0 + 11 - 1 = _ at b
  change (10000 : ℤ) - run false (fun _ => 0) prime 10000 25 0 + 25 - 1 = _ at c
  omega

theorem legendre_can_run : ∃ D : ℕ → ℕ → ℕ → ℤ, ∀ y b i, D y b i =
    if b ≤ i then 0
    else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
    else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 + D y b (i + 1) :=
  ⟨_, legendre_run⟩

-- The sheet of `meissel`: the published counts up to its end, and -1 beyond it. Its ends are
-- 100 / 4 = 25, 1000 / 10 = 100 and 10000 / 21 = 476.
def sheet (last n : ℕ) : ℤ := if n ≤ last then (counts.getD n 0 : ℤ) else -1

theorem sheet_right (last : ℕ) (hl : last ≤ 500) :
    ∀ n ≤ last, sheet last n = Nat.primeCounting n := by
  intro n hn
  rw [sheet, ite_eq_left hn, counts_published n (by omega)]

theorem meissel_numbers :
    (100 : ℤ) - run true (sheet 25) prime 100 4 0 + 4 - 1 = 25 ∧
    (1000 : ℤ) - run true (sheet 100) prime 1000 11 0 + 11 - 1 = 168 ∧
    (10000 : ℤ) - run true (sheet 476) prime 10000 25 0 + 25 - 1 = 1229 := by
  decide +kernel

theorem meissel_applied (h : type_of% @Primepi.meissel) :
    Nat.primeCounting 100 = 25 ∧ Nat.primeCounting 1000 = 168 ∧ Nat.primeCounting 10000 = 1229 := by
  have a := h 100 4 (by omega) (by omega) _ (sheet_right 25 (by omega)) _ (meissel_run _)
  have b := h 1000 10 (by omega) (by omega) _ (sheet_right 100 (by omega)) _ (meissel_run _)
  have c := h 10000 21 (by omega) (by omega) _ (sheet_right 476 (by omega)) _ (meissel_run _)
  have n := meissel_numbers
  rw [root_100, counts_published 10 (by omega), prime_is] at a
  rw [root_1000, counts_published 31 (by omega), prime_is] at b
  rw [root_10000, counts_published 100 (by omega), prime_is] at c
  change (100 : ℤ) - run true (sheet 25) prime 100 4 0 + 4 - 1 = _ at a
  change (1000 : ℤ) - run true (sheet 100) prime 1000 11 0 + 11 - 1 = _ at b
  change (10000 : ℤ) - run true (sheet 476) prime 10000 25 0 + 25 - 1 = _ at c
  omega

theorem meissel_can_run (x : ℕ) (hx : 1 ≤ x) : ∃ (c : ℕ) (T : ℕ → ℤ) (D : ℕ → ℕ → ℕ → ℤ),
    0 < c ∧ c * c * c ≤ x ∧ (∀ z ≤ x / c, T z = Nat.primeCounting z) ∧ ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + D y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1) :=
  ⟨1, fun n => (Nat.primeCounting n : ℤ), run true (fun n => (Nat.primeCounting n : ℤ))
    (Nat.nth Nat.Prime), by omega, by omega, fun _ _ => rfl, meissel_run _⟩

-- One turn of `table` for the number p, as the statement has it, for the root r of x.
def turn (x r p : ℕ) (s : (ℕ → ℤ) × (ℕ → ℤ)) : (ℕ → ℤ) × (ℕ → ℤ) :=
  if s.1 p = s.1 (p - 1) then s
  else
    ((List.range' (p * p) (r + 1 - p * p)).reverse.foldl
        (fun L v => Function.update L v (L v - (L (v / p) - s.1 (p - 1)))) s.1,
      (List.range' 1 (min r (x / (p * p)))).foldl
        (fun L k => Function.update L k
          (L k - ((if k * p ≤ r then L (k * p) else s.1 (x / (k * p))) - s.1 (p - 1)))) s.2)

-- The two lists after the number p. Outside their places they hold 7, which is wrong everywhere.
def lists (x r : ℕ) : ℕ → (ℕ → ℤ) × (ℕ → ℤ)
  | 0 => (fun _ => 7, fun _ => 7)
  | 1 => (fun v => if 1 ≤ v ∧ v ≤ r then v - 1 else 7,
      fun k => if 1 ≤ k ∧ k ≤ r then ((x / k : ℕ) : ℤ) - 1 else 7)
  | p + 2 => turn x r (p + 2) (lists x r (p + 1))

theorem lists_run (x : ℕ) :
    (∀ v, 1 ≤ v → v ≤ x.sqrt → (lists x x.sqrt 1).1 v = v - 1) ∧
    (∀ k, 1 ≤ k → k ≤ x.sqrt → (lists x x.sqrt 1).2 k = ((x / k : ℕ) : ℤ) - 1) ∧
    ∀ p, 2 ≤ p → p ≤ x.sqrt →
      lists x x.sqrt p = turn x x.sqrt p (lists x x.sqrt (p - 1)) := by
  refine ⟨fun v h1 h2 => ?_, fun k h1 h2 => ?_, fun p hp _ => ?_⟩
  · simp [lists, h1, h2]
  · simp [lists, h1, h2]
  · obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
    rfl

theorem table_numbers : (lists 100 10 10).2 1 = 25 ∧ (lists 1000 31 31).2 1 = 168 := by
  decide +kernel

theorem table_applied (h : type_of% @Primepi.table) :
    Nat.primeCounting 100 = 25 ∧ Nat.primeCounting 1000 = 168 := by
  obtain ⟨a, b, c⟩ := lists_run 100
  obtain ⟨d, e, f⟩ := lists_run 1000
  have u := h 100 (by omega) (lists 100 (Nat.sqrt 100)) a b c
  have v := h 1000 (by omega) (lists 1000 (Nat.sqrt 1000)) d e f
  rw [root_100, table_numbers.1] at u
  rw [root_1000, table_numbers.2] at v
  omega

theorem table_can_run (x : ℕ) : ∃ S : ℕ → (ℕ → ℤ) × (ℕ → ℤ),
    (∀ v, 1 ≤ v → v ≤ x.sqrt → (S 1).1 v = v - 1) ∧
    (∀ k, 1 ≤ k → k ≤ x.sqrt → (S 1).2 k = ((x / k : ℕ) : ℤ) - 1) ∧
    ∀ p, 2 ≤ p → p ≤ x.sqrt → S p = turn x x.sqrt p (S (p - 1)) :=
  ⟨_, lists_run x⟩

-- The cut of the programs is 1 * 4 = 4 for x = 100, 2 * 10 = 20 for x = 1000 and 2 * 21 = 42 for
-- x = 10000. The sheets end at 100 / 4 = 25, 1000 / 20 = 50 and 10000 / 42 = 238.
theorem root_4 : Nat.sqrt 4 = 2 := (Nat.eq_sqrt.2 ⟨by omega, by omega⟩).symm
theorem root_10 : Nat.sqrt 10 = 3 := (Nat.eq_sqrt.2 ⟨by omega, by omega⟩).symm
theorem root_20 : Nat.sqrt 20 = 4 := (Nat.eq_sqrt.2 ⟨by omega, by omega⟩).symm
theorem root_31 : Nat.sqrt 31 = 5 := (Nat.eq_sqrt.2 ⟨by omega, by omega⟩).symm
theorem root_42 : Nat.sqrt 42 = 6 := (Nat.eq_sqrt.2 ⟨by omega, by omega⟩).symm

-- The sum of all leaves and the products of two large primes, as the README of the programs gives them,
-- with every leaf counted afresh.
theorem lmo_numbers : ∀ t ∈ [(100, 4, 10, 25), (1000, 20, 31, 168), (10000, 42, 100, 1229)],
    ∑ n ∈ Finset.Icc 1 t.2.1, sign n * ((t.1 / n : ℕ) : ℤ) -
      ∑ b ∈ Finset.range (count t.2.1), ∑ m ∈ (Finset.Icc 2 t.2.1).filter
          (fun m => t.2.1 < m * prime b ∧ prime b < factor m),
        sign m * (((Finset.Icc 1 (t.1 / (m * prime b))).filter
          fun n => ∀ i < b, ¬ prime i ∣ n).card : ℤ) +
      count t.2.1 - 1 -
      ∑ q ∈ (Finset.Ioc t.2.1 t.2.2.1).filter (fun q => q ∈ primes),
        ((count (t.1 / q) : ℤ) - count q + 1) = (t.2.2.2 : ℤ) := by
  decide +kernel

theorem primes_to_100 (a b : ℕ) (hb : b ≤ 100) :
    (Finset.Ioc a b).filter Nat.Prime = (Finset.Ioc a b).filter (fun q => q ∈ primes) := by
  have k : ∀ q ≤ 100, q.Prime ↔ q ∈ primes := by decide +kernel
  exact Finset.filter_congr fun q hq => k q ((Finset.mem_Ioc.1 hq).2.trans hb)

theorem lmo_applied (h : type_of% @Primepi.lmo) :
    Nat.primeCounting 100 = 25 ∧ Nat.primeCounting 1000 = 168 ∧ Nat.primeCounting 10000 = 1229 := by
  refine ⟨Nat.cast_injective (R := ℤ) ?_, Nat.cast_injective (R := ℤ) ?_,
    Nat.cast_injective (R := ℤ) ?_⟩
  · rw [← h 100 4 (by omega) (by omega) (by omega) _ (sheet_right 25 (by omega)) _
      (fun _ _ _ => rfl) _ (fun _ _ => rfl), root_100, root_10, root_4,
      primes_to_100 _ _ (by omega), prime_is, count_is, sign_is, factor_is]
    decide +kernel
  · rw [← h 1000 20 (by omega) (by omega) (by omega) _ (sheet_right 50 (by omega)) _
      (fun _ _ _ => rfl) _ (fun _ _ => rfl), root_1000, root_31, root_20,
      primes_to_100 _ _ (by omega), prime_is, count_is, sign_is, factor_is]
    decide +kernel
  · rw [← h 10000 42 (by omega) (by omega) (by omega) _ (sheet_right 238 (by omega)) _
      (fun _ _ _ => rfl) _ (fun _ _ => rfl), root_10000, root_100, root_42,
      primes_to_100 _ _ (by omega), prime_is, count_is, sign_is, factor_is]
    decide +kernel

theorem lmo_can_run (x : ℕ) (hx : 1 ≤ x) : ∃ (y : ℕ) (T : ℕ → ℤ) (C : ℕ → ℕ → ℕ → ℕ)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ), 1 ≤ x ∧ x < (y + 1) * (y + 1) * (y + 1) ∧ y * y ≤ x ∧
    (∀ n ≤ x / y, T n = Nat.primeCounting n) ∧
    (∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card) ∧
    ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1) := by
  refine ⟨x.sqrt, fun n => Nat.primeCounting n, _, _, hx, ?_, Nat.sqrt_le x, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl⟩
  exact (Nat.lt_succ_sqrt x).trans_le (Nat.le_mul_of_pos_right _ (by omega))

#print axioms counts_published
#print axioms count_is
#print axioms prime_is
#print axioms sign_is
#print axioms factor_is
#print axioms root_100
#print axioms root_1000
#print axioms root_10000
#print axioms legendre_unfold
#print axioms meissel_unfold
#print axioms table_unfold
#print axioms lmo_unfold
#print axioms loop_succ
#print axioms loop_enough
#print axioms loop_more
#print axioms run_is
#print axioms legendre_run
#print axioms meissel_run
#print axioms legendre_numbers
#print axioms legendre_applied
#print axioms legendre_can_run
#print axioms sheet_right
#print axioms meissel_numbers
#print axioms meissel_applied
#print axioms meissel_can_run
#print axioms lists_run
#print axioms table_numbers
#print axioms table_applied
#print axioms table_can_run
#print axioms root_4
#print axioms root_10
#print axioms root_20
#print axioms root_31
#print axioms root_42
#print axioms lmo_numbers
#print axioms primes_to_100
#print axioms lmo_applied
#print axioms lmo_can_run
