import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting

/-- `legendre` counts the primes. The program takes the primes up to the square root of `x`, lets
its loop take away from `x` what they cross out, adds how many primes it took, and takes away 1
for the number 1. The result is the number of primes up to `x`. -/
theorem Primepi.legendre (x : ℕ) (hx : 1 ≤ x) (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) :
    (x : ℤ) - D x (Nat.primeCounting x.sqrt) 0 + Nat.primeCounting x.sqrt - 1 =
      Nat.primeCounting x :=
  sorry

/-- `meissel` counts the primes. The recursion is that of `legendre`, but an answer that is
settled is read from the sheet `T`. The sheet reaches `x / c`, where the program takes the cube
root of `x`, rounded down, for `c`. Any `c` of at least 1 whose cube is at most `x` is enough, and
nothing is assumed about `T` beyond the end of the sheet. This is Legendre's formula with the rule of
looking settled answers up. It is not the formula that Meissel published in 1870, which has a term for
the products of two primes. -/
theorem Primepi.meissel (x c : ℕ) (hc : 0 < c) (hx : c * c * c ≤ x)
    (T : ℕ → ℤ) (hT : ∀ z ≤ x / c, T z = Nat.primeCounting z)
    (D : ℕ → ℕ → ℕ → ℤ)
    (hD : ∀ y b i, D y b i =
      if b ≤ i then 0
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i then (b : ℤ) - i
      else if y / Nat.nth Nat.Prime i < Nat.nth Nat.Prime i * Nat.nth Nat.Prime i then
        T (y / Nat.nth Nat.Prime i) - i + 1 + D y b (i + 1)
      else ((y / Nat.nth Nat.Prime i : ℕ) : ℤ) - D (y / Nat.nth Nat.Prime i) i 0 +
        D y b (i + 1)) :
    (x : ℤ) - D x (Nat.primeCounting x.sqrt) 0 + Nat.primeCounting x.sqrt - 1 =
      Nat.primeCounting x :=
  sorry

/-- `table` counts the primes. The Python program keeps two lists of counters and changes them in place:
for each number `p` from 2 to the square root of `x`, when the counters for `p` and `p - 1` differ,
the counters of the large values in rising order of `k`, and then those of the small values from
the largest down to the square of `p`. In the end the counter of `x` itself is the number of primes
up to `x`. Nothing is assumed about the places outside the lists. -/
theorem Primepi.table (x : ℕ) (hx : 1 ≤ x) (S : ℕ → (ℕ → ℤ) × (ℕ → ℤ))
    (hs : ∀ v, 1 ≤ v → v ≤ x.sqrt → (S 1).1 v = v - 1)
    (hl : ∀ k, 1 ≤ k → k ≤ x.sqrt → (S 1).2 k = ((x / k : ℕ) : ℤ) - 1)
    (hS : ∀ p, 2 ≤ p → p ≤ x.sqrt → S p =
      if (S (p - 1)).1 p = (S (p - 1)).1 (p - 1) then S (p - 1)
      else
        ((List.range' (p * p) (x.sqrt + 1 - p * p)).reverse.foldl
            (fun L v => Function.update L v (L v - (L (v / p) - (S (p - 1)).1 (p - 1))))
            (S (p - 1)).1,
          (List.range' 1 (min x.sqrt (x / (p * p)))).foldl
            (fun L k => Function.update L k
              (L k - ((if k * p ≤ x.sqrt then L (k * p) else (S (p - 1)).1 (x / (k * p))) -
                (S (p - 1)).1 (p - 1))))
            (S (p - 1)).2)) :
    (S x.sqrt).2 1 = Nat.primeCounting x :=
  sorry

/-- `lmo` counts the primes, for every cut `y` of at most the square root of `x` for which three
factors above `y` give more than `x`. The sum is the one that the Python program adds up. First come the
ordinary leaves, `x / n` for each `n` up to `y`, with the sign of the Möbius function. Then come
the special leaves of each prime up to `y`, with those that are 1 counted at once. `A b L` is the loop
of the Python program over the leaves `L` of the prime number `b`, each a quotient and a sign, in that
program's order. It keeps the total, how many standing numbers it has seen, and where it goes on
counting. `C b s u` is how many numbers from `s` to `u` still stand at the turn of that prime, on a
second list. That list ends at `x / y`, and only primes up to the fourth root of `x` cross out on it.
That the crossing out of the program leaves just these numbers is assumed.
Then the number of primes up to `y` is added, and 1 and the products of two primes above `y` are
taken away. The sheet `T` holds the number of primes up to each number of at most `x / y`, and
nothing is assumed about `T` beyond that. -/
theorem Primepi.lmo (x y : ℕ) (hx : 1 ≤ x) (hy : x < (y + 1) * (y + 1) * (y + 1))
    (hy' : y * y ≤ x)
    (T : ℕ → ℤ) (hT : ∀ n ≤ x / y, T n = Nat.primeCounting n)
    (C : ℕ → ℕ → ℕ → ℕ)
    (hC : ∀ b s u, C b s u = ((Finset.Icc s (min u (x / y))).filter fun n =>
      ∀ i < min b (Nat.primeCounting x.sqrt.sqrt), ¬ Nat.nth Nat.Prime i ∣ n).card)
    (A : ℕ → List (ℕ × ℤ) → ℤ × ℕ × ℕ)
    (hA : ∀ b L, A b L = L.foldl (fun t l =>
      if l.1 < Nat.nth Nat.Prime b * Nat.nth Nat.Prime b then (t.1 - l.2 * (T l.1 - b + 1), t.2)
      else (t.1 - l.2 * ((t.2.1 + C b t.2.2 l.1 : ℕ) : ℤ), t.2.1 + C b t.2.2 l.1, l.1 + 1))
      (0, 0, 1)) :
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
      Nat.primeCounting x :=
  sorry
