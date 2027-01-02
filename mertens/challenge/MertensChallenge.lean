import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-- The line for `y`: the places of the walker after `y / 1`, `y / 2`, ..., `y / y` steps, each rounded
down, add up to 1. -/
theorem Mertens.line (y : ℕ) (hy : 1 ≤ y) :
    ∑ k ∈ Finset.Icc 1 y, ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n = 1 :=
  sorry

/-- The fast way, as `mertens` in Python computes it. `s` is the table of scores and `T` the table of their
running totals, both known only up to `u`. `S y` is 1, less `T (y / k)` for the `k` from `y / (u + 1) + 1`
to the root of `y`, less `T q` by weight for the `q` from 1 to `y / (root + 1)`. Then the sum of `s i * S (x
/ i)` over the `i` up to `x / (u + 1)` is M(x), for every `u` from the root of `x` up to `x - 1`. -/
theorem Mertens.fast (x u : ℕ) (hu : Nat.sqrt x ≤ u) (hux : u < x) (s T S : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ u → s n = ArithmeticFunction.moebius n)
    (hT : ∀ q, q ≤ u → T q = ∑ n ∈ Finset.Icc 1 q, s n)
    (hS : ∀ y, S y = 1 - ∑ k ∈ Finset.Icc (y / (u + 1) + 1) (Nat.sqrt y), T (y / k)
      - ∑ q ∈ Finset.Icc 1 (y / (Nat.sqrt y + 1)), ((y / q - y / (q + 1) : ℕ) : ℤ) * T q) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i * S (x / i) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n :=
  sorry

/-- The sieve, as `mobius` in Python does it. Step `j` takes the number `j + 2`. If it is not marked, the
entry of each multiple changes its sign; and if it is at most the root of the limit, the multiples of its
square become 0 and are marked from the square on. After the last step the entry of every `n` up to the
limit is its score, and the entry of 0 is 0. -/
theorem Mertens.sieve (limit : ℕ) (c : ℕ → ℕ → Bool) (s : ℕ → ℕ → ℤ)
    (hc₀ : ∀ n, c 0 n = false) (hs₀ : ∀ n, s 0 n = if n = 0 then 0 else 1)
    (hc : ∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n)
    (hs : ∀ j n, s (j + 1) n = if c j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n then 0 else -s j n) else s j n)
    (n : ℕ) (hn : n ≤ limit) :
    s (limit - 1) n = ArithmeticFunction.moebius n :=
  sorry

/-- The sieve of a piece, as `scores_into` and `score` in Rust do it. `P` is the product for `n` over the
primes up to the root of the last number `hi` of the piece: `-p` for a prime that divides `n`, and 0 when
its square does. If the product without its sign is below `n`, one large prime is missing and the sign is
turned. The result is the score. -/
theorem Mertens.scores (hi n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ hi) (P : ℤ)
    (hP : P = ∏ p ∈ (Finset.Icc 1 (Nat.sqrt hi)).filter Nat.Prime,
      if p * p ∣ n then (0 : ℤ) else if p ∣ n then -(p : ℤ) else 1) :
    (if P.natAbs < n then -P.sign else P.sign) = ArithmeticFunction.moebius n :=
  sorry

/-- The walk in blocks of `w` numbers, as in Python. `t n` is the total at step `n`. A block is looked at
only when it holds a total above the one of the record, or when the record is below 0. At the end the record
`m` is the first place from `lo` to `hi` where `t n / √n` is highest. -/
theorem Mertens.walk (t : ℕ → ℤ) (lo hi w : ℕ) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hw : 1 ≤ w) (b : ℕ → ℕ)
    (hb₀ : b 0 = lo)
    (hb : ∀ j, b (j + 1) =
      if (∃ n ∈ Finset.Ico (lo + j * w) (min (lo + j * w + w) (hi + 1)), t (b j) < t n) ∨ t (b j) < 0 then
        (List.range' (lo + j * w) (min (lo + j * w + w) (hi + 1) - (lo + j * w))).foldl
          (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j)
      else b j)
    (m : ℕ) (hm : m = b ((hi - lo) / w + 1)) :
    (lo ≤ m ∧ m ≤ hi) ∧ (∀ n, lo ≤ n → n ≤ hi → (t n : ℝ) / √n ≤ (t m : ℝ) / √m) ∧
      ∀ n, lo ≤ n → n < m → (t n : ℝ) / √n < (t m : ℝ) / √m :=
  sorry

/-- The walk of the Rust program for one of its two ends. Piece `p` goes from `a p` to `z p`, and `T p` is
its highest total. In batch `j`, which has `v` pieces, every piece is judged by the record `b j` from before
the batch; it is looked at again when it may hold a higher ratio or when the other end asks for it. The
results `q j p` are joined in order, and a tie keeps the earlier one. The last record is the first place of
the highest ratio. -/
theorem Mertens.walk_pieces (t : ℕ → ℤ) (lo hi w v : ℕ) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hw : 1 ≤ w)
    (hv : 1 ≤ v) (a z : ℕ → ℕ) (ha : ∀ p, a p = lo + p * w) (hz : ∀ p, z p = min (a p + w - 1) hi)
    (T : ℕ → ℤ) (hT : ∀ p, a p ≤ hi → IsGreatest (t '' Set.Icc (a p) (z p)) (T p))
    (other : ℕ → Bool) (b : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (q : ℕ → ℕ → ℕ)
    (hq : ∀ j p, q j p = (List.range' (a p) (z p + 1 - a p)).foldl
      (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j))
    (hb₀ : b 0 = lo) (hg₀ : ∀ j, g j 0 = b j) (hb : ∀ j, b (j + 1) = g j v)
    (hg : ∀ j i, g j (i + 1) =
      if a (j * v + i) ≤ hi ∧ (t (b j) * |t (b j)| *
          ((if 0 ≤ T (j * v + i) then a (j * v + i) else z (j * v + i) : ℕ) : ℤ) <
          T (j * v + i) * |T (j * v + i)| * b j ∨ other (j * v + i) = true) then
        (if t (g j i) * |t (g j i)| * q j (j * v + i) <
            t (q j (j * v + i)) * |t (q j (j * v + i))| * g j i then q j (j * v + i) else g j i)
      else g j i)
    (m : ℕ) (hm : m = b ((hi - lo) / (w * v) + 1)) :
    (lo ≤ m ∧ m ≤ hi) ∧ (∀ n, lo ≤ n → n ≤ hi → (t n : ℝ) / √n ≤ (t m : ℝ) / √m) ∧
      ∀ n, lo ≤ n → n < m → (t n : ℝ) / √n < (t m : ℝ) / √m :=
  sorry

/-- The fast way without a table, as in Rust. The scores `s` must be right up to `u`, where the pieces end,
and up to `x / (u + 1)`, the largest `i`; the program sieves the two parts apart. Piece `j` goes from `a j`
to `z j`, and `t j q` counts from 0 at its start. `I j` is what the piece adds with its own counts, and `A
j` how often its start `B j` is missing. A piece that starts up to the root of `x` goes through every `i`; a
later one goes through the pairs `(i, k)` in two loops, split at any `r j`. Joined as `I j + B j * A j`, the
pieces give M(x), for every `u` below `x`. -/
theorem Mertens.pieces (x u w : ℕ) (hux : u < x) (hw : 1 ≤ w) (s : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ max u (x / (u + 1)) → s n = ArithmeticFunction.moebius n)
    (a z : ℕ → ℕ) (ha : ∀ j, a j = 1 + j * w) (hz : ∀ j, z j = min (a j + w - 1) u)
    (t : ℕ → ℕ → ℤ) (ht : ∀ j q, t j q = ∑ n ∈ Finset.Icc (a j) q, s n)
    (B : ℕ → ℤ) (hB₀ : B 0 = 0) (hB : ∀ j, B (j + 1) = B j + t j (z j))
    (r : ℕ → ℕ) (hr : ∀ j, r j ≤ x / (u + 1)) (I A : ℕ → ℤ)
    (hI : ∀ j, a j ≤ Nat.sqrt x → I j = ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
      (∑ k ∈ Finset.Icc (x / i / (z j + 1) + 1) (min (x / i / a j) (Nat.sqrt (x / i))), t j (x / i / k) +
        ∑ q ∈ Finset.Icc (a j) (min (z j) (x / i / (Nat.sqrt (x / i) + 1))),
          ((x / i / q - x / i / (q + 1) : ℕ) : ℤ) * t j q))
    (hA : ∀ j, a j ≤ Nat.sqrt x → A j = ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
      (∑ _k ∈ Finset.Icc (x / i / (z j + 1) + 1) (min (x / i / a j) (Nat.sqrt (x / i))), 1 +
        ((x / i / a j - x / i / (min (z j) (x / i / (Nat.sqrt (x / i) + 1)) + 1) : ℕ) : ℤ)))
    (hI' : ∀ j, Nat.sqrt x < a j → I j =
      ∑ i ∈ Finset.Icc 1 (r j), ∑ k ∈ Finset.Icc (x / (z j + 1) / i + 1) (x / a j / i),
          s i * t j (x / (i * k)) +
        ∑ k ∈ Finset.Icc 2 (x / a j / (r j + 1)),
          ∑ i ∈ Finset.Icc (max (x / (z j + 1) / k + 1) (r j + 1)) (min (x / a j / k) (x / (u + 1))),
            s i * t j (x / (i * k)))
    (hA' : ∀ j, Nat.sqrt x < a j → A j =
      ∑ i ∈ Finset.Icc 1 (r j), ∑ _k ∈ Finset.Icc (x / (z j + 1) / i + 1) (x / a j / i), s i +
        ∑ k ∈ Finset.Icc 2 (x / a j / (r j + 1)),
          ∑ i ∈ Finset.Icc (max (x / (z j + 1) / k + 1) (r j + 1)) (min (x / a j / k) (x / (u + 1))),
            s i) :
    ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i -
        ∑ j ∈ Finset.range ((u - 1) / w + 1), (I j + B j * A j) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n :=
  sorry
