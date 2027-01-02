import MertensChallenge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Sanity theorems for the audit of `mertens`. Each `_unfold` theorem writes a challenge statement out
-- again, so a change in the audited text cannot pass silently. Each `_applied` theorem takes a challenge
-- statement as its hypothesis and draws a published value from it: it would have no proof if the
-- statement were empty or gave another value. Each `_numbers` theorem computes what the conditions of a
-- statement describe, without the statement, and finds the published value. Each `_can_run` theorem shows
-- that the conditions can hold together. None of them cites the sorry-bodied challenge theorems as proofs.
--
-- The published values are from the On-Line Encyclopedia of Integer Sequences, https://oeis.org, as it
-- stood on 2027-01-01: A008683 (the scores), A002321 (their sums M(n)) and A084237 (M(10^n)).

-- A008683, the scores of 1 to 100. The 0 at the front is for the number 0.
def scores : List ℤ :=
  [0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 0,
  -1, -1, -1, 0, 1, 1, 1, 0, -1, 1, 1, 0, -1, -1, -1, 0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1,
  1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 1, -1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, 1, 1,
  1, 0, -1, 0, 1, 0, 1, 1, 1, 0, -1, 0, 0, 0]

-- A002321, M(1) to M(100). The 0 at the front is for the number 0.
def places : List ℤ :=
  [0, 1, 0, -1, -1, -2, -1, -2, -2, -2, -1, -2, -2, -3, -2, -1, -1, -2, -2, -3, -3, -2, -1, -2, -2,
  -2, -1, -1, -1, -2, -3, -4, -4, -3, -2, -1, -1, -2, -1, 0, 0, -1, -2, -3, -3, -3, -2, -3, -3, -3,
  -3, -2, -2, -3, -3, -2, -2, -1, 0, -1, -1, -2, -1, -1, -1, 0, -1, -2, -2, -1, -2, -3, -3, -4, -3,
  -3, -3, -2, -3, -4, -4, -4, -3, -4, -4, -3, -2, -1, -1, -2, -2, -1, -1, 0, 1, 2, 2, 1, 1, 1, 1]

-- The two published tables agree: the sums of the one are the other.
theorem tables_agree : ∀ n ∈ Finset.range 101,
    places.getD n 0 = ∑ i ∈ Finset.Icc 1 n, scores.getD i 0 := by
  decide +kernel

-- Mathlib's Möbius function, which the statements speak of, has the published scores.
theorem scores_published (n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ 100) :
    ArithmeticFunction.moebius n = scores.getD n 0 := by
  have table : ∀ n ∈ Finset.Icc 1 100,
      ∑ d ∈ n.divisors, scores.getD d 0 = if n = 1 then 1 else 0 := by decide +kernel
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have a := table n (Finset.mem_Icc.2 ⟨h1, hn⟩)
    have b := DFunLike.congr_fun ArithmeticFunction.coe_zeta_mul_moebius n
    rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply, ← a,
      ← Nat.insert_self_properDivisors (by omega), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)] at b
    have c : ∑ d ∈ n.properDivisors, ArithmeticFunction.moebius d =
        ∑ d ∈ n.properDivisors, scores.getD d 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have := Nat.mem_properDivisors.1 hd
      exact ih d this.2 (Nat.pos_of_dvd_of_pos this.1 (by omega)) (by omega)
    omega

-- So the sums in the statements have the published values up to 100.
theorem places_published (n : ℕ) (hn : n ≤ 100) :
    ∑ i ∈ Finset.Icc 1 n, ArithmeticFunction.moebius i = places.getD n 0 := by
  rw [tables_agree n (Finset.mem_range.2 (by omega))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_Icc.1 hi
  exact scores_published i this.1 (by omega)

-- The line for y, written out again.
theorem line_unfold :
    (type_of% @Mertens.line) =
      (∀ (y : ℕ),
      (1 ≤ y) →
      ∑ k ∈ Finset.Icc 1 y, ∑ n ∈ Finset.Icc 1 (y / k), ArithmeticFunction.moebius n = 1) :=
  rfl

-- The fast way of the Python program, written out again.
theorem fast_unfold :
    (type_of% @Mertens.fast) =
      (∀ (x u : ℕ),
      (Nat.sqrt x ≤ u) →
      (u < x) →
      ∀ (s T S : ℕ → ℤ),
      (∀ n, 1 ≤ n → n ≤ u → s n = ArithmeticFunction.moebius n) →
      (∀ q, q ≤ u → T q = ∑ n ∈ Finset.Icc 1 q, s n) →
      (∀ y, S y = 1 - ∑ k ∈ Finset.Icc (y / (u + 1) + 1) (Nat.sqrt y), T (y / k)
      - ∑ q ∈ Finset.Icc 1 (y / (Nat.sqrt y + 1)), ((y / q - y / (q + 1) : ℕ) : ℤ) * T q) →
      ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i * S (x / i) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n) :=
  rfl

-- The sieve of the Python program, written out again.
theorem sieve_unfold :
    (type_of% @Mertens.sieve) =
      (∀ (limit : ℕ),
      ∀ (c : ℕ → ℕ → Bool),
      ∀ (s : ℕ → ℕ → ℤ),
      (∀ n, c 0 n = false) →
      (∀ n, s 0 n = if n = 0 then 0 else 1) →
      (∀ j n, c (j + 1) n = if c j (j + 2) = false ∧ j + 2 ≤ Nat.sqrt limit ∧
      (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true else c j n) →
      (∀ j n, s (j + 1) n = if c j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ Nat.sqrt limit ∧ (j + 2) * (j + 2) ∣ n then 0 else -s j n) else s j n) →
      ∀ (n : ℕ),
      (n ≤ limit) →
      s (limit - 1) n = ArithmeticFunction.moebius n) :=
  rfl

-- The sieve of a piece in the Rust program, written out again.
theorem scores_unfold :
    (type_of% @Mertens.scores) =
      (∀ (hi n : ℕ),
      (1 ≤ n) →
      (n ≤ hi) →
      ∀ (P : ℤ),
      (P = ∏ p ∈ (Finset.Icc 1 (Nat.sqrt hi)).filter Nat.Prime,
      if p * p ∣ n then (0 : ℤ) else if p ∣ n then -(p : ℤ) else 1) →
      (if P.natAbs < n then -P.sign else P.sign) = ArithmeticFunction.moebius n) :=
  rfl

-- The walk of the Python program, written out again.
theorem walk_unfold :
    (type_of% @Mertens.walk) =
      (∀ (t : ℕ → ℤ),
      ∀ (lo hi w : ℕ),
      (1 ≤ lo) →
      (lo ≤ hi) →
      (1 ≤ w) →
      ∀ (b : ℕ → ℕ),
      (b 0 = lo) →
      (∀ j, b (j + 1) =
      if (∃ n ∈ Finset.Ico (lo + j * w) (min (lo + j * w + w) (hi + 1)), t (b j) < t n) ∨ t (b j) < 0 then
        (List.range' (lo + j * w) (min (lo + j * w + w) (hi + 1) - (lo + j * w))).foldl
          (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j)
      else b j) →
      ∀ (m : ℕ),
      (m = b ((hi - lo) / w + 1)) →
      (lo ≤ m ∧ m ≤ hi) ∧ (∀ n, lo ≤ n → n ≤ hi → (t n : ℝ) / √n ≤ (t m : ℝ) / √m) ∧
      ∀ n, lo ≤ n → n < m → (t n : ℝ) / √n < (t m : ℝ) / √m) :=
  rfl

-- The walk of the Rust program, written out again.
theorem walk_pieces_unfold :
    (type_of% @Mertens.walk_pieces) =
      (∀ (t : ℕ → ℤ),
      ∀ (lo hi w v : ℕ),
      (1 ≤ lo) →
      (lo ≤ hi) →
      (1 ≤ w) →
      (1 ≤ v) →
      ∀ (a z : ℕ → ℕ),
      (∀ p, a p = lo + p * w) →
      (∀ p, z p = min (a p + w - 1) hi) →
      ∀ (T : ℕ → ℤ),
      (∀ p, a p ≤ hi → IsGreatest (t '' Set.Icc (a p) (z p)) (T p)) →
      ∀ (other : ℕ → Bool),
      ∀ (b : ℕ → ℕ),
      ∀ (g : ℕ → ℕ → ℕ),
      ∀ (q : ℕ → ℕ → ℕ),
      (∀ j p, q j p = (List.range' (a p) (z p + 1 - a p)).foldl
      (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (b j)) →
      (b 0 = lo) →
      (∀ j, g j 0 = b j) →
      (∀ j, b (j + 1) = g j v) →
      (∀ j i, g j (i + 1) =
      if a (j * v + i) ≤ hi ∧ (t (b j) * |t (b j)| *
          ((if 0 ≤ T (j * v + i) then a (j * v + i) else z (j * v + i) : ℕ) : ℤ) <
          T (j * v + i) * |T (j * v + i)| * b j ∨ other (j * v + i) = true) then
        (if t (g j i) * |t (g j i)| * q j (j * v + i) <
            t (q j (j * v + i)) * |t (q j (j * v + i))| * g j i then q j (j * v + i) else g j i)
      else g j i) →
      ∀ (m : ℕ),
      (m = b ((hi - lo) / (w * v) + 1)) →
      (lo ≤ m ∧ m ≤ hi) ∧ (∀ n, lo ≤ n → n ≤ hi → (t n : ℝ) / √n ≤ (t m : ℝ) / √m) ∧
      ∀ n, lo ≤ n → n < m → (t n : ℝ) / √n < (t m : ℝ) / √m) :=
  rfl

-- The fast way of the Rust program, written out again.
theorem pieces_unfold :
    (type_of% @Mertens.pieces) =
      (∀ (x u w : ℕ),
      (u < x) →
      (1 ≤ w) →
      ∀ (s : ℕ → ℤ),
      (∀ n, 1 ≤ n → n ≤ max u (x / (u + 1)) → s n = ArithmeticFunction.moebius n) →
      ∀ (a z : ℕ → ℕ),
      (∀ j, a j = 1 + j * w) →
      (∀ j, z j = min (a j + w - 1) u) →
      ∀ (t : ℕ → ℕ → ℤ),
      (∀ j q, t j q = ∑ n ∈ Finset.Icc (a j) q, s n) →
      ∀ (B : ℕ → ℤ),
      (B 0 = 0) →
      (∀ j, B (j + 1) = B j + t j (z j)) →
      ∀ (r : ℕ → ℕ),
      (∀ j, r j ≤ x / (u + 1)) →
      ∀ (I A : ℕ → ℤ),
      (∀ j, a j ≤ Nat.sqrt x → I j = ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
      (∑ k ∈ Finset.Icc (x / i / (z j + 1) + 1) (min (x / i / a j) (Nat.sqrt (x / i))), t j (x / i / k) +
        ∑ q ∈ Finset.Icc (a j) (min (z j) (x / i / (Nat.sqrt (x / i) + 1))),
          ((x / i / q - x / i / (q + 1) : ℕ) : ℤ) * t j q)) →
      (∀ j, a j ≤ Nat.sqrt x → A j = ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
      (∑ _k ∈ Finset.Icc (x / i / (z j + 1) + 1) (min (x / i / a j) (Nat.sqrt (x / i))), 1 +
        ((x / i / a j - x / i / (min (z j) (x / i / (Nat.sqrt (x / i) + 1)) + 1) : ℕ) : ℤ))) →
      (∀ j, Nat.sqrt x < a j → I j =
      ∑ i ∈ Finset.Icc 1 (r j), ∑ k ∈ Finset.Icc (x / (z j + 1) / i + 1) (x / a j / i),
          s i * t j (x / (i * k)) +
        ∑ k ∈ Finset.Icc 2 (x / a j / (r j + 1)),
          ∑ i ∈ Finset.Icc (max (x / (z j + 1) / k + 1) (r j + 1)) (min (x / a j / k) (x / (u + 1))),
            s i * t j (x / (i * k))) →
      (∀ j, Nat.sqrt x < a j → A j =
      ∑ i ∈ Finset.Icc 1 (r j), ∑ _k ∈ Finset.Icc (x / (z j + 1) / i + 1) (x / a j / i), s i +
        ∑ k ∈ Finset.Icc 2 (x / a j / (r j + 1)),
          ∑ i ∈ Finset.Icc (max (x / (z j + 1) / k + 1) (r j + 1)) (min (x / a j / k) (x / (u + 1))),
            s i) →
      ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i -
        ∑ j ∈ Finset.range ((u - 1) / w + 1), (I j + B j * A j) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n) :=
  rfl

-- With the line for 200 and the published M(1) to M(100): M(200) is -8, as published.
theorem line_applied (h : type_of% @Mertens.line) :
    ∑ n ∈ Finset.Icc 1 200, ArithmeticFunction.moebius n = -8 := by
  have a := h 200 (by omega)
  have e : Finset.Icc 1 200 = insert 1 (Finset.Icc 2 200) := by decide +kernel
  rw [e, Finset.sum_insert (by simp)] at a
  have b : ∑ k ∈ Finset.Icc 2 200, ∑ n ∈ Finset.Icc 1 (200 / k), ArithmeticFunction.moebius n =
      ∑ k ∈ Finset.Icc 2 200, places.getD (200 / k) 0 :=
    Finset.sum_congr rfl fun k hk => places_published _ (by
      have := (Finset.mem_Icc.1 hk).1
      exact (Nat.div_le_div_left this (by omega)).trans (by omega))
  have c : ∑ k ∈ Finset.Icc 2 200, places.getD (200 / k) 0 = 9 := by decide +kernel
  rw [b, c, Nat.div_one] at a
  omega

-- The root rounded down, in a form that can be computed.
def root (y : ℕ) : ℕ := (List.range 101).foldl (fun r k => if k * k ≤ y then k else r) 0

-- It is the root of the statements when its square is not above `y` and the next square is.
theorem root_is (y : ℕ) (h : root y * root y ≤ y ∧ y < (root y + 1) * (root y + 1)) :
    Nat.sqrt y = root y :=
  le_antisymm (Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 h.2)) (Nat.le_sqrt.2 h.1)

-- The sum of the fast way for 10,000 with the two published tables up to 100, without the statement:
-- it is -23, the published M(10^4).
theorem fast_numbers :
    ∑ i ∈ Finset.Icc 1 (10000 / (100 + 1)), scores.getD i 0 *
      (1 - ∑ k ∈ Finset.Icc (10000 / i / (100 + 1) + 1) (root (10000 / i)), places.getD (10000 / i / k) 0
        - ∑ q ∈ Finset.Icc 1 (10000 / i / (root (10000 / i) + 1)),
          ((10000 / i / q - 10000 / i / (q + 1) : ℕ) : ℤ) * places.getD q 0) = -23 := by
  decide +kernel

-- With the fast way and the tables up to 100: M(10,000) is -23, as published.
theorem fast_applied (h : type_of% @Mertens.fast) :
    ∑ n ∈ Finset.Icc 1 10000, ArithmeticFunction.moebius n = -23 := by
  have r : ∀ i ∈ Finset.Icc 1 99, root (10000 / i) * root (10000 / i) ≤ 10000 / i ∧
      10000 / i < (root (10000 / i) + 1) * (root (10000 / i) + 1) := by decide +kernel
  have r1 : Nat.sqrt 10000 ≤ 100 := Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 (by omega))
  rw [← h 10000 100 r1 (by omega) (fun n => scores.getD n 0) (fun n => places.getD n 0) _
    (fun n h1 hn => (scores_published n h1 hn).symm)
    (fun q hq => tables_agree q (Finset.mem_range.2 (by omega))) fun _ => rfl, ← fast_numbers]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [root_is (10000 / i) (r i hi)]

-- For every x from 2 on there is a u that meets the conditions of the fast way.
theorem fast_can_run (x : ℕ) (hx : 2 ≤ x) : ∃ u, Nat.sqrt x ≤ u ∧ u < x :=
  ⟨Nat.sqrt x, le_rfl, Nat.sqrt_lt_self (by omega)⟩

-- The marks of the sieve after `j` steps, where `r` is the root of the limit.
def mark (r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | j + 1, n => if mark r j (j + 2) = false ∧ j + 2 ≤ r ∧ (j + 2) * (j + 2) ≤ n ∧ j + 2 ∣ n then true
      else mark r j n

-- The entries of the sieve after `j` steps.
def entry (r : ℕ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 0 else 1
  | j + 1, n => if mark r j (j + 2) = false ∧ j + 2 ∣ n then
      (if j + 2 ≤ r ∧ (j + 2) * (j + 2) ∣ n then 0 else -entry r j n) else entry r j n

-- The sieve up to 12, without the statement, gives the published scores.
theorem sieve_numbers : Nat.sqrt 12 = 3 ∧
    (List.range 13).map (entry 3 (12 - 1)) = scores.take 13 :=
  ⟨root_is 12 (by decide +kernel), by decide +kernel⟩

-- With the statement: a run of the sieve exists for every limit, and for the limit 100 it ends with the
-- published scores of 1 to 100.
theorem sieve_applied (h : type_of% @Mertens.sieve) (n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ 100) :
    entry (Nat.sqrt 100) (100 - 1) n = scores.getD n 0 := by
  rw [h 100 (mark (Nat.sqrt 100)) (entry (Nat.sqrt 100)) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) n hn, scores_published n h1 hn]

-- With the statement on the Rust sieve, for a piece that ends at 100, whose small primes are 2, 3, 5 and
-- 7: the scores of 30, 91, 97 and 98 are -1, 1, -1 and 0, as published. 97 is a prime above the root, 91
-- is 7 times 13, and 98 is 2 times 7 times 7.
theorem scores_applied (h : type_of% @Mertens.scores) :
    [30, 91, 97, 98].map (fun n => ArithmeticFunction.moebius n) = [-1, 1, -1, 0] ∧
      [30, 91, 97, 98].map (fun n => scores.getD n 0) = [-1, 1, -1, 0] := by
  have r : Nat.sqrt 100 = 10 := root_is 100 (by decide +kernel)
  have p : (Finset.Icc 1 (Nat.sqrt 100)).filter Nat.Prime = ([2, 3, 5, 7] : List ℕ).toFinset := by
    rw [r]
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      interval_cases q <;> first | omega | (exact absurd h3 (by norm_num))
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  have a := h 100 30 (by omega) (by omega) _ rfl
  have b := h 100 91 (by omega) (by omega) _ rfl
  have c := h 100 97 (by omega) (by omega) _ rfl
  have d := h 100 98 (by omega) (by omega) _ rfl
  rw [p] at a b c d
  refine ⟨?_, by decide +kernel⟩
  simp only [List.map_cons, List.map_nil]
  rw [← a, ← b, ← c, ← d]
  decide +kernel

-- The ratios of the statements are in the order of the whole numbers a * |a| * n and b * |b| * m.
theorem ratios (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (a b : ℤ) :
    (b : ℝ) / √n < (a : ℝ) / √m ↔ b * |b| * m < a * |a| * n := by
  have mono : StrictMono fun x : ℝ => x * |x| := by
    intro x y h
    show x * |x| < y * |y|
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]; nlinarith
    · linarith
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]
      rcases hx.lt_or_eq with h' | h'
      · nlinarith [mul_pos (neg_pos.2 h') (neg_pos.2 h'), mul_nonneg hy hy]
      · subst h'; nlinarith
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]; nlinarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∀ (c : ℤ) (k : ℕ), (0 : ℝ) < k →
      (c : ℝ) / √k * |(c : ℝ) / √k| = (c * |c| : ℤ) / (k : ℝ) := fun c k hk => by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_mul_div_comm, Real.mul_self_sqrt hk.le]
    push_cast; rfl
  rw [← mono.lt_iff_lt]
  show (b : ℝ) / √n * |(b : ℝ) / √n| < (a : ℝ) / √m * |(a : ℝ) / √m| ↔ _
  rw [e b n hn', e a m hm', div_lt_div_iff₀ hn' hm']
  exact_mod_cast Iff.rfl

-- Only step 95 is what the two statements on the walks promise for M(11) to M(100): no ratio is higher
-- and every earlier one is lower.
theorem only_95 (m : ℕ) (h1 : 11 ≤ m ∧ m ≤ 100)
    (h2 : ∀ n, 11 ≤ n → n ≤ 100 → (places.getD n 0 : ℝ) / √n ≤ (places.getD m 0 : ℝ) / √m)
    (h3 : ∀ n, 11 ≤ n → n < m → (places.getD n 0 : ℝ) / √n < (places.getD m 0 : ℝ) / √m) : m = 95 := by
  have key : ∀ m ∈ Finset.Icc 11 100, m ≠ 95 →
      places.getD m 0 * |places.getD m 0| * (95 : ℕ) < places.getD 95 0 * |places.getD 95 0| * m ∨
        95 < m ∧ places.getD m 0 * |places.getD m 0| * (95 : ℕ) ≤
          places.getD 95 0 * |places.getD 95 0| * m := by decide +kernel
  by_contra hne
  rcases key m (Finset.mem_Icc.2 h1) hne with a | ⟨a, b⟩
  · exact absurd (h2 95 (by omega) (by omega)) (not_le.2 ((ratios 95 m (by omega) (by omega) _ _).2 a))
  · exact absurd ((ratios m 95 (by omega) (by omega) _ _).1 (h3 95 (by omega) a)) (not_lt.2 b)

-- The record after `j` blocks of `w` numbers, as the walk of the Python program keeps it.
def record (t : ℕ → ℤ) (lo hi w : ℕ) : ℕ → ℕ
  | 0 => lo
  | j + 1 =>
    if (∃ n ∈ Finset.Ico (lo + j * w) (min (lo + j * w + w) (hi + 1)), t (record t lo hi w j) < t n) ∨
        t (record t lo hi w j) < 0 then
      (List.range' (lo + j * w) (min (lo + j * w + w) (hi + 1) - (lo + j * w))).foldl
        (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) (record t lo hi w j)
    else record t lo hi w j

-- The walk from 11 to 100 in blocks of 20, without the statement: the highest ratio is at step 95, and on
-- the turned totals, that is for the lowest ratio, at step 13.
theorem walk_numbers : record (fun n => places.getD n 0) 11 100 20 ((100 - 11) / 20 + 1) = 95 ∧
    record (fun n => -places.getD n 0) 11 100 20 ((100 - 11) / 20 + 1) = 13 := by
  decide +kernel

-- With the statement: the walk exists, and it ends at step 95 for blocks of every length.
theorem walk_applied (h : type_of% @Mertens.walk) (w : ℕ) (hw : 1 ≤ w) :
    record (fun n => places.getD n 0) 11 100 w ((100 - 11) / w + 1) = 95 := by
  obtain ⟨a, b, c⟩ := h (fun n => places.getD n 0) 11 100 w (by omega) (by omega) hw
    (record (fun n => places.getD n 0) 11 100 w) rfl (fun _ => rfl) _ rfl
  exact only_95 _ a b c

-- The highest total of a piece that goes from `a` to `a + len`.
def top (t : ℕ → ℤ) (a : ℕ) : ℕ → ℤ
  | 0 => t a
  | len + 1 => max (top t a len) (t (a + (len + 1)))

-- It is the highest one in the sense of the statement.
theorem top_is (t : ℕ → ℤ) (a len : ℕ) : IsGreatest (t '' Set.Icc a (a + len)) (top t a len) := by
  induction len with
  | zero => simp [top]
  | succ len ih =>
    have e : Set.Icc a (a + (len + 1)) = insert (a + (len + 1)) (Set.Icc a (a + len)) := by
      ext n; simp only [Set.mem_Icc, Set.mem_insert_iff]; omega
    rw [e, Set.image_insert_eq, top, max_comm]
    exact ih.insert _

-- One look at a piece, from the record `b` on.
def look (t : ℕ → ℤ) (lo hi w p b : ℕ) : ℕ :=
  (List.range' (lo + p * w) (min (lo + p * w + w - 1) hi + 1 - (lo + p * w))).foldl
    (fun m n => if t m * |t m| * n < t n * |t n| * m then n else m) b

-- The record after `i` pieces of a batch that begins with piece `s` and with the record `b`.
def batch (t : ℕ → ℤ) (lo hi w : ℕ) (T : ℕ → ℤ) (other : ℕ → Bool) (s b : ℕ) : ℕ → ℕ
  | 0 => b
  | i + 1 =>
    if lo + (s + i) * w ≤ hi ∧ (t b * |t b| *
        ((if 0 ≤ T (s + i) then lo + (s + i) * w else min (lo + (s + i) * w + w - 1) hi : ℕ) : ℤ) <
        T (s + i) * |T (s + i)| * b ∨ other (s + i) = true) then
      (if t (batch t lo hi w T other s b i) * |t (batch t lo hi w T other s b i)| *
          look t lo hi w (s + i) b <
          t (look t lo hi w (s + i) b) * |t (look t lo hi w (s + i) b)| *
            batch t lo hi w T other s b i then look t lo hi w (s + i) b
        else batch t lo hi w T other s b i)
    else batch t lo hi w T other s b i

-- The record after `j` batches of `v` pieces, as the walk of the Rust program keeps it.
def batches (t : ℕ → ℤ) (lo hi w v : ℕ) (T : ℕ → ℤ) (other : ℕ → Bool) : ℕ → ℕ
  | 0 => lo
  | j + 1 => batch t lo hi w T other (j * v) (batches t lo hi w v T other j) v

-- The highest total of piece `p`.
def tops (t : ℕ → ℤ) (lo hi w p : ℕ) : ℤ :=
  top t (lo + p * w) (min (lo + p * w + w - 1) hi - (lo + p * w))

-- The walk of the Rust program from 11 to 100, in batches of 3 pieces of 7 numbers, without the
-- statement: step 95 for the highest ratio, and step 13 for the lowest.
theorem walk_pieces_numbers :
    batches (fun n => places.getD n 0) 11 100 7 3 (tops (fun n => places.getD n 0) 11 100 7)
      (fun _ => false) ((100 - 11) / (7 * 3) + 1) = 95 ∧
    batches (fun n => -places.getD n 0) 11 100 7 3 (tops (fun n => -places.getD n 0) 11 100 7)
      (fun _ => false) ((100 - 11) / (7 * 3) + 1) = 13 := by
  decide +kernel

-- With the statement: such a walk exists, and it ends at step 95 for every length of the pieces and the
-- batches, whatever the other end asks for.
theorem walk_pieces_applied (h : type_of% @Mertens.walk_pieces) (w v : ℕ) (hw : 1 ≤ w) (hv : 1 ≤ v)
    (other : ℕ → Bool) :
    batches (fun n => places.getD n 0) 11 100 w v (tops (fun n => places.getD n 0) 11 100 w) other
      ((100 - 11) / (w * v) + 1) = 95 := by
  obtain ⟨a, b, c⟩ := h (fun n => places.getD n 0) 11 100 w v (by omega) (by omega) hw hv
    (fun p => 11 + p * w) (fun p => min (11 + p * w + w - 1) 100) (fun _ => rfl) (fun _ => rfl)
    (tops (fun n => places.getD n 0) 11 100 w)
    (fun p hp => by
      have e : min (11 + p * w + w - 1) 100 =
        11 + p * w + (min (11 + p * w + w - 1) 100 - (11 + p * w)) := by omega
      have := top_is (fun n => places.getD n 0) (11 + p * w) (min (11 + p * w + w - 1) 100 - (11 + p * w))
      rw [← e] at this
      exact this)
    other
    (batches (fun n => places.getD n 0) 11 100 w v (tops (fun n => places.getD n 0) 11 100 w) other)
    (fun j i => batch (fun n => places.getD n 0) 11 100 w (tops (fun n => places.getD n 0) 11 100 w) other
      (j * v) (batches (fun n => places.getD n 0) 11 100 w v
        (tops (fun n => places.getD n 0) 11 100 w) other j) i)
    (fun j p => look (fun n => places.getD n 0) 11 100 w p
      (batches (fun n => places.getD n 0) 11 100 w v (tops (fun n => places.getD n 0) 11 100 w) other j))
    (fun _ _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _ rfl
  exact only_95 _ a b c

-- What a piece from `a` to `z` adds when it goes through every `i`, for an `F` in the place of its counts.
def byI (x u a z : ℕ) (ro : ℕ → ℕ) (s F : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
    (∑ k ∈ Finset.Icc (x / i / (z + 1) + 1) (min (x / i / a) (ro (x / i))), F (x / i / k) +
      ∑ q ∈ Finset.Icc a (min z (x / i / (ro (x / i) + 1))),
        ((x / i / q - x / i / (q + 1) : ℕ) : ℤ) * F q)

-- How often its start is asked for.
def askedByI (x u a z : ℕ) (ro : ℕ → ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i *
    (∑ _k ∈ Finset.Icc (x / i / (z + 1) + 1) (min (x / i / a) (ro (x / i))), 1 +
      ((x / i / a - x / i / (min z (x / i / (ro (x / i) + 1)) + 1) : ℕ) : ℤ))

-- The two loops through the pairs, split at `r`.
def byPairs (x u a z r : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 r, ∑ k ∈ Finset.Icc (x / (z + 1) / i + 1) (x / a / i), F i k +
    ∑ k ∈ Finset.Icc 2 (x / a / (r + 1)),
      ∑ i ∈ Finset.Icc (max (x / (z + 1) / k + 1) (r + 1)) (min (x / a / k) (x / (u + 1))), F i k

-- The start of piece `j`, added up from the pieces before it. `t j q` is the count of piece `j` at `q`.
def start (u w : ℕ) (t : ℕ → ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => start u w t j + t j (min (1 + j * w + w - 1) u)

-- The sum of the Rust program, with the root `ro`, the scores `s`, the counts `t` and the split `r`.
def joined (x u w r : ℕ) (ro : ℕ → ℕ) (s : ℕ → ℤ) (t : ℕ → ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (x / (u + 1)), s i - ∑ j ∈ Finset.range ((u - 1) / w + 1),
    ((if 1 + j * w ≤ ro x then byI x u (1 + j * w) (min (1 + j * w + w - 1) u) ro s (t j)
        else byPairs x u (1 + j * w) (min (1 + j * w + w - 1) u) r fun i k => s i * t j (x / (i * k))) +
      start u w t j *
        (if 1 + j * w ≤ ro x then askedByI x u (1 + j * w) (min (1 + j * w + w - 1) u) ro s
          else byPairs x u (1 + j * w) (min (1 + j * w + w - 1) u) r fun i _ => s i))

-- The sum for 1,000, in pieces of 15 numbers, with the published scores and without the statement: it is
-- 2, the published M(10^3), with `u = 100`, and also with `u = 20`, which is below the root of 1,000.
theorem pieces_numbers :
    joined 1000 100 15 2 root (fun n => scores.getD n 0)
      (fun j q => ∑ n ∈ Finset.Icc (1 + j * 15) q, scores.getD n 0) = 2 ∧
    joined 1000 20 15 2 root (fun n => scores.getD n 0)
      (fun j q => ∑ n ∈ Finset.Icc (1 + j * 15) q, scores.getD n 0) = 2 := by
  decide +kernel

-- The sum is the same with another root that agrees wherever the root is asked for.
theorem joined_root (x u w r : ℕ) (ro ro' : ℕ → ℕ) (s : ℕ → ℤ) (t : ℕ → ℕ → ℤ) (hx : ro x = ro' x)
    (hi : ∀ i ∈ Finset.Icc 1 (x / (u + 1)), ro (x / i) = ro' (x / i)) :
    joined x u w r ro s t = joined x u w r ro' s t := by
  have b : ∀ (a z : ℕ) (F : ℕ → ℤ), byI x u a z ro s F = byI x u a z ro' s F := fun a z F =>
    Finset.sum_congr rfl fun i h => by rw [hi i h]
  have c : ∀ a z : ℕ, askedByI x u a z ro s = askedByI x u a z ro' s := fun a z =>
    Finset.sum_congr rfl fun i h => by rw [hi i h]
  unfold joined
  simp only [b, c, hx]

-- With the statement: every `u` below `x`, every length of the pieces and every allowed split meet its
-- conditions, and the joined pieces give M(x).
theorem pieces_can_run (h : type_of% @Mertens.pieces) (x u w r : ℕ) (hux : u < x) (hw : 1 ≤ w)
    (hr : r ≤ x / (u + 1)) (s : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ max u (x / (u + 1)) → s n = ArithmeticFunction.moebius n) :
    joined x u w r Nat.sqrt s (fun j q => ∑ n ∈ Finset.Icc (1 + j * w) q, s n) =
      ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.moebius n :=
  h x u w hux hw s hs
    (fun j => 1 + j * w) (fun j => min (1 + j * w + w - 1) u) (fun _ => rfl) (fun _ => rfl)
    (fun j q => ∑ n ∈ Finset.Icc (1 + j * w) q, s n) (fun _ _ => rfl)
    (start u w fun j q => ∑ n ∈ Finset.Icc (1 + j * w) q, s n) rfl (fun _ => rfl)
    (fun _ => r) (fun _ => hr) _ _ (fun _ hj => ite_eq_left hj) (fun _ hj => ite_eq_left hj)
    (fun _ hj => ite_eq_right (not_le.2 hj)) (fun _ hj => ite_eq_right (not_le.2 hj))

-- With the statement and the published scores up to 100: M(1,000) is 2, as published, with `u = 100` and
-- also with `u = 20`, which is below the root.
theorem pieces_applied (h : type_of% @Mertens.pieces) :
    ∑ n ∈ Finset.Icc 1 1000, ArithmeticFunction.moebius n = 2 ∧
      joined 1000 20 15 2 root (fun n => scores.getD n 0)
        (fun j q => ∑ n ∈ Finset.Icc (1 + j * 15) q, scores.getD n 0) =
      ∑ n ∈ Finset.Icc 1 1000, ArithmeticFunction.moebius n := by
  have r : ∀ i ∈ Finset.Icc 1 47, root (1000 / i) * root (1000 / i) ≤ 1000 / i ∧
      1000 / i < (root (1000 / i) + 1) * (root (1000 / i) + 1) := by decide +kernel
  have run : ∀ u, u < 1000 → u ≤ 100 → 1000 / (u + 1) ≤ 47 → 2 ≤ 1000 / (u + 1) →
      joined 1000 u 15 2 root (fun n => scores.getD n 0)
        (fun j q => ∑ n ∈ Finset.Icc (1 + j * 15) q, scores.getD n 0) =
      ∑ n ∈ Finset.Icc 1 1000, ArithmeticFunction.moebius n := fun u h1 h2 h3 h4 => by
    rw [← pieces_can_run h 1000 u 15 2 h1 (by omega) h4 (fun n => scores.getD n 0)
      fun n a b => (scores_published n a (by omega)).symm]
    refine joined_root _ _ _ _ _ _ _ _ (root_is 1000 (by decide +kernel)).symm fun i hi => ?_
    have := Finset.mem_Icc.1 hi
    exact (root_is _ (r i (Finset.mem_Icc.2 ⟨this.1, this.2.trans h3⟩))).symm
  exact ⟨(run 100 (by omega) (by omega) (by omega) (by omega)).symm.trans pieces_numbers.1,
    run 20 (by omega) (by omega) (by omega) (by omega)⟩

#print axioms tables_agree
#print axioms scores_published
#print axioms places_published
#print axioms line_unfold
#print axioms fast_unfold
#print axioms sieve_unfold
#print axioms scores_unfold
#print axioms walk_unfold
#print axioms walk_pieces_unfold
#print axioms pieces_unfold
#print axioms line_applied
#print axioms root_is
#print axioms fast_numbers
#print axioms fast_applied
#print axioms fast_can_run
#print axioms sieve_numbers
#print axioms sieve_applied
#print axioms scores_applied
#print axioms ratios
#print axioms only_95
#print axioms walk_numbers
#print axioms walk_applied
#print axioms top_is
#print axioms walk_pieces_numbers
#print axioms walk_pieces_applied
#print axioms pieces_numbers
#print axioms joined_root
#print axioms pieces_can_run
#print axioms pieces_applied
