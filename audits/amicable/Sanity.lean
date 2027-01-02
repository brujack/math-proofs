import AmicableChallenge
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Sanity theorems for the audit of `amicable`. Each `_unfold` theorem writes a challenge statement out
-- again, so a change in the audited text cannot pass silently. Each `_applied` theorem takes a challenge
-- statement as its hypothesis and draws published values from it: it would have no proof if the
-- statement were empty or gave other values. Each `_numbers` theorem works the same numbers out without
-- the statement, and finds the published values. Each `_can_run` theorem shows that all the conditions
-- of a statement can hold together. None of them cites the sorry-bodied challenge theorems as proofs.
--
-- The published values are from the On-Line Encyclopedia of Integer Sequences, https://oeis.org, as it
-- stood on 2027-01-02: A001065 (the sum of the proper divisors of n), and A002025 and A002046 (the
-- smaller and the larger number of each amicable pair; together they are A063990).

-- A001065 for n from 1 to 300. The 0 at the front is for the number 0.
def sums : List ℕ :=
  [0, 0, 1, 1, 3, 1, 6, 1, 7, 4, 8, 1, 16, 1, 10, 9, 15, 1, 21, 1, 22, 11, 14, 1, 36, 6, 16, 13, 28,
  1, 42, 1, 31, 15, 20, 13, 55, 1, 22, 17, 50, 1, 54, 1, 40, 33, 26, 1, 76, 8, 43, 21, 46, 1, 66,
  17, 64, 23, 32, 1, 108, 1, 34, 41, 63, 19, 78, 1, 58, 27, 74, 1, 123, 1, 40, 49, 64, 19, 90, 1,
  106, 40, 44, 1, 140, 23, 46, 33, 92, 1, 144, 21, 76, 35, 50, 25, 156, 1, 73, 57, 117, 1, 114, 1,
  106, 87, 56, 1, 172, 1, 106, 41, 136, 1, 126, 29, 94, 65, 62, 25, 240, 12, 64, 45, 100, 31, 186,
  1, 127, 47, 122, 1, 204, 27, 70, 105, 134, 1, 150, 1, 196, 51, 74, 25, 259, 35, 76, 81, 118, 1,
  222, 1, 148, 81, 134, 37, 236, 1, 82, 57, 218, 31, 201, 1, 130, 123, 86, 1, 312, 14, 154, 89, 136,
  1, 186, 73, 196, 63, 92, 1, 366, 1, 154, 65, 176, 43, 198, 29, 148, 131, 170, 1, 316, 1, 100, 141,
  203, 1, 270, 1, 265, 71, 104, 37, 300, 47, 106, 105, 226, 31, 366, 1, 166, 75, 110, 49, 384, 39,
  112, 77, 284, 31, 234, 1, 280, 178, 116, 1, 332, 1, 202, 153, 218, 1, 312, 53, 184, 83, 194, 1,
  504, 1, 157, 121, 190, 97, 258, 33, 232, 87, 218, 1, 476, 35, 130, 177, 255, 1, 270, 45, 328, 129,
  134, 1, 456, 59, 214, 93, 208, 1, 450, 1, 286, 175, 140, 97, 396, 1, 142, 137, 440, 1, 294, 1,
  220, 195, 218, 49, 531, 18, 250, 101, 226, 1, 390, 65, 274, 183, 152, 37, 568]

-- The first 20 pairs of A002025 and A002046.
def pairs : List (ℕ × ℕ) :=
  [(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368), (10744, 10856), (12285,
  14595), (17296, 18416), (63020, 76084), (66928, 66992), (67095, 71145), (69615, 87633), (79750,
  88730), (100485, 124155), (122265, 139815), (122368, 123152), (141664, 153176), (142310, 168730),
  (171856, 176336), (176272, 180848)]

-- The table of the Python program, written out again.
theorem table_unfold :
    (type_of% @Amicable.table) =
      (∀ (L : ℕ),
      ∀ (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ),
      ∀ (S : ℕ → Fin (L + 1) → ℕ),
      (∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t) →
      (S 1 = fun _ => 0) →
      (∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) →
      ∀ n : Fin (L + 1), S (L / 2 + 1) n = ∑ d ∈ n.val.properDivisors, d) :=
  rfl

-- The search of the Python program, written out again.
theorem python_unfold :
    (type_of% @Amicable.python) =
      (∀ (L : ℕ),
      ∀ (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ),
      ∀ (S : ℕ → Fin (L + 1) → ℕ),
      ∀ (P : List (ℕ × ℕ)),
      (∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t) →
      (S 1 = fun _ => 0) →
      (∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) →
      (P = ((List.finRange (L + 1)).map fun a => (a.val, S (L / 2 + 1) a)).filter
      fun x => x.1 < x.2 ∧ ∃ h : x.2 < L + 1, S (L / 2 + 1) ⟨x.2, h⟩ = x.1) →
      (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) :=
  rfl

-- The search of the Rust program, written out again.
theorem rust_unfold :
    (type_of% @Amicable.rust) =
      (∀ (L : ℕ),
      ∀ (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ),
      ∀ (S : ℕ → Fin (L + 1) → ℕ),
      ∀ (P : List (ℕ × ℕ)),
      (L ≤ 10 ^ 8) →
      (∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
      W d (m + d) (Function.update t ⟨m, h⟩ ((t ⟨m, h⟩ + d) % 2 ^ 32)) else t) →
      (S 1 = fun _ => 0) →
      (∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) →
      (P = (((List.finRange (L + 1)).drop 2).map fun a => (a.val, S (L / 2 + 1) a)).filter
      fun x => x.2 > x.1 ∧ ∃ h : x.2 < L + 1, S (L / 2 + 1) ⟨x.2, h⟩ = x.1) →
      (P.map Prod.fst).Pairwise (· < ·) ∧
      ∀ a b, (a, b) ∈ P ↔ a < b ∧ b ≤ L ∧
        ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) :=
  rfl

-- Euler's wider rule, written out again.
theorem euler_unfold :
    (type_of% @Amicable.euler) =
      (∀ (m n p q r : ℕ),
      (0 < m) →
      (m < n) →
      (p = (2 ^ (n - m) + 1) * 2 ^ m - 1) →
      (q = (2 ^ (n - m) + 1) * 2 ^ n - 1) →
      (r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1) →
      (p.Prime) →
      (q.Prime) →
      (r.Prime) →
      2 ^ n * (p * q) < 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * (p * q)).properDivisors, d = 2 ^ n * r ∧
      ∑ d ∈ (2 ^ n * r).properDivisors, d = 2 ^ n * (p * q)) :=
  rfl

-- The five pairs up to 10,000, written out again.
theorem five_unfold :
    (type_of% @Amicable.five) =
      (∀ (a b : ℕ),
      (a < b ∧ b ≤ 10 ^ 4 ∧ ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) ↔
      (a, b) ∈ ([(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (6232, 6368)] :
        List (ℕ × ℕ))) :=
  rfl

-- A run of the programs. `add` is the addition that a program uses: plain for Python, with the
-- remainder by 2 ^ 32 for Rust. After the walk of `d` from place `m` on, `add` has been used once at `m`,
-- `m + d`, `m + 2 * d` and so on, and nothing else has changed. `walk_is` proves that this is the walk
-- of the statements, one step at a time.
def plain (x d : ℕ) : ℕ := x + d
def bits (x d : ℕ) : ℕ := (x + d) % 2 ^ 32

def walk (add : ℕ → ℕ → ℕ) (L d m : ℕ) (t : Fin (L + 1) → ℕ) (i : Fin (L + 1)) : ℕ :=
  if m ≤ i.val ∧ (i.val - m) % d = 0 then add (t i) d else t i

def tables (add : ℕ → ℕ → ℕ) (L : ℕ) : ℕ → Fin (L + 1) → ℕ
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | d + 2 => walk add L (d + 1) (2 * (d + 1)) (tables add L (d + 1))

theorem walk_is (add : ℕ → ℕ → ℕ) (L d m : ℕ) (t : Fin (L + 1) → ℕ) (hd : 1 ≤ d) :
    walk add L d m t = if h : m < L + 1 then
      walk add L d (m + d) (Function.update t ⟨m, h⟩ (add (t ⟨m, h⟩) d)) else t := by
  funext i
  have hi := i.isLt
  by_cases h : m < L + 1
  · simp only [h, dite_true, walk]
    by_cases e : i = ⟨m, h⟩
    · subst e
      have h1 : ¬ m + d ≤ m := by omega
      simp [h1]
    · have e' : i.val ≠ m := fun c => e (Fin.ext c)
      rw [Function.update_of_ne e]
      by_cases h2 : m + d ≤ i.val
      · have h3 : (i.val - m) % d = (i.val - (m + d)) % d := by
          rw [show i.val - m = i.val - (m + d) + d by omega, Nat.add_mod_right]
        simp only [h2, h3, show m ≤ i.val by omega, true_and]
      · by_cases h4 : m ≤ i.val
        · have h5 : (i.val - m) % d ≠ 0 := by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          simp [h2, h5]
        · simp [h2, h4]
  · simp only [h, dite_false, walk]
    have h1 : ¬ m ≤ i.val := by omega
    simp [h1]

theorem tables_next (add : ℕ → ℕ → ℕ) (L d : ℕ) (hd : 1 ≤ d) :
    tables add L (d + 1) = walk add L d (2 * d) (tables add L d) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rfl

-- What the two programs list for the limit `L`: Python reads from 0 on, Rust from 2 on.
def listed (add : ℕ → ℕ → ℕ) (start L : ℕ) : List (ℕ × ℕ) :=
  (((List.finRange (L + 1)).drop start).map fun a => (a.val, tables add L (L / 2 + 1) a)).filter
    fun x => x.1 < x.2 ∧ ∃ h : x.2 < L + 1, tables add L (L / 2 + 1) ⟨x.2, h⟩ = x.1

-- The same entry and the same list in a form that Lean computes fast. `entry add n k` is what the walks
-- of 1, 2, ..., `k` leave under `n`.
def entry (add : ℕ → ℕ → ℕ) (n k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun d r => Bool.rec r (Bool.rec r (add r (Nat.succ d)) (Nat.beq (Nat.mod n (Nat.succ d)) 0))
      (Nat.ble (Nat.mul 2 (Nat.succ d)) n)) k

theorem entry_next (add : ℕ → ℕ → ℕ) (n k : ℕ) : entry add n (k + 1) =
    bif Nat.ble (2 * (k + 1)) n then
      (bif Nat.beq (n % (k + 1)) 0 then add (entry add n k) (k + 1) else entry add n k)
    else entry add n k := by
  have c : ∀ (a b : Bool) (x y : ℕ),
      Bool.rec (motive := fun _ => ℕ) x (Bool.rec (motive := fun _ => ℕ) x y b) a =
        bif a then (bif b then y else x) else x := by
    intro a b x y
    cases a <;> cases b <;> rfl
  exact c _ _ _ _

theorem entry_is (add : ℕ → ℕ → ℕ) (L k : ℕ) (i : Fin (L + 1)) :
    tables add L (k + 1) i = entry add i.val k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tables_next add L (k + 1) (by omega)]
    rw [entry_next]
    change (if 2 * (k + 1) ≤ i.val ∧ (i.val - 2 * (k + 1)) % (k + 1) = 0 then
      add (tables add L (k + 1) i) (k + 1) else tables add L (k + 1) i) = _
    rw [ih]
    by_cases h : 2 * (k + 1) ≤ i.val
    · have h1 : (i.val - 2 * (k + 1)) % (k + 1) = i.val % (k + 1) := by
        conv_rhs => rw [show i.val = i.val - 2 * (k + 1) + (k + 1) * 2 by omega, Nat.add_mul_mod_self_left]
      rw [h1, Nat.ble_eq_true_of_le h, Bool.cond_true]
      by_cases h2 : i.val % (k + 1) = 0
      · simp [h, h2]
      · have h3 : Nat.beq (i.val % (k + 1)) 0 = false :=
          Bool.eq_false_iff.2 fun c => h2 (Nat.eq_of_beq_eq_true c)
        simp [h2, h3]
    · have h3 : Nat.ble (2 * (k + 1)) i.val = false :=
        Bool.eq_false_iff.2 fun c => h (Nat.le_of_ble_eq_true c)
      simp [h, h3]

-- The walks of numbers above half of `n` do not meet `n`.
theorem entry_half (add : ℕ → ℕ → ℕ) (n k : ℕ) : entry add n k = entry add n (min k (n / 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : 2 * (k + 1) ≤ n
    · rw [show min (k + 1) (n / 2) = k + 1 by omega]
    · rw [show min (k + 1) (n / 2) = min k (n / 2) by omega, ← ih]
      have h3 : Nat.ble (2 * (k + 1)) n = false :=
        Bool.eq_false_iff.2 fun c => h (Nat.le_of_ble_eq_true c)
      rw [entry_next, h3, Bool.cond_false]

def quick (add : ℕ → ℕ → ℕ) (start L : ℕ) : List (ℕ × ℕ) :=
  (((List.range (L + 1)).drop start).map fun a => (a, entry add a (min (L / 2) (a / 2)))).filter
    fun x => Nat.blt x.1 x.2 && (Nat.ble x.2 L && Nat.beq (entry add x.2 (min (L / 2) (x.2 / 2))) x.1)

theorem listed_is (add : ℕ → ℕ → ℕ) (start L : ℕ) : listed add start L = quick add start L := by
  have q : (fun a : Fin (L + 1) => (a.val, tables add L (L / 2 + 1) a)) =
      (fun a => (a, entry add a (min (L / 2) (a / 2)))) ∘ Fin.val := by
    funext a
    simp only [Function.comp_apply, entry_is]
    rw [entry_half]
  rw [listed, quick, ← List.map_coe_finRange_eq_range, ← List.map_drop, List.map_map, q]
  refine List.filter_congr fun x _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [entry_is, entry_half] at h3
    exact ⟨Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le (by omega), Nat.beq_eq.mpr h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Nat.le_of_ble_eq_true h1, Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h2), ?_⟩
    rw [entry_is, entry_half]
    exact Nat.eq_of_beq_eq_true h3

-- The run of the Python table for the limit 300, without the statement: A001065 up to 300.
theorem table_numbers :
    ∀ n : Fin (300 + 1), tables plain 300 (300 / 2 + 1) n = sums.getD n.val 0 := by
  have h : ∀ n ≤ 300, entry plain n (300 / 2) = sums.getD n 0 := by decide +kernel
  intro n
  rw [entry_is]
  exact h n.val (by omega)

-- From the statement: the sums of the proper divisors up to 300 are those of A001065.
theorem table_applied (h : type_of% @Amicable.table) :
    ∀ n ≤ 300, ∑ d ∈ n.properDivisors, d = sums.getD n 0 := by
  intro n hn
  have u := h 300 (walk plain 300) (tables plain 300) (fun d m t hd => walk_is plain 300 d m t hd)
    rfl (fun d hd => tables_next plain 300 d hd) ⟨n, by omega⟩
  rw [← table_numbers ⟨n, by omega⟩, u]

-- The conditions of `Amicable.table` can hold together, for every limit.
theorem table_can_run (L : ℕ) :
    ∃ (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ) (S : ℕ → Fin (L + 1) → ℕ),
      (∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
        W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t) ∧
      (S 1 = fun _ => 0) ∧ ∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d) :=
  ⟨walk plain L, tables plain L, fun d m t hd => walk_is plain L d m t hd, rfl,
    fun d hd => tables_next plain L d hd⟩

-- The runs of the Python program for the limits 283, 284 and 1210, without the statement. 284 and 1210
-- are themselves the larger number of a pair.
theorem python_numbers :
    listed plain 0 283 = [] ∧ listed plain 0 284 = [(220, 284)] ∧
      listed plain 0 1210 = [(220, 284), (1184, 1210)] := by
  simp only [listed_is]
  decide +kernel

-- From the statement: up to 283 there is no amicable pair, up to 284 there is one, and up to 1210 there
-- are the first two of A002025 and A002046, and no other.
theorem python_applied (h : type_of% @Amicable.python) :
    ∀ x ∈ [(283, []), (284, pairs.take 1), (1210, pairs.take 2)],
      ∀ a b, (a < b ∧ b ≤ x.1 ∧ ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) ↔
        (a, b) ∈ x.2 := by
  have u := fun L a b => (h L (walk plain L) (tables plain L) (listed plain 0 L)
    (fun d m t hd => walk_is plain L d m t hd) rfl (fun d hd => tables_next plain L d hd) rfl).2 a b
  intro x hx a b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [← u 283 a b, python_numbers.1]
  · rw [← u 284 a b, python_numbers.2.1]
    rfl
  · rw [← u 1210 a b, python_numbers.2.2]
    rfl

-- The conditions of `Amicable.python` can hold together, for every limit.
theorem python_can_run (L : ℕ) :
    ∃ (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ) (S : ℕ → Fin (L + 1) → ℕ) (P : List (ℕ × ℕ)),
      (∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
        W d (m + d) (Function.update t ⟨m, h⟩ (t ⟨m, h⟩ + d)) else t) ∧
      (S 1 = fun _ => 0) ∧ (∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) ∧
      P = ((List.finRange (L + 1)).map fun a => (a.val, S (L / 2 + 1) a)).filter
        fun x => x.1 < x.2 ∧ ∃ h : x.2 < L + 1, S (L / 2 + 1) ⟨x.2, h⟩ = x.1 :=
  ⟨walk plain L, tables plain L, listed plain 0 L, fun d m t hd => walk_is plain L d m t hd, rfl,
    fun d hd => tables_next plain L d hd, rfl⟩

-- The runs of the Rust program for the limits 283, 284 and 1210, without the statement.
theorem rust_numbers :
    listed bits 2 283 = [] ∧ listed bits 2 284 = [(220, 284)] ∧
      listed bits 2 1210 = [(220, 284), (1184, 1210)] := by
  simp only [listed_is]
  decide +kernel

-- The same from the statement about the Rust program.
theorem rust_applied (h : type_of% @Amicable.rust) :
    ∀ x ∈ [(283, []), (284, pairs.take 1), (1210, pairs.take 2)],
      ∀ a b, (a < b ∧ b ≤ x.1 ∧ ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) ↔
        (a, b) ∈ x.2 := by
  have u := fun L (hL : L ≤ 10 ^ 8) a b => (h L (walk bits L) (tables bits L) (listed bits 2 L) hL
    (fun d m t hd => walk_is bits L d m t hd) rfl (fun d hd => tables_next bits L d hd) rfl).2 a b
  intro x hx a b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [← u 283 (by norm_num) a b, rust_numbers.1]
  · rw [← u 284 (by norm_num) a b, rust_numbers.2.1]
    rfl
  · rw [← u 1210 (by norm_num) a b, rust_numbers.2.2]
    rfl

-- From the statement: at every limit from 284 up to 10^8, the largest of the program, the Rust list holds
-- the pair 220 and 284.
theorem rust_any (h : type_of% @Amicable.rust) (L : ℕ) (h1 : 284 ≤ L) (hL : L ≤ 10 ^ 8) :
    (220, 284) ∈ listed bits 2 L :=
  ((h L (walk bits L) (tables bits L) (listed bits 2 L) hL (fun d m t hd => walk_is bits L d m t hd) rfl
    (fun d hd => tables_next bits L d hd) rfl).2 220 284).2
    ⟨by norm_num, h1, by decide +kernel, by decide +kernel⟩

-- The conditions of `Amicable.rust` can hold together, for every limit up to 10^8.
theorem rust_can_run (L : ℕ) (hL : L ≤ 10 ^ 8) :
    ∃ (W : ℕ → ℕ → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℕ) (S : ℕ → Fin (L + 1) → ℕ) (P : List (ℕ × ℕ)),
      L ≤ 10 ^ 8 ∧
      (∀ d m t, 1 ≤ d → W d m t = if h : m < L + 1 then
        W d (m + d) (Function.update t ⟨m, h⟩ ((t ⟨m, h⟩ + d) % 2 ^ 32)) else t) ∧
      (S 1 = fun _ => 0) ∧ (∀ d, 1 ≤ d → S (d + 1) = W d (2 * d) (S d)) ∧
      P = (((List.finRange (L + 1)).drop 2).map fun a => (a.val, S (L / 2 + 1) a)).filter
        fun x => x.2 > x.1 ∧ ∃ h : x.2 < L + 1, S (L / 2 + 1) ⟨x.2, h⟩ = x.1 :=
  ⟨walk bits L, tables bits L, listed bits 2 L, hL, fun d m t hd => walk_is bits L d m t hd, rfl,
    fun d hd => tables_next bits L d hd, rfl⟩

-- The first four pairs that Euler's rule gives, as `m`, `n` and the pair. The first three are Thabit's
-- rule, with m = n - 1. All four stand in A002025 and A002046, the last one in row 792.
def ruled : List ((ℕ × ℕ) × ℕ × ℕ) :=
  [((1, 2), 220, 284), ((3, 4), 17296, 18416), ((6, 7), 9363584, 9437056),
  ((1, 8), 2172649216, 2181168896)]

-- The conditions of `Amicable.euler` can hold together: they do for these four choices.
theorem euler_can_run : ∀ x ∈ ruled, 0 < x.1.1 ∧ x.1.1 < x.1.2 ∧
    ((2 ^ (x.1.2 - x.1.1) + 1) * 2 ^ x.1.1 - 1).Prime ∧
    ((2 ^ (x.1.2 - x.1.1) + 1) * 2 ^ x.1.2 - 1).Prime ∧
    ((2 ^ (x.1.2 - x.1.1) + 1) ^ 2 * 2 ^ (x.1.1 + x.1.2) - 1).Prime := by
  intro x hx
  simp only [ruled, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- From the statement: these four pairs are amicable.
theorem euler_applied (h : type_of% @Amicable.euler) : ∀ x ∈ ruled, x.2.1 < x.2.2 ∧
    ∑ d ∈ x.2.1.properDivisors, d = x.2.2 ∧ ∑ d ∈ x.2.2.properDivisors, d = x.2.1 := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := euler_can_run x hx
  have u := h x.1.1 x.1.2 _ _ _ h1 h2 rfl rfl rfl h3 h4 h5
  simp only [ruled, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num at u ⊢ <;> exact u

-- The first of them without the statement, straight from the proper divisors.
theorem euler_numbers : ∀ x ∈ ruled.take 1,
    ∑ d ∈ x.2.1.properDivisors, d = x.2.2 ∧ ∑ d ∈ x.2.2.properDivisors, d = x.2.1 := by
  decide +kernel

-- The first five pairs of A002025 and A002046 without the statement, straight from their proper divisors.
theorem five_numbers : ∀ x ∈ pairs.take 5,
    ∑ d ∈ x.1.properDivisors, d = x.2 ∧ ∑ d ∈ x.2.properDivisors, d = x.1 := by
  decide +kernel

-- From the statement: of the numbers up to 10,000, exactly the first five published pairs are amicable.
theorem five_applied (h : type_of% @Amicable.five) (a b : ℕ) :
    (a < b ∧ b ≤ 10000 ∧ ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a) ↔
      (a, b) ∈ pairs.filter fun x => x.2 ≤ 10000 := by
  rw [show pairs.filter (fun x => x.2 ≤ 10000) = pairs.take 5 by decide +kernel]
  exact h a b

-- `Amicable.five` has no condition. Its left side is true for 220 and 284.
theorem five_can_run : ∃ a b : ℕ, a < b ∧ b ≤ 10 ^ 4 ∧
    ∑ d ∈ a.properDivisors, d = b ∧ ∑ d ∈ b.properDivisors, d = a :=
  ⟨220, 284, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩

#print axioms table_unfold
#print axioms python_unfold
#print axioms rust_unfold
#print axioms euler_unfold
#print axioms five_unfold
#print axioms walk_is
#print axioms tables_next
#print axioms entry_next
#print axioms entry_is
#print axioms entry_half
#print axioms listed_is
#print axioms table_numbers
#print axioms table_applied
#print axioms table_can_run
#print axioms python_numbers
#print axioms python_applied
#print axioms python_can_run
#print axioms rust_numbers
#print axioms rust_applied
#print axioms rust_any
#print axioms rust_can_run
#print axioms euler_can_run
#print axioms euler_applied
#print axioms euler_numbers
#print axioms five_numbers
#print axioms five_applied
#print axioms five_can_run
