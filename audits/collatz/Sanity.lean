import CollatzChallenge
import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

-- Sanity theorems for the audit of `collatz`. Each `_unfold` theorem writes a challenge statement out
-- again, so a change in the audited text cannot pass silently. Each `_applied` theorem takes a challenge
-- statement as its hypothesis and draws published values from it: it would have no proof if the statement
-- were empty or gave another value. The `_numbers` theorems work out the same runs without the statements.
-- The `_can_run` theorems show that all the conditions of a statement can hold together. None of them
-- cites the sorry-bodied challenge theorems as proofs.
--
-- The published values are from the On-Line Encyclopedia of Integer Sequences, https://oeis.org, as it stood
-- on 2027-01-02: A006577 (the number of steps down to 1), A006877 and A006878 (the record holders and their
-- numbers of steps) and A003079 (a circle of the rule with 3n - 1 in place of 3n + 1).

-- A006577 for n from 1 to 100. The 0 at the front is for the number 0.
def steps : List ℕ :=
  [0, 0, 1, 7, 2, 5, 8, 16, 3, 19, 6, 14, 9, 9, 17, 17, 4, 12, 20, 20, 7, 7, 15, 15, 10, 23, 10, 111, 18, 18,
  18, 106, 5, 26, 13, 13, 21, 21, 21, 34, 8, 109, 8, 29, 16, 16, 16, 104, 11, 24, 24, 24, 11, 11, 112, 112, 19,
  32, 19, 32, 19, 19, 107, 107, 6, 27, 27, 27, 14, 14, 14, 102, 22, 115, 22, 14, 22, 22, 35, 35, 9, 22, 110,
  110, 9, 9, 30, 30, 17, 30, 17, 92, 17, 17, 105, 105, 12, 118, 25, 25, 25]

-- A006877 and A006878 up to 1000: the record holders, and how many steps they take.
def holders : List ℕ := [1, 2, 3, 6, 7, 9, 18, 25, 27, 54, 73, 97, 129, 171, 231, 313, 327, 649, 703, 871]
def records : List ℕ :=
  [0, 1, 7, 8, 16, 19, 20, 23, 111, 112, 115, 118, 121, 124, 127, 130, 143, 144, 170, 178]

-- The rule of the walk, and the writing loop of the programs for a list with places up to `N`.
def step (n : ℕ) : ℕ := if n % 2 = 1 then 3 * n + 1 else n / 2

def write (N : ℕ) (c : ℕ → ℕ) (b : ℕ) (P : List ℕ) : ℕ → ℕ :=
  P.reverse.zipIdx.foldl (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c

-- The list after the numbers 1 to `n`, when the walks take the numbers of steps in `p` to an entry.
def table (N : ℕ) (T : ℕ → ℕ) (p : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun m => if m = 1 then 1 else 0
  | n + 1 => write N (table N T p n) (table N T p n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))

-- The record loop over the numbers 1 to `N` with the lengths `l`.
def loop (l : ℕ → ℕ) (N : ℕ) : List (ℕ × ℕ) :=
  ((List.range N).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
    if s.1 < (l (n + 1) : ℤ) then ((l (n + 1) : ℤ), s.2 ++ [(n + 1, l (n + 1))]) else s) (-1, [])).2

-- `table`, written out again.
theorem table_unfold :
    (type_of% @Collatz.table) =
      (∀ (N M : ℕ),
      (M ≤ N) →
      ∀ (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ),
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c) →
      (∀ m, C 0 m = if m = 1 then 1 else 0) →
      (∀ n < M, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n)) →
      (∀ n < M, C (n + 1) =
      B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) →
      ((∀ n ≤ M, ∀ m ≤ N, C n m ≠ 0 → IsLeast {k | T^[k] m = 1} (C n m - 1)) ∧
        (∀ n ≤ M, ∀ m, 1 ≤ m → m ≤ n → C n m ≠ 0) ∧
        ∀ n < M, C (n + 1) (n + 1) = C n (T^[p n] (n + 1)) + p n)) :=
  rfl

-- `finishes`, written out again.
theorem finishes_unfold :
    (type_of% @Collatz.finishes) =
      (∀ (N : ℕ) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ),
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c) →
      ((∃ (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ), (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
        (∀ n < N, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n)) ∧
        ∀ n < N, C (n + 1) =
          B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) ↔
        ∀ n, 1 ≤ n → n ≤ N → ∃ k, T^[k] n = 1)) :=
  rfl

-- `records`, written out again.
theorem records_unfold :
    (type_of% @Collatz.records) =
      (∀ (N : ℕ) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (R : List (ℕ × ℕ)),
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c) →
      (∀ m, C 0 m = if m = 1 then 1 else 0) →
      (∀ n < N, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n)) →
      (∀ n < N, C (n + 1) =
      B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) →
      (R = ((List.range N).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < ((C (n + 1) (n + 1) - 1 : ℕ) : ℤ) then
        (((C (n + 1) (n + 1) - 1 : ℕ) : ℤ), s.2 ++ [(n + 1, C (n + 1) (n + 1) - 1)]) else s) (-1, [])).2) →
      (R.Pairwise (fun a b => a.1 < b.1) ∧
        ∀ n k, (n, k) ∈ R ↔ 1 ≤ n ∧ n ≤ N ∧ IsLeast {i | T^[i] n = 1} k ∧
          ∀ m, 1 ≤ m → m < n → ∃ j < k, IsLeast {i | T^[i] m = 1} j)) :=
  rfl

-- `rust_records`, written out again.
theorem rust_records_unfold :
    (type_of% @Collatz.rust_records) =
      (∀ (N U V : ℕ) (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (D : ℕ →
        ℕ → ℕ) (q : ℕ → ℕ) (R : List (ℕ × ℕ)),
      (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) →
      (∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V) →
      (∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U}) →
      (∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1))) →
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c) →
      (N + 1 < U) →
      (∀ n < N, ∀ k, T^[k] (n + 1) < V) →
      (∀ m, D 0 m = if m = 1 then 1 else 0) →
      (∀ n < N, IsLeast {k | (S^[k] (n + 1, [])).1 ≤ N ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} (q n)) →
      (∀ n < N, D (n + 1) =
      B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2) →
      (R = ((List.range N).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < ((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ) then
        (((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ),
          s.2 ++ [(n + 1, D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1)])
      else s) (-1, [])).2) →
      ((∀ n ≤ N, ∀ m ≤ N, D n m ≠ 0 → IsLeast {k | T^[k] m = 1} (D n m - 1)) ∧
        (∀ n ≤ N, ∀ m, 1 ≤ m → m ≤ n → D n m ≠ 0) ∧
        R.Pairwise (fun a b => a.1 < b.1) ∧
        ∀ n k, (n, k) ∈ R ↔ 1 ≤ n ∧ n ≤ N ∧ IsLeast {i | T^[i] n = 1} k ∧
          ∀ m, 1 ≤ m → m < n → ∃ j < k, IsLeast {i | T^[i] m = 1} j)) :=
  rfl

-- `records_to_1000`, written out again.
theorem records_to_1000_unfold :
    (type_of% @Collatz.records_to_1000) =
      (∀ (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (R : List (ℕ × ℕ)),
      (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) →
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ 1000 then Function.update c x.1 (b + x.2 + 1) else c) c) →
      (∀ m, C 0 m = if m = 1 then 1 else 0) →
      (∀ n < 1000, IsLeast {k | T^[k] (n + 1) ≤ 1000 ∧ C n (T^[k] (n + 1)) ≠ 0} (p n)) →
      (∀ n < 1000, C (n + 1) =
      B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) →
      (R = ((List.range 1000).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < ((C (n + 1) (n + 1) - 1 : ℕ) : ℤ) then
        (((C (n + 1) (n + 1) - 1 : ℕ) : ℤ), s.2 ++ [(n + 1, C (n + 1) (n + 1) - 1)]) else s) (-1, [])).2) →
      (R = [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143), (649, 144),
        (703, 170), (871, 178)])) :=
  rfl

-- Steps counted one by one, with at most `k` of them: how the published lengths are checked.
def count : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | k + 1, x, a => if x = 1 then a else count k (step x) (a + 1)

theorem count_is (k x a : ℕ) (h : count k x a < a + k) :
    ∃ l, count k x a = a + l ∧ IsLeast {i | step^[i] x = 1} l := by
  induction k generalizing x a with
  | zero => exact absurd h (by simp [count])
  | succ k ih =>
    rw [count] at h ⊢
    split at h
    · rename_i hx
      subst hx
      exact ⟨0, by simp, rfl, fun _ _ => Nat.zero_le _⟩
    · rename_i hx
      rw [ite_eq_right hx]
      obtain ⟨l, h1, h2, h3⟩ := ih (step x) (a + 1) (by omega)
      refine ⟨l + 1, by omega, h2, fun i hi => ?_⟩
      cases i with
      | zero => exact absurd hi hx
      | succ i => exact Nat.succ_le_succ (h3 hi)

-- A006577 is right for the numbers from 1 to 100.
theorem steps_published (n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ 100) :
    IsLeast {k | step^[k] n = 1} (steps.getD n 0) := by
  have h : ∀ n < 100, count 130 (n + 1) 0 = steps.getD (n + 1) 0 ∧ steps.getD (n + 1) 0 < 130 := by decide +kernel
  obtain ⟨a, b⟩ := h (n - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at a b
  obtain ⟨l, h2, h3⟩ := count_is 130 n 0 (by omega)
  rwa [show steps.getD n 0 = l by omega]

-- Every number from 1 to 1000 comes down to 1.
theorem home (n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ 1000) : ∃ k, step^[k] n = 1 := by
  have h : ∀ n < 1000, count 179 (n + 1) 0 < 179 := by decide +kernel
  have a := h (n - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at a
  obtain ⟨l, -, h2, -⟩ := count_is 179 n 0 (by omega)
  exact ⟨l, h2⟩

-- How many steps the walks of 1 to 30 take to an entry, in a list that ends at 30.
def toEntry (n : ℕ) : ℕ := [0, 1, 6, 0, 0, 1, 10, 0, 3, 0, 0, 1, 0, 0, 10, 0, 0, 1, 5,
   0, 3, 0, 0, 1, 3, 0, 96, 0, 0, 1].getD n 0

theorem table_can_run : ∀ n < 30,
    IsLeast {k | step^[k] (n + 1) ≤ 30 ∧ table 30 step toEntry n (step^[k] (n + 1)) ≠ 0} (toEntry n) := by
  have h : ∀ n < 30, (step^[toEntry n] (n + 1) ≤ 30 ∧
      table 30 step toEntry n (step^[toEntry n] (n + 1)) ≠ 0) ∧ ∀ k < toEntry n,
        ¬ (step^[k] (n + 1) ≤ 30 ∧ table 30 step toEntry n (step^[k] (n + 1)) ≠ 0) := by decide +kernel
  exact fun n hn => ⟨(h n hn).1, fun k hk => not_lt.1 fun h' => (h n hn).2 k h' hk⟩

-- The entries of that run are the published numbers of steps, plus 1.
theorem table_numbers : ∀ m < 30, table 30 step toEntry 30 (m + 1) = steps.getD (m + 1) 0 + 1 := by
  decide +kernel

-- All three parts of the statement: the entries are lengths, every number that had its turn has one, and the
-- walk of 27 stops after 96 steps at 23, so that its entry is that of 23 and 96 more.
theorem table_applied (h : type_of% @Collatz.table) :
    (∀ m < 30, IsLeast {k | step^[k] (m + 1) = 1} (steps.getD (m + 1) 0)) ∧
      (∀ m < 30, table 30 step toEntry 30 (m + 1) ≠ 0) ∧
      table 30 step toEntry 27 27 = table 30 step toEntry 26 23 + 96 := by
  obtain ⟨a, b, c⟩ := h 30 30 le_rfl step (write 30) (table 30 step toEntry) toEntry (fun _ _ _ => rfl)
    (fun _ => rfl) table_can_run fun _ _ => rfl
  refine ⟨fun m hm => ?_, fun m hm => b 30 le_rfl (m + 1) (by omega) hm, ?_⟩
  · have d := a 30 le_rfl (m + 1) hm
    rw [table_numbers m hm] at d
    exact d (Nat.succ_ne_zero _)
  · have d := c 26 (by omega)
    have e : step^[toEntry 26] (26 + 1) = 23 := by decide +kernel
    rw [e] at d
    exact d

-- The rule with 3n - 1. Its walk of 5 never comes to 1: it goes round the circle of A003079.
def other (n : ℕ) : ℕ := if n % 2 = 1 then 3 * n - 1 else n / 2

theorem circle_published : (List.range 5).map (fun k => other^[k] 5) = [5, 14, 7, 20, 10] ∧ other^[5] 5 = 5 := by
  decide

theorem never_home (k : ℕ) : other^[k] 5 ≠ 1 := by
  have h : ∀ x ∈ [5, 14, 7, 20, 10], other x ∈ [5, 14, 7, 20, 10] := by decide
  have a : other^[k] 5 ∈ [5, 14, 7, 20, 10] := by
    induction k with
    | zero => decide
    | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih
  intro e
  rw [e] at a
  exact absurd a (by decide)

-- A run that never ends: with a list up to 5, the first four turns of this rule end, and the fifth does not.
def toEntryOther (n : ℕ) : ℕ := [0, 1, 3, 0].getD n 0

theorem table_part_can_run : ∀ n < 4,
    IsLeast {k | other^[k] (n + 1) ≤ 5 ∧ table 5 other toEntryOther n (other^[k] (n + 1)) ≠ 0}
      (toEntryOther n) := by
  have h : ∀ n < 4, (other^[toEntryOther n] (n + 1) ≤ 5 ∧
      table 5 other toEntryOther n (other^[toEntryOther n] (n + 1)) ≠ 0) ∧ ∀ k < toEntryOther n,
        ¬ (other^[k] (n + 1) ≤ 5 ∧ table 5 other toEntryOther n (other^[k] (n + 1)) ≠ 0) := by decide
  exact fun n hn => ⟨(h n hn).1, fun k hk => not_lt.1 fun h' => (h n hn).2 k h' hk⟩

theorem table_part_applied (h : type_of% @Collatz.table) : IsLeast {k | other^[k] 3 = 1} 4 :=
  (h 5 4 (by omega) other (write 5) (table 5 other toEntryOther) toEntryOther (fun _ _ _ => rfl) (fun _ => rfl)
    table_part_can_run fun _ _ => rfl).1 4 le_rfl 3 (by omega) (by decide)

-- The writing loop keeps an entry for the number 1, so a walk that comes to 1 meets an entry.
theorem keeps_one (N b : ℕ) (L : List (ℕ × ℕ)) (c : ℕ → ℕ) (h : c 1 ≠ 0) :
    L.foldl (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c 1 ≠ 0 := by
  induction L generalizing c with
  | nil => exact h
  | cons x L ih =>
    refine ih _ ?_
    beta_reduce
    split
    · rw [Function.update_apply]
      split
      · omega
      · exact h
    · exact h

-- When all numbers from 1 to `N` come down to 1, there is a finished run.
theorem records_can_run (N : ℕ) (T : ℕ → ℕ) (home : ∀ n, 1 ≤ n → n ≤ N → ∃ k, T^[k] n = 1) :
    ∃ (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ), (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < N, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n)) ∧
      ∀ n < N, C (n + 1) =
        write N (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1)) := by
  let q : ℕ → (ℕ → ℕ) → ℕ := fun n c => sInf {k | T^[k] (n + 1) ≤ N ∧ c (T^[k] (n + 1)) ≠ 0}
  let C : ℕ → ℕ → ℕ := fun n => Nat.rec (fun m => if m = 1 then 1 else 0)
    (fun n c => write N c (c (T^[q n c] (n + 1))) ((List.range (q n c)).map fun k => T^[k] (n + 1))) n
  have one : ∀ n, C n 1 ≠ 0 := by
    intro n
    induction n with
    | zero => exact one_ne_zero
    | succ n ih => exact keeps_one N _ _ _ ih
  refine ⟨C, fun n => q n (C n), fun _ => rfl, fun n hn => ?_, fun _ _ => rfl⟩
  obtain ⟨k, hk⟩ := home (n + 1) (by omega) hn
  exact ⟨Nat.sInf_mem ⟨k, by rw [Set.mem_ofPred_eq, hk]; exact ⟨by omega, one n⟩⟩, fun _ h => Nat.sInf_le h⟩

-- Both directions of `finishes`: a run over 1 to 30 gives the walks of those numbers an end, and the rule
-- with 3n - 1 has no finished run over 1 to 5.
theorem finishes_applied (h : type_of% @Collatz.finishes) :
    (∀ n, 1 ≤ n → n ≤ 30 → ∃ k, step^[k] n = 1) ∧
      ¬ ∃ (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ), (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
        (∀ n < 5, IsLeast {k | other^[k] (n + 1) ≤ 5 ∧ C n (other^[k] (n + 1)) ≠ 0} (p n)) ∧
        ∀ n < 5, C (n + 1) =
          write 5 (C n) (C n (other^[p n] (n + 1))) ((List.range (p n)).map fun k => other^[k] (n + 1)) := by
  refine ⟨(h 30 step (write 30) fun _ _ _ => rfl).1
    ⟨table 30 step toEntry, toEntry, fun _ => rfl, table_can_run, fun _ _ => rfl⟩, fun run => ?_⟩
  obtain ⟨k, hk⟩ := (h 5 other (write 5) fun _ _ _ => rfl).1 run 5 (by omega) (by omega)
  exact never_home k hk

-- And back: because 1 to 1000 come down to 1, there is a finished run over them.
theorem finishes_back_applied (h : type_of% @Collatz.finishes) :
    ∃ (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ), (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < 1000, IsLeast {k | step^[k] (n + 1) ≤ 1000 ∧ C n (step^[k] (n + 1)) ≠ 0} (p n)) ∧
      ∀ n < 1000, C (n + 1) =
        write 1000 (C n) (C n (step^[p n] (n + 1))) ((List.range (p n)).map fun k => step^[k] (n + 1)) :=
  (h 1000 step (write 1000) fun _ _ _ => rfl).2 home

-- The result of the run over 1 to 30 is the published list of record holders up to 30.
theorem records_numbers :
    loop (fun n => table 30 step toEntry n n - 1) 30 = (holders.zip records).take 9 := by
  decide +kernel

theorem records_applied (h : type_of% @Collatz.records) :
    ((holders.zip records).take 9).Pairwise (fun a b => a.1 < b.1) ∧
      (∀ x ∈ (holders.zip records).take 9, IsLeast {i | step^[i] x.1 = 1} x.2 ∧
        ∀ m, 1 ≤ m → m < x.1 → ∃ j < x.2, IsLeast {i | step^[i] m = 1} j) ∧
      ¬ ∀ m, 1 ≤ m → m < 19 → ∃ j < 20, IsLeast {i | step^[i] m = 1} j := by
  obtain ⟨o, a⟩ := h 30 step (write 30) (table 30 step toEntry) toEntry _ (fun _ _ _ => rfl) (fun _ => rfl)
    table_can_run (fun _ _ => rfl) rfl
  change (loop (fun n => table 30 step toEntry n n - 1) 30).Pairwise _ at o
  rw [records_numbers] at o
  change ∀ n k, (n, k) ∈ loop (fun n => table 30 step toEntry n n - 1) 30 ↔ _ at a
  rw [records_numbers] at a
  refine ⟨o, fun x hx => ((a x.1 x.2).1 hx).2.2, fun tie => ?_⟩
  exact absurd ((a 19 20).2 ⟨by omega, by omega, steps_published 19 (by omega) (by omega), tie⟩) (by decide)

-- The published record holders up to 1000, with the steps of every number counted one by one: each holder
-- takes the published number of steps, more than the one before it, and no number between two of them takes
-- more steps than the last holder before it.
theorem records_to_1000_numbers :
    (∀ x ∈ holders.zip records, count 179 x.1 0 = x.2) ∧ records.Pairwise (· < ·) ∧
      ∀ n < 1000, count 179 (n + 1) 0 ≤
        ((((holders.zip records).filter (·.1 ≤ n + 1)).getLast?.map (·.2)).getD 0) := by
  refine ⟨by decide +kernel, by decide, by decide +kernel⟩

theorem loop_is (l : ℕ → ℕ) (N : ℕ) : loop l N =
    ((List.range N).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (l (n + 1) : ℤ) then ((l (n + 1) : ℤ), s.2 ++ [(n + 1, l (n + 1))]) else s) (-1, [])).2 := rfl

theorem records_to_1000_applied (h : type_of% @Collatz.records_to_1000) :
    ∃ (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ), (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < 1000, IsLeast {k | step^[k] (n + 1) ≤ 1000 ∧ C n (step^[k] (n + 1)) ≠ 0} (p n)) ∧
      (∀ n < 1000, C (n + 1) =
        write 1000 (C n) (C n (step^[p n] (n + 1))) ((List.range (p n)).map fun k => step^[k] (n + 1))) ∧
      loop (fun n => C n n - 1) 1000 = holders.zip records := by
  obtain ⟨C, p, h₀, hp, hC⟩ := records_can_run 1000 step home
  have r := h step (write 1000) C p (loop (fun n => C n n - 1) 1000) (fun _ => rfl) (fun _ _ _ => rfl) h₀ hp hC
    (loop_is _ _)
  exact ⟨C, p, h₀, hp, hC, r.trans (by decide)⟩

-- The Rust program. `wide` is its step in wide words, `away` how many of them it makes, and `turn` one turn
-- of its loop. `turnBy` is the same turn with the numbers of wide steps given.
def wide (V x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) % V

noncomputable def away (U V x : ℕ) : ℕ := sInf {a | 0 < a ∧ (wide V)^[a] (3 * x + 1) < U}

def turnBy (U V : ℕ) (A : ℕ → ℕ) (s : ℕ × List ℕ) : ℕ × List ℕ :=
  if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
  else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
  else ((wide V)^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1))

noncomputable def turn (U V : ℕ) : ℕ × List ℕ → ℕ × List ℕ := turnBy U V (away U V)

-- The list of the Rust program after the numbers 1 to `n`, when its loop makes `q` turns for each.
def rustTable (N U V : ℕ) (A q : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun m => if m = 1 then 1 else 0
  | n + 1 => write N (rustTable N U V A q n) (rustTable N U V A q n ((turnBy U V A)^[q n] (n + 1, [])).1)
      ((turnBy U V A)^[q n] (n + 1, [])).2

-- The real turn agrees with the given one on a walk whose wide pieces have the given lengths.
theorem turn_is (U V : ℕ) (A : ℕ → ℕ) (x : ℕ) (k : ℕ)
    (h : ∀ i < k, (((turnBy U V A)^[i] (x, [])).1 % 2 = 0 ∨ 3 * ((turnBy U V A)^[i] (x, [])).1 + 1 < U) ∨
      away U V ((turnBy U V A)^[i] (x, [])).1 = A ((turnBy U V A)^[i] (x, [])).1) :
    (turn U V)^[k] (x, []) = (turnBy U V A)^[k] (x, []) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih fun i hi => h i (by omega)]
    have a := h k (by omega)
    generalize (turnBy U V A)^[k] (x, []) = s at a ⊢
    unfold turn turnBy
    split
    · rfl
    · rename_i h1
      split
      · rfl
      · rename_i h2
        rw [a.resolve_left (by omega)]

-- The number that the Rust walk returns for `n`: the entry where it stopped plus the path, less 1.
def returned (N U V : ℕ) (A q : ℕ → ℕ) (n : ℕ) : ℕ :=
  rustTable N U V A q (n - 1) ((turnBy U V A)^[q (n - 1)] (n, [])).1 + ((turnBy U V A)^[q (n - 1)] (n, [])).2.length - 1

-- Where the given numbers of wide steps are the real ones, and the loop stops after `q` turns and not before,
-- this is a run of the Rust program.
theorem rust_run (N U V : ℕ) (A q : ℕ → ℕ)
    (ha : ∀ n < N, ∀ i < q n, (((turnBy U V A)^[i] (n + 1, [])).1 % 2 = 0 ∨
      3 * ((turnBy U V A)^[i] (n + 1, [])).1 + 1 < U) ∨
        away U V ((turnBy U V A)^[i] (n + 1, [])).1 = A ((turnBy U V A)^[i] (n + 1, [])).1)
    (hq : ∀ n < N, (((turnBy U V A)^[q n] (n + 1, [])).1 ≤ N ∧
      rustTable N U V A q n ((turnBy U V A)^[q n] (n + 1, [])).1 ≠ 0) ∧ ∀ k < q n,
        ¬ (((turnBy U V A)^[k] (n + 1, [])).1 ≤ N ∧
          rustTable N U V A q n ((turnBy U V A)^[k] (n + 1, [])).1 ≠ 0)) :
    (∀ n < N, ∀ k ≤ q n, (turn U V)^[k] (n + 1, []) = (turnBy U V A)^[k] (n + 1, [])) ∧
      (∀ n < N, IsLeast {k | ((turn U V)^[k] (n + 1, [])).1 ≤ N ∧
        rustTable N U V A q n ((turn U V)^[k] (n + 1, [])).1 ≠ 0} (q n)) ∧
      ∀ n < N, rustTable N U V A q (n + 1) =
        write N (rustTable N U V A q n) (rustTable N U V A q n ((turn U V)^[q n] (n + 1, [])).1)
          ((turn U V)^[q n] (n + 1, [])).2 := by
  have same : ∀ n < N, ∀ k ≤ q n, (turn U V)^[k] (n + 1, []) = (turnBy U V A)^[k] (n + 1, []) :=
    fun n hn k hk => turn_is U V A (n + 1) k fun i hi => ha n hn i (by omega)
  refine ⟨same, fun n hn => ⟨?_, fun k hk => not_lt.1 fun h => ?_⟩, fun n hn => ?_⟩
  · rw [Set.mem_ofPred_eq, same n hn _ le_rfl]
    exact (hq n hn).1
  · rw [Set.mem_ofPred_eq, same n hn k h.le] at hk
    exact (hq n hn).2 k h hk
  · rw [same n hn _ le_rfl]
    rfl

-- What the statement about the Rust program says of such a run.
theorem rust_says (h : type_of% @Collatz.rust_records) (N U V : ℕ) (A q : ℕ → ℕ) (hU : N + 1 < U)
    (hV : ∀ n < N, ∀ k, step^[k] (n + 1) < V)
    (same : ∀ n < N, ∀ k ≤ q n, (turn U V)^[k] (n + 1, []) = (turnBy U V A)^[k] (n + 1, []))
    (hq : ∀ n < N, IsLeast {k | ((turn U V)^[k] (n + 1, [])).1 ≤ N ∧
      rustTable N U V A q n ((turn U V)^[k] (n + 1, [])).1 ≠ 0} (q n))
    (hD : ∀ n < N, rustTable N U V A q (n + 1) =
      write N (rustTable N U V A q n) (rustTable N U V A q n ((turn U V)^[q n] (n + 1, [])).1)
        ((turn U V)^[q n] (n + 1, [])).2) :
    (∀ m ≤ N, rustTable N U V A q N m ≠ 0 →
      IsLeast {k | step^[k] m = 1} (rustTable N U V A q N m - 1)) ∧
      (∀ m, 1 ≤ m → m ≤ N → rustTable N U V A q N m ≠ 0) ∧
      (loop (returned N U V A q) N).Pairwise (fun a b => a.1 < b.1) ∧
      ∀ n k, (n, k) ∈ loop (returned N U V A q) N ↔ 1 ≤ n ∧ n ≤ N ∧ IsLeast {i | step^[i] n = 1} k ∧
        ∀ m, 1 ≤ m → m < n → ∃ j < k, IsLeast {i | step^[i] m = 1} j := by
  have a := h N U V step (wide V) (away U V) (turn U V) (write N) (rustTable N U V A q) q _ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) hU hV (fun _ => rfl) hq hD rfl
  refine ⟨a.1 N le_rfl, a.2.1 N le_rfl, ?_⟩
  have e : loop (returned N U V A q) N = _ := congrArg Prod.snd (List.foldl_ext _
    (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < ((rustTable N U V A q n ((turn U V)^[q n] (n + 1, [])).1 +
          ((turn U V)^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ) then
        (((rustTable N U V A q n ((turn U V)^[q n] (n + 1, [])).1 +
          ((turn U V)^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ),
          s.2 ++ [(n + 1, rustTable N U V A q n ((turn U V)^[q n] (n + 1, [])).1 +
            ((turn U V)^[q n] (n + 1, [])).2.length - 1)])
      else s) (-1, []) fun s n hn => by
        rw [same n (List.mem_range.1 hn) _ le_rfl]
        rfl)
  rw [e]
  exact a.2.2

-- No walk of 1 to 30 leaves these numbers.
def seen : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
  28, 29, 30, 31, 32, 34, 35, 38, 40, 41, 44, 46, 47, 52, 53, 58, 61, 62, 64, 70, 71, 76, 80, 82,
  88, 91, 92, 94, 103, 106, 107, 121, 122, 124, 137, 142, 155, 160, 161, 167, 175, 182, 184, 206,
  214, 233, 242, 244, 251, 263, 274, 283, 310, 319, 322, 325, 334, 350, 364, 377, 395, 412, 425,
  433, 445, 466, 479, 484, 488, 502, 526, 566, 577, 593, 638, 650, 668, 700, 719, 754, 790, 850,
  866, 890, 911, 958, 976, 1079, 1132, 1154, 1186, 1276, 1300, 1336, 1367, 1438, 1619, 1732, 1780,
  1822, 2051, 2158, 2308, 2429, 2734, 3077, 3238, 3644, 4102, 4616, 4858, 6154, 7288, 9232]

theorem stays (N V : ℕ) (L : List ℕ) (h1 : ∀ n < N, n + 1 ∈ L) (h2 : ∀ x ∈ L, step x ∈ L ∧ x < V) :
    ∀ n < N, ∀ k, step^[k] (n + 1) < V := by
  intro n hn k
  refine (h2 _ ?_).2
  induction k with
  | zero => exact h1 n hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact (h2 _ ih).1

-- The real sizes of the words, 2 ^ 64 and 2 ^ 128, and the numbers from 1 to 30. No walk needs the wide words.
theorem rust_can_run :
    (30 + 1 < 2 ^ 64 ∧ ∀ n < 30, ∀ k, step^[k] (n + 1) < 2 ^ 128) ∧
      (∀ n < 30, ∀ k ≤ toEntry n,
        (turn (2 ^ 64) (2 ^ 128))^[k] (n + 1, []) = (turnBy (2 ^ 64) (2 ^ 128) fun _ => 0)^[k] (n + 1, [])) ∧
      (∀ n < 30, IsLeast {k | ((turn (2 ^ 64) (2 ^ 128))^[k] (n + 1, [])).1 ≤ 30 ∧
        rustTable 30 (2 ^ 64) (2 ^ 128) (fun _ => 0) toEntry n
          ((turn (2 ^ 64) (2 ^ 128))^[k] (n + 1, [])).1 ≠ 0} (toEntry n)) ∧
      ∀ n < 30, rustTable 30 (2 ^ 64) (2 ^ 128) (fun _ => 0) toEntry (n + 1) =
        write 30 (rustTable 30 (2 ^ 64) (2 ^ 128) (fun _ => 0) toEntry n)
          (rustTable 30 (2 ^ 64) (2 ^ 128) (fun _ => 0) toEntry n
            ((turn (2 ^ 64) (2 ^ 128))^[toEntry n] (n + 1, [])).1)
          ((turn (2 ^ 64) (2 ^ 128))^[toEntry n] (n + 1, [])).2 :=
  ⟨⟨by norm_num, stays 30 (2 ^ 128) seen (by decide +kernel) (by decide +kernel)⟩,
    rust_run 30 (2 ^ 64) (2 ^ 128) (fun _ => 0) toEntry
      (fun n hn i hi => .inl ((by decide +kernel : ∀ n < 30, ∀ i < toEntry n,
        ((turnBy (2 ^ 64) (2 ^ 128) fun _ => 0)^[i] (n + 1, [])).1 % 2 = 0 ∨
          3 * ((turnBy (2 ^ 64) (2 ^ 128) fun _ => 0)^[i] (n + 1, [])).1 + 1 < 2 ^ 64) n hn i hi))
      (by decide +kernel)⟩

theorem rust_numbers :
    loop (returned 30 (2 ^ 64) (2 ^ 128) (fun _ => 0) toEntry) 30 = (holders.zip records).take 9 ∧
      ∀ m < 30, rustTable 30 (2 ^ 64) (2 ^ 128) (fun _ => 0) toEntry 30 (m + 1) = steps.getD (m + 1) 0 + 1 := by
  decide +kernel

theorem rust_applied (h : type_of% @Collatz.rust_records) :
    (∀ m < 30, IsLeast {k | step^[k] (m + 1) = 1} (steps.getD (m + 1) 0)) ∧
      ((holders.zip records).take 9).Pairwise (fun a b => a.1 < b.1) ∧
      (∀ x ∈ (holders.zip records).take 9, IsLeast {i | step^[i] x.1 = 1} x.2 ∧
        ∀ m, 1 ≤ m → m < x.1 → ∃ j < x.2, IsLeast {i | step^[i] m = 1} j) ∧
      ¬ ∀ m, 1 ≤ m → m < 19 → ∃ j < 20, IsLeast {i | step^[i] m = 1} j := by
  obtain ⟨⟨hU, hV⟩, same, hq, hD⟩ := rust_can_run
  obtain ⟨a, d, o, b⟩ := rust_says h 30 _ _ _ toEntry hU hV same hq hD
  rw [rust_numbers.1] at o b
  refine ⟨fun m hm => ?_, o, fun x hx => ((b x.1 x.2).1 hx).2.2, fun tie => ?_⟩
  · have c := a (m + 1) hm
    rw [rust_numbers.2 m hm] at c
    exact c (rust_numbers.2 m hm ▸ d (m + 1) (by omega) hm)
  · exact absurd ((b 19 20).2 ⟨by omega, by omega, steps_published 19 (by omega) (by omega), tie⟩) (by decide)

-- Small words, so that the walks need the wide ones: below 16 and below 64, and the numbers from 1 to 9. The
-- walks of 3, 7 and 9 pass 16. `pieces` has the numbers of wide steps, `turns` those of the turns of the loop.
def pieces (x : ℕ) : ℕ := if x = 11 then 4 else if x = 13 then 2 else 1
def turns (n : ℕ) : ℕ := [0, 1, 5, 0, 0, 1, 4, 0, 2].getD n 0

theorem pieces_is : ∀ x ∈ [5, 7, 9, 11, 13], away 16 64 x = pieces x := by
  have h : ∀ x ∈ [5, 7, 9, 11, 13], (0 < pieces x ∧ (wide 64)^[pieces x] (3 * x + 1) < 16) ∧
      ∀ a < pieces x, ¬ (0 < a ∧ (wide 64)^[a] (3 * x + 1) < 16) := by decide +kernel
  exact fun x hx => IsLeast.csInf_eq ⟨(h x hx).1, fun a ha => not_lt.1 fun b => (h x hx).2 a b ha⟩

theorem rust_small_can_run :
    (9 + 1 < 16 ∧ ∀ n < 9, ∀ k, step^[k] (n + 1) < 64) ∧ (∃ k, 16 ≤ step^[k] 9) ∧
      (∀ n < 9, ∀ k ≤ turns n, (turn 16 64)^[k] (n + 1, []) = (turnBy 16 64 pieces)^[k] (n + 1, [])) ∧
      (∀ n < 9, IsLeast {k | ((turn 16 64)^[k] (n + 1, [])).1 ≤ 9 ∧
        rustTable 9 16 64 pieces turns n ((turn 16 64)^[k] (n + 1, [])).1 ≠ 0} (turns n)) ∧
      ∀ n < 9, rustTable 9 16 64 pieces turns (n + 1) =
        write 9 (rustTable 9 16 64 pieces turns n)
          (rustTable 9 16 64 pieces turns n ((turn 16 64)^[turns n] (n + 1, [])).1)
          ((turn 16 64)^[turns n] (n + 1, [])).2 := by
  have h : ∀ n < 9, ∀ i < turns n, (((turnBy 16 64 pieces)^[i] (n + 1, [])).1 % 2 = 0 ∨
      3 * ((turnBy 16 64 pieces)^[i] (n + 1, [])).1 + 1 < 16) ∨
        ((turnBy 16 64 pieces)^[i] (n + 1, [])).1 ∈ [5, 7, 9, 11, 13] := by decide +kernel
  refine ⟨⟨by omega, stays 9 64 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 20, 22, 26, 28, 34, 40, 52]
    (by decide) (by decide)⟩, ⟨1, by decide⟩, rust_run 9 16 64 pieces turns (fun n hn i hi => ?_) ?_⟩
  · exact (h n hn i hi).imp id (pieces_is _)
  · decide +kernel

theorem rust_small_numbers :
    loop (returned 9 16 64 pieces turns) 9 = (holders.zip records).take 6 ∧
      ∀ m < 9, rustTable 9 16 64 pieces turns 9 (m + 1) = steps.getD (m + 1) 0 + 1 := by
  decide +kernel

theorem rust_small_applied (h : type_of% @Collatz.rust_records) :
    (∀ m < 9, IsLeast {k | step^[k] (m + 1) = 1} (steps.getD (m + 1) 0)) ∧
      ∀ x ∈ (holders.zip records).take 6, IsLeast {i | step^[i] x.1 = 1} x.2 ∧
        ∀ m, 1 ≤ m → m < x.1 → ∃ j < x.2, IsLeast {i | step^[i] m = 1} j := by
  obtain ⟨⟨hU, hV⟩, -, same, hq, hD⟩ := rust_small_can_run
  obtain ⟨a, -, -, b⟩ := rust_says h 9 16 64 pieces turns hU hV same hq hD
  rw [rust_small_numbers.1] at b
  refine ⟨fun m hm => ?_, fun x hx => ((b x.1 x.2).1 hx).2.2⟩
  have c := a (m + 1) hm
  rw [rust_small_numbers.2 m hm] at c
  exact c (Nat.succ_ne_zero _)

#print axioms table_unfold
#print axioms finishes_unfold
#print axioms records_unfold
#print axioms rust_records_unfold
#print axioms records_to_1000_unfold
#print axioms count_is
#print axioms steps_published
#print axioms home
#print axioms table_can_run
#print axioms table_numbers
#print axioms table_applied
#print axioms circle_published
#print axioms never_home
#print axioms table_part_can_run
#print axioms table_part_applied
#print axioms keeps_one
#print axioms records_can_run
#print axioms finishes_applied
#print axioms finishes_back_applied
#print axioms records_numbers
#print axioms records_applied
#print axioms records_to_1000_numbers
#print axioms loop_is
#print axioms records_to_1000_applied
#print axioms turn_is
#print axioms rust_run
#print axioms rust_says
#print axioms stays
#print axioms rust_can_run
#print axioms rust_numbers
#print axioms rust_applied
#print axioms pieces_is
#print axioms rust_small_can_run
#print axioms rust_small_numbers
#print axioms rust_small_applied
