module

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Bounds.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# The Collatz programs

An even number is halved, an odd one is multiplied by 3 and 1 is added. The programs of the `collatz`
project send every number up to a limit on its walk, count the steps down to 1 with a list of the lengths
that are known already, and keep the record holders. Nobody knows whether every number comes down to 1.
Nothing here assumes it: where it matters, it is a condition that can be seen.

`T` is one step, and `T^[k] n` is the number after `k` steps from `n`. "The length of the walk of `n` is `k`"
is written `IsLeast {k | T^[k] n = 1} k`: the first time that the walk is at 1 is after `k` steps.
-/

public section

/-- A walk that starts above 0 stays above 0. -/
theorem Collatz.stays_positive (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (n : ℕ) (hn : 0 < n) (k : ℕ) : 0 < T^[k] n :=
  sorry

/-- After `3 * n + 1` a halving follows. -/
theorem Collatz.halving_follows (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (n : ℕ) (hn : n % 2 = 1) : T (T n) = (3 * n + 1) / 2 :=
  sorry

/-- From 1 the walk goes round in a circle: 1, 4, 2, 1. -/
theorem Collatz.circle (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    T 1 = 4 ∧ T 4 = 2 ∧ T 2 = 1 :=
  sorry

/-- The number 1 has length 0. -/
theorem Collatz.length_one (T : ℕ → ℕ) : IsLeast {k | T^[k] 1 = 1} 0 :=
  sorry

/-- The rule of the lesson: a number other than 1 has one step more than the number that follows it. -/
theorem Collatz.length_next (T : ℕ → ℕ) (n l : ℕ) (hn : n ≠ 1) :
    IsLeast {k | T^[k] n = 1} (l + 1) ↔ IsLeast {k | T^[k] (T n) = 1} l :=
  sorry

/-- The back-fill rule of the lesson. The walk of `n` meets a number of length `l` after `p` steps, and was
not at 1 before. Then the number after `j` steps has length `l + (p - j)`. -/
theorem Collatz.back_fill (T : ℕ → ℕ) (n p l : ℕ) (h : ∀ j < p, T^[j] n ≠ 1)
    (hl : IsLeast {k | T^[k] (T^[p] n) = 1} l) (j : ℕ) (hj : j ≤ p) :
    IsLeast {k | T^[k] (T^[j] n) = 1} (l + (p - j)) :=
  sorry

/-- `Collatz.back_fill` needs that the walk was not at 1 before. From 1 the walk is at 1 again after 3 steps,
and that number has length 0. But the rule would give the number after 0 steps, 1 itself, the length 3. -/
theorem Collatz.back_fill_past_one (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    IsLeast {k | T^[k] (T^[3] 1) = 1} 0 ∧ ¬ IsLeast {k | T^[k] (T^[0] 1) = 1} (0 + (3 - 0)) :=
  sorry

/-- What the writing loop leaves in the list; it is the same in both programs. `c` is the list before, `b` the
entry of the number where the walk stopped, and `P` the numbers passed on the way. The loop goes through `P`
from the end and writes `b + 1`, `b + 2` and so on, but nothing for a number above `N`. Afterwards each entry
is the old one, or it belongs to a number in `P` and counts from there to the end. -/
theorem Collatz.fill_entry (N : ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (c : ℕ → ℕ) (b : ℕ) (P : List ℕ) (m : ℕ) :
    B c b P m = c m ∨ ∃ j < P.length, P[j]? = some m ∧ m ≤ N ∧ B c b P m = b + (P.length - j) :=
  sorry

/-- The writing loop never empties an entry. An entry 0 means "not known yet". -/
theorem Collatz.fill_keeps (N : ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (c : ℕ → ℕ) (b : ℕ) (P : List ℕ) (m : ℕ) (hm : c m ≠ 0) : B c b P m ≠ 0 :=
  sorry

/-- The number where the walk set out gets its entry last: the entry of the stop and one for each number
passed. -/
theorem Collatz.fill_first (N : ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (c : ℕ → ℕ) (b n : ℕ) (P : List ℕ) (hn : n ≤ N) : B c b (n :: P) n = b + (P.length + 1) :=
  sorry

/-- One turn of the scan keeps the list right. If 1 has an entry, every entry that is not 0 is one more than
the length of its number, and the walk of `n` goes on for `p` steps until it meets an entry that is not 0,
then every entry is still right after the writing loop. -/
theorem Collatz.turn (N : ℕ) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (c : ℕ → ℕ) (n p : ℕ) (hN : 1 ≤ N) (h1 : c 1 ≠ 0)
    (hc : ∀ m ≤ N, c m ≠ 0 → IsLeast {k | T^[k] m = 1} (c m - 1))
    (hp : IsLeast {k | T^[k] n ≤ N ∧ c (T^[k] n) ≠ 0} p) :
    ∀ m ≤ N, B c (c (T^[p] n)) ((List.range p).map fun k => T^[k] n) m ≠ 0 →
      IsLeast {k | T^[k] m = 1} (B c (c (T^[p] n)) ((List.range p).map fun k => T^[k] n) m - 1) :=
  sorry

/-- `Collatz.turn` needs that 1 has an entry. With `N = 4` and a list where only 2 has one, and a right one,
the walk of 1 goes on to 4 and 2, and the writing loop gives 1 the entry 4. But 1 has not the length 3. -/
theorem Collatz.turn_without_one : ∃ (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (c : ℕ → ℕ),
    (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) ∧
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 4 then Function.update c x.1 (b + x.2 + 1) else c) c) ∧
      (∀ m ≤ 4, c m ≠ 0 → IsLeast {k | T^[k] m = 1} (c m - 1)) ∧
      IsLeast {k | T^[k] 1 ≤ 4 ∧ c (T^[k] 1) ≠ 0} 2 ∧
      B c (c (T^[2] 1)) ((List.range 2).map fun k => T^[k] 1) 1 = 4 ∧ ¬ IsLeast {k | T^[k] 1 = 1} 3 :=
  sorry

/-- The list is right after every turn, in the Python program, whose numbers have no largest. The list has
places for the numbers up to `N`, and `M` of them had their turn so far. `C n` is the list after the numbers 1
to `n` had their turn. At first only 1 has an entry. On its turn a number walks until it meets a number up to
`N` with an entry, after `p n` steps, and the writing loop `B` fills in the way. Then an entry that is not 0
is one more than the true length, every number that had its turn has an entry, and the new entry of `n + 1` is
the one where it stopped plus the steps it walked.

`hp` says that each of these `M` walks meets an entry. Nobody knows whether it does for every number. Nothing
is asked of the turns after `M`, so a run that is not over, or that never ends, is covered as far as it came.
`T` may be any step. -/
theorem Collatz.table (N M : ℕ) (hM : M ≤ N) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (h₀ : ∀ m, C 0 m = if m = 1 then 1 else 0)
    (hp : ∀ n < M, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n))
    (hC : ∀ n < M, C (n + 1) =
      B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) :
    (∀ n ≤ M, ∀ m ≤ N, C n m ≠ 0 → IsLeast {k | T^[k] m = 1} (C n m - 1)) ∧
      (∀ n ≤ M, ∀ m, 1 ≤ m → m ≤ n → C n m ≠ 0) ∧
      ∀ n < M, C (n + 1) (n + 1) = C n (T^[p n] (n + 1)) + p n :=
  sorry

/-- `Collatz.table` needs `hp`. With `N = 2` and every walk broken off at once, 2 never
gets an entry. `Collatz.records` needs it too: the record loop then leaves out 2. -/
theorem Collatz.table_broken_off : ∃ (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ), (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) ∧
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 2 then Function.update c x.1 (b + x.2 + 1) else c) c) ∧
      (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < 2, C (n + 1) =
        B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) ∧
      C 2 2 = 0 ∧ ((List.range 2).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
        if s.1 < ((C (n + 1) (n + 1) - 1 : ℕ) : ℤ) then
          (((C (n + 1) (n + 1) - 1 : ℕ) : ℤ), s.2 ++ [(n + 1, C (n + 1) (n + 1) - 1)]) else s) (-1, [])).2 =
        [(1, 0)] :=
  sorry

/-- `Collatz.table` needs `M ≤ N`. With `N = 1`, a list with a place for 1 alone, and two turns, the other
conditions hold, and 2, which had its turn, has no entry. -/
theorem Collatz.table_too_short : ∃ (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ), (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) ∧
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 1 then Function.update c x.1 (b + x.2 + 1) else c) c) ∧
      (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < 2, IsLeast {k | T^[k] (n + 1) ≤ 1 ∧ C n (T^[k] (n + 1)) ≠ 0} (p n)) ∧
      (∀ n < 2, C (n + 1) =
        B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) ∧
      C 2 2 = 0 :=
  sorry

/-- A walk of the Python program is over, at the latest, when it falls below the number where it set out. -/
theorem Collatz.stops_early (N : ℕ) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (h₀ : ∀ m, C 0 m = if m = 1 then 1 else 0)
    (hp : ∀ n < N, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n))
    (hC : ∀ n < N, C (n + 1) =
      B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1)))
    (n : ℕ) (hn : n < N) (k : ℕ) (hk : T^[k] (n + 1) < n + 1) : p n ≤ k :=
  sorry

/-- There is a finished run of the Python program over 1 to `N` exactly when every one of these numbers comes
down to 1. `T` may be any step. -/
theorem Collatz.finishes (N : ℕ) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c) :
    (∃ (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ), (∀ m, C 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < N, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n)) ∧
      ∀ n < N, C (n + 1) =
        B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) ↔
      ∀ n, 1 ≤ n → n ≤ N → ∃ k, T^[k] n = 1 :=
  sorry

/-- The record test for any lengths `l`, as the Rust program has it. The loop keeps the largest length so far,
which is -1 at the start, and writes down a number when its length is larger. This gives, in increasing order,
the numbers that are longer than every smaller one. -/
theorem Collatz.record_loop (l : ℕ → ℕ) (N : ℕ) (R : List (ℕ × ℕ))
    (hR : R = ((List.range N).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (l (n + 1) : ℤ) then ((l (n + 1) : ℤ), s.2 ++ [(n + 1, l (n + 1))]) else s) (-1, [])).2) :
    R.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ n k, (n, k) ∈ R ↔ 1 ≤ n ∧ n ≤ N ∧ k = l n ∧ ∀ m, 1 ≤ m → m < n → l m < l n :=
  sorry

/-- The result of the Python program, but for the first largest length, which is -1 here as in Rust and minus
infinity in Python. When the run over 1 to `N` has come to an end, the result `R` holds, in
increasing order, exactly the record holders: the numbers up to `N`, each with its true length, that walk
longer than every smaller number. `T` may be any step. -/
theorem Collatz.records (N : ℕ) (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    (R : List (ℕ × ℕ))
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (h₀ : ∀ m, C 0 m = if m = 1 then 1 else 0)
    (hp : ∀ n < N, IsLeast {k | T^[k] (n + 1) ≤ N ∧ C n (T^[k] (n + 1)) ≠ 0} (p n))
    (hC : ∀ n < N, C (n + 1) =
      B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1)))
    (hR : R = ((List.range N).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < ((C (n + 1) (n + 1) - 1 : ℕ) : ℤ) then
        (((C (n + 1) (n + 1) - 1 : ℕ) : ℤ), s.2 ++ [(n + 1, C (n + 1) (n + 1) - 1)]) else s) (-1, [])).2) :
    R.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ n k, (n, k) ∈ R ↔ 1 ≤ n ∧ n ≤ N ∧ IsLeast {i | T^[i] n = 1} k ∧
        ∀ m, 1 ≤ m → m < n → ∃ j < k, IsLeast {i | T^[i] m = 1} j :=
  sorry

/-- When no number before the walk comes to 1 is above `M`, and `M` is at least 4, none is above `M` after. -/
theorem Collatz.highest (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (n l M : ℕ) (hM : 4 ≤ M) (hl : T^[l] n = 1) (h : ∀ k < l, T^[k] n ≤ M) (k : ℕ) : T^[k] n ≤ M :=
  sorry

/-- `Collatz.highest` needs `4 ≤ M`: 1 is at 1 at once, and one step later it stands above 3. -/
theorem Collatz.highest_from_one (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    T^[0] 1 = 1 ∧ (∀ k < 0, T^[k] 1 ≤ 3) ∧ ¬ T^[1] 1 ≤ 3 :=
  sorry

/-- The writing loop leaves the same list for two paths that differ only in numbers of at least `U - 1`, if
`N + 1 < U`: such numbers have no place in the list. -/
theorem Collatz.fill_same (N U : ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (hU : N + 1 < U) (c : ℕ → ℕ) (b : ℕ) (P Q : List ℕ)
    (h : P.map (min (U - 1)) = Q.map (min (U - 1))) : B c b P = B c b Q :=
  sorry

/-- The wide piece of a Rust walk. Let `3 * x + 1` be too large for a word below `U`, and let the plain walk
of `x` be back below `U` after `p` steps, with every number on the way below `V`. Then the wide walk ends
within these `p` steps, at a number of the plain walk, and every number that it passed was at least `U`. The
letters are those of `Collatz.overflow`. -/
theorem Collatz.overflow_wide (U V : ℕ) (T W A : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U}) (p x : ℕ) (hx : x % 2 = 1)
    (hsm : U ≤ 3 * x + 1) (hpos : 0 < p) (hlt : T^[p] x < U) (hV : ∀ k ≤ p, T^[k] x < V) :
    A x + 1 ≤ p ∧ W^[A x] (3 * x + 1) = T^[A x + 1] x ∧ ∀ a < A x, U ≤ T^[a + 1] x :=
  sorry

/-- The walk of the Rust program, from any number `x` and with any path `P` so far. If `N + 1` is below
`U` and no number on the way reaches `V`, it comes to the same number as the plain walk, and its path differs
from the plain one only in numbers of at least `U - 1`. The letters are those of `Collatz.overflow`. -/
theorem Collatz.overflow_walk (N U V : ℕ) (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U})
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (hU : N + 1 < U) (c : ℕ → ℕ) (p x : ℕ) (P : List ℕ)
    (hp : IsLeast {k | T^[k] x ≤ N ∧ c (T^[k] x) ≠ 0} p) (hV : ∀ k ≤ p, T^[k] x < V) :
    ∃ q, IsLeast {k | (S^[k] (x, P)).1 ≤ N ∧ c (S^[k] (x, P)).1 ≠ 0} q ∧
      (S^[q] (x, P)).1 = T^[p] x ∧
      (S^[q] (x, P)).2.map (min (U - 1)) =
        (P ++ (List.range p).map fun k => T^[k] x).map (min (U - 1)) :=
  sorry

/-- One walk of the Rust program. It counts in machine words: numbers below `U`, which is 2 ^ 64. One turn of
its loop is `S`. It holds the number at hand and the path so far. When `3 * x + 1` does not fit, it goes on in
words below `V`, which is 2 ^ 128, with the step `W`, until after `A x` such steps, one at least, the number
fits again. (If it never did, `A x` would be 0.) It does not look into the list on that piece of the way. It
puts the placeholder `U - 1` into the path for each, so that the count is right.

If `N + 1` is below `U` and no number on the way reaches `V`, this does no harm. For any list `c`, when the
plain walk stops after `p` steps, the Rust walk stops too, at the same number, with a path of the same length,
and the writing loop leaves the same list. -/
theorem Collatz.overflow (N U V : ℕ) (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U})
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (hU : N + 1 < U) (c : ℕ → ℕ) (n p : ℕ)
    (hp : IsLeast {k | T^[k] n ≤ N ∧ c (T^[k] n) ≠ 0} p) (hV : ∀ k ≤ p, T^[k] n < V) :
    ∃ q, IsLeast {k | (S^[k] (n, [])).1 ≤ N ∧ c (S^[k] (n, [])).1 ≠ 0} q ∧
      (S^[q] (n, [])).1 = T^[p] n ∧ (S^[q] (n, [])).2.length = p ∧
      ∀ b, B c b (S^[q] (n, [])).2 = B c b ((List.range p).map fun k => T^[k] n) :=
  sorry

/-- The Rust walk never leaves the walk. When the walk of `x` stays below `V`, every number that the Rust
program holds after a turn of its loop is a number of the walk of `x`. This is so for any number of wide
steps `A`. The letters are those of `Collatz.overflow`. -/
theorem Collatz.overflow_on_walk (U V : ℕ) (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (x : ℕ) (P : List ℕ) (hV : ∀ k, T^[k] x < V) (q : ℕ) : ∃ k, (S^[q] (x, P)).1 = T^[k] x :=
  sorry

/-- A run of the Rust program is a run of the plain one. The list has places for the numbers up to `N`, and
`M` of them had their turn. `D n` is the list after the numbers 1 to `n`, and `q n` counts the turns of the
loop for `n + 1`. When `N + 1` is below `U` and all these walks stay below `V`, the same lists come from the
plain walks, and the number that the Rust program works out, the entry where it stopped plus the length of its
path, is the new entry of `n + 1`. -/
theorem Collatz.rust_run (N M U V : ℕ) (hM : M ≤ N) (T W A : ℕ → ℕ)
    (S : ℕ × List ℕ → ℕ × List ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ) (q : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U})
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (hU : N + 1 < U) (hV : ∀ n < M, ∀ k, T^[k] (n + 1) < V)
    (h₀ : ∀ m, D 0 m = if m = 1 then 1 else 0)
    (hq : ∀ n < M, IsLeast {k | (S^[k] (n + 1, [])).1 ≤ N ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} (q n))
    (hD : ∀ n < M, D (n + 1) =
      B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2) :
    ∃ p : ℕ → ℕ, (∀ n < M, IsLeast {k | T^[k] (n + 1) ≤ N ∧ D n (T^[k] (n + 1)) ≠ 0} (p n)) ∧
      (∀ n < M, D (n + 1) =
        B (D n) (D n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1))) ∧
      ∀ n < M, D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length = D (n + 1) (n + 1) :=
  sorry

/-- The list and the result of the Rust program. It counts in words below `U`, which is 2 ^ 64, and above them
in wide words below `V`, which is 2 ^ 128. `S` is one turn of its loop, `D n` its list after the numbers 1 to
`n`, and `q n` the turns for `n + 1`. The record test takes the length that the walk returns: the entry where
it stopped plus the length of the path, less 1.

Let `N + 1` be below `U`, let all the walks stay below `V`, and let the run have come to an end. Then the list
was right after every turn: an entry that is not 0 is one more than the true length, and every number that had
its turn has an entry. And the result `R` holds, in increasing order, exactly the record holders up to `N`,
each with its true length. -/
theorem Collatz.rust_records (N U V : ℕ) (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ) (q : ℕ → ℕ) (R : List (ℕ × ℕ))
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U})
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (hU : N + 1 < U) (hV : ∀ n < N, ∀ k, T^[k] (n + 1) < V)
    (h₀ : ∀ m, D 0 m = if m = 1 then 1 else 0)
    (hq : ∀ n < N, IsLeast {k | (S^[k] (n + 1, [])).1 ≤ N ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} (q n))
    (hD : ∀ n < N, D (n + 1) =
      B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2)
    (hR : R = ((List.range N).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < ((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ) then
        (((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ),
          s.2 ++ [(n + 1, D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1)])
      else s) (-1, [])).2) :
    (∀ n ≤ N, ∀ m ≤ N, D n m ≠ 0 → IsLeast {k | T^[k] m = 1} (D n m - 1)) ∧
      (∀ n ≤ N, ∀ m, 1 ≤ m → m ≤ n → D n m ≠ 0) ∧
      R.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ n k, (n, k) ∈ R ↔ 1 ≤ n ∧ n ≤ N ∧ IsLeast {i | T^[i] n = 1} k ∧
        ∀ m, 1 ≤ m → m < n → ∃ j < k, IsLeast {i | T^[i] m = 1} j :=
  sorry

/-- The Rust program, too, finishes the numbers 1 to `N` exactly when every one of them comes down to 1, if
`N + 1` is below `U` and their walks stay below `V`. -/
theorem Collatz.rust_finishes (N U V : ℕ) (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hW : ∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % V)
    (hA : ∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < U})
    (hS : ∀ s, S s =
      if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
      else if 3 * s.1 + 1 < U then (3 * s.1 + 1, s.2 ++ [s.1])
      else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (U - 1)))
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ N then Function.update c x.1 (b + x.2 + 1) else c) c)
    (hU : N + 1 < U) (hV : ∀ n < N, ∀ k, T^[k] (n + 1) < V) :
    (∃ (D : ℕ → ℕ → ℕ) (q : ℕ → ℕ), (∀ m, D 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < N, IsLeast {k | (S^[k] (n + 1, [])).1 ≤ N ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} (q n)) ∧
      ∀ n < N, D (n + 1) = B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2) ↔
      ∀ n, 1 ≤ n → n ≤ N → ∃ k, T^[k] n = 1 :=
  sorry

/-- The conditions of `Collatz.rust_records` can hold together, also when walks leave the small words: up to 9
all walks end and stay below 64, and 9 + 1 is below 16, but the walk of 9 does not stay below 16. -/
theorem Collatz.rust_met (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    (∀ n, 1 ≤ n → n ≤ 9 → ∃ k, T^[k] n = 1) ∧ 9 + 1 < 16 ∧ (∀ n < 9, ∀ k, T^[k] (n + 1) < 64) ∧
      ∃ k, 16 ≤ T^[k] 9 :=
  sorry

/-- `Collatz.rust_records` needs that the walks stay below `V`. With `N = 3`, words below 5 and wide words
below 12, the walk of 3 comes to 16, which is read as 4. The run ends, and its result gives 3 the length 5.
That is not its length. -/
theorem Collatz.rust_too_narrow : ∃ (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ) (q : ℕ → ℕ),
    (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) ∧
      (∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % 12) ∧
      (∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < 5}) ∧
      (∀ s, S s =
        if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
        else if 3 * s.1 + 1 < 5 then (3 * s.1 + 1, s.2 ++ [s.1])
        else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (5 - 1))) ∧
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 3 then Function.update c x.1 (b + x.2 + 1) else c) c) ∧
      (∀ m, D 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < 3, IsLeast {k | (S^[k] (n + 1, [])).1 ≤ 3 ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} (q n)) ∧
      (∀ n < 3, D (n + 1) = B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2) ∧
      ((List.range 3).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
        if s.1 < ((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ) then
          (((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ),
            s.2 ++ [(n + 1, D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1)])
        else s) (-1, [])).2 = [(1, 0), (2, 1), (3, 5)] ∧
      ¬ IsLeast {k | T^[k] 3 = 1} 5 :=
  sorry

/-- `Collatz.rust_records` needs `N + 1 < U`. With `N = 6` and words below 7 the placeholder is 6, a number
that has a place in the list. The walk of 3 passes 10, 16 and 8, and the writing loop puts an entry at 6 for
them. The run ends, and its result leaves out 6, though the length of 6 is 8 and no length in the result is
above 7. -/
theorem Collatz.rust_list_too_long : ∃ (T W A : ℕ → ℕ) (S : ℕ × List ℕ → ℕ × List ℕ)
    (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ) (q : ℕ → ℕ),
    (∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) ∧
      (∀ x, W x = if x % 2 = 0 then x / 2 else (3 * x + 1) % 64) ∧
      (∀ x, A x = sInf {a | 0 < a ∧ W^[a] (3 * x + 1) < 7}) ∧
      (∀ s, S s =
        if s.1 % 2 = 0 then (s.1 / 2, s.2 ++ [s.1])
        else if 3 * s.1 + 1 < 7 then (3 * s.1 + 1, s.2 ++ [s.1])
        else (W^[A s.1] (3 * s.1 + 1), s.2 ++ [s.1] ++ List.replicate (A s.1) (7 - 1))) ∧
      (∀ c b P, B c b P = P.reverse.zipIdx.foldl
        (fun c x => if x.1 ≤ 6 then Function.update c x.1 (b + x.2 + 1) else c) c) ∧
      (∀ n < 6, ∀ k, T^[k] (n + 1) < 64) ∧
      (∀ m, D 0 m = if m = 1 then 1 else 0) ∧
      (∀ n < 6, IsLeast {k | (S^[k] (n + 1, [])).1 ≤ 6 ∧ D n (S^[k] (n + 1, [])).1 ≠ 0} (q n)) ∧
      (∀ n < 6, D (n + 1) = B (D n) (D n (S^[q n] (n + 1, [])).1) (S^[q n] (n + 1, [])).2) ∧
      ((List.range 6).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
        if s.1 < ((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ) then
          (((D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1 : ℕ) : ℤ),
            s.2 ++ [(n + 1, D n (S^[q n] (n + 1, [])).1 + (S^[q n] (n + 1, [])).2.length - 1)])
        else s) (-1, [])).2 = [(1, 0), (2, 1), (3, 7)] ∧
      IsLeast {k | T^[k] 6 = 1} 8 :=
  sorry

/-- Counting by hand, with a bound on the patience. `G k x a` walks on from `x` with the count `a`. It gives
the count when it stands at 1, and it gives up after `k` steps. If the count for `n` comes out below `k`, it
is the length of `n`. -/
theorem Collatz.count_on (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) (k n : ℕ) (h : G k n 0 < k) :
    IsLeast {i | T^[i] n = 1} (G k n 0) :=
  sorry

/-- `Collatz.count_on` needs a count below `k`. Without any patience, `k = 0`, the count for 2 is 0, and
that is not its length. -/
theorem Collatz.count_on_gives_up : ∃ (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ), (∀ x a, G 0 x a = a) ∧
    (∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) ∧
      ¬ IsLeast {i | T^[i] 2 = 1} (G 0 2 0) :=
  sorry

/-- There is only one way to count by hand: the two rules of `Collatz.count_on` fix `G`. In this form a
calculation can be left to Lean. -/
theorem Collatz.count_one_way (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    G = fun k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
      (fun _ r x a => if x = 1 then a else r (T x) (a + 1)) k :=
  sorry

/-- The lengths that the README names, among them 111 steps for 27 and 524 steps for 837799, the tie of 18
and 19, and the length of 12327829503 from the tests of the Rust program. -/
theorem Collatz.lengths (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    ∀ x ∈ ([(1, 0), (2, 1), (4, 2), (8, 3), (16, 4), (5, 5), (10, 6), (3, 7), (6, 8), (12, 9), (24, 10),
        (7, 16), (9, 19), (18, 20), (19, 20), (25, 23), (26, 10), (27, 111), (28, 18), (837799, 524),
        (12327829503, 543)] :
          List (ℕ × ℕ)),
      IsLeast {k | T^[k] x.1 = 1} x.2 :=
  sorry

/-- The highest points of three walks. 27 is at 9232 after 77 steps, 837799 climbs to 2974984576, and
12327829503 climbs to 20722398914405051728. None of them ever stands higher. The README has the
first number, and the reference page the last. Of 837799 the README says "almost three thousand million". -/
theorem Collatz.climbs (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    (T^[77] 27 = 9232 ∧ ∀ k, T^[k] 27 ≤ 9232) ∧
      ((∃ k, T^[k] 837799 = 2974984576) ∧ ∀ k, T^[k] 837799 ≤ 2974984576) ∧
      (∃ k, T^[k] 12327829503 = 20722398914405051728) ∧
        ∀ k, T^[k] 12327829503 ≤ 20722398914405051728 :=
  sorry

/-- The conditions of `Collatz.overflow` can hold with the real sizes for one walk that needs the wide words.
The walk of 12327829503 passes 2 ^ 64, stays below 2 ^ 128 all the way, and is at 1 after 543 steps. And 10 ^
12 + 1, for the longest list, is below 2 ^ 64. -/
theorem Collatz.overflow_met (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) :
    (∃ k, 2 ^ 64 ≤ T^[k] 12327829503) ∧ (∀ k, T^[k] 12327829503 < 2 ^ 128) ∧
      IsLeast {k | T^[k] 12327829503 = 1} 543 ∧ 10 ^ 12 + 1 < 2 ^ 64 :=
  sorry

/-- Counting by hand with a patience of 179 steps comes to an end for every number up to 1000. -/
theorem Collatz.counts_end (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    ∀ n < 1000, G 179 (n + 1) 0 < 179 :=
  sorry

/-- Every number up to 1000 comes down to 1. With `Collatz.finishes`, the run of `Collatz.records_to_1000`
exists. -/
theorem Collatz.home_to_1000 (T : ℕ → ℕ) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ 1000) : ∃ k, T^[k] n = 1 :=
  sorry

/-- The record loop over the numbers 1 to 250, with lengths counted by hand: the largest length so far and the
record holders so far. -/
theorem Collatz.loop_to_250 (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    (List.range 250).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (G 179 (n + 1) 0 : ℤ) then
        ((G 179 (n + 1) 0 : ℤ), s.2 ++ [(n + 1, G 179 (n + 1) 0)]) else s)
      (-1, []) =
      (127, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127)]) :=
  sorry

/-- The record loop goes on from 251 to 500. It starts with what it had after 250. -/
theorem Collatz.loop_to_500 (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    ((List.range 250).map fun n => 250 + n).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (G 179 (n + 1) 0 : ℤ) then
        ((G 179 (n + 1) 0 : ℤ), s.2 ++ [(n + 1, G 179 (n + 1) 0)]) else s)
      (127, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127)]) =
      (143, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143)]) :=
  sorry

/-- The record loop goes on from 501 to 750. It starts with what it had after 500. -/
theorem Collatz.loop_to_750 (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    ((List.range 250).map fun n => 500 + n).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (G 179 (n + 1) 0 : ℤ) then
        ((G 179 (n + 1) 0 : ℤ), s.2 ++ [(n + 1, G 179 (n + 1) 0)]) else s)
      (143, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143)]) =
      (170, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143),
        (649, 144), (703, 170)]) :=
  sorry

/-- The record loop goes on from 751 to 1000. It starts with what it had after 750. -/
theorem Collatz.loop_to_1000 (T : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2) (h₀ : ∀ x a, G 0 x a = a)
    (hG : ∀ k x a, G (k + 1) x a = if x = 1 then a else G k (T x) (a + 1)) :
    ((List.range 250).map fun n => 750 + n).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < (G 179 (n + 1) 0 : ℤ) then
        ((G 179 (n + 1) 0 : ℤ), s.2 ++ [(n + 1, G 179 (n + 1) 0)]) else s)
      (170, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143),
        (649, 144), (703, 170)]) =
      (178, [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
        (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143),
        (649, 144), (703, 170), (871, 178)]) :=
  sorry

/-- The result of a finished run of the Python program for `N = 1000`, with the same -1 as in
`Collatz.records`: the 20 pairs that the reference page prints, from 1 with 0 steps to 871 with 178. There is
such a run, by `Collatz.home_to_1000` and `Collatz.finishes`. -/
theorem Collatz.records_to_1000 (T : ℕ → ℕ) (B : (ℕ → ℕ) → ℕ → List ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ) (R : List (ℕ × ℕ)) (hT : ∀ n, T n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (hB : ∀ c b P, B c b P = P.reverse.zipIdx.foldl
      (fun c x => if x.1 ≤ 1000 then Function.update c x.1 (b + x.2 + 1) else c) c)
    (h₀ : ∀ m, C 0 m = if m = 1 then 1 else 0)
    (hp : ∀ n < 1000, IsLeast {k | T^[k] (n + 1) ≤ 1000 ∧ C n (T^[k] (n + 1)) ≠ 0} (p n))
    (hC : ∀ n < 1000, C (n + 1) =
      B (C n) (C n (T^[p n] (n + 1))) ((List.range (p n)).map fun k => T^[k] (n + 1)))
    (hR : R = ((List.range 1000).foldl (fun (s : ℤ × List (ℕ × ℕ)) n =>
      if s.1 < ((C (n + 1) (n + 1) - 1 : ℕ) : ℤ) then
        (((C (n + 1) (n + 1) - 1 : ℕ) : ℤ), s.2 ++ [(n + 1, C (n + 1) (n + 1) - 1)]) else s) (-1, [])).2) :
    R = [(1, 0), (2, 1), (3, 7), (6, 8), (7, 16), (9, 19), (18, 20), (25, 23), (27, 111), (54, 112),
      (73, 115), (97, 118), (129, 121), (171, 124), (231, 127), (313, 130), (327, 143), (649, 144),
      (703, 170), (871, 178)] :=
  sorry

end
