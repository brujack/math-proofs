import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Bounds.Basic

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
