import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Basic

/-- HEADLINE. The loop of the Python program, for every digit limit `d`, with whole numbers of any
size; Rust's loop too up to 19 digits, by `Sq.words`. The state is the next root `k`, the pairs
written so far, and the count. It starts at `k = 1`. A round writes `(k * k, k)`, adds 1 to `k` and
1 to the count, as long as `k * k < 10 ^ d`.

The loop stops: there is a first round `T` at which the test fails. Then the pairs written are
exactly the pairs `(m, r)` with `m` above 0, `r * r = m` and at most `d` decimal digits in `m`. They
stand in increasing order, so none is there twice, and the count is the number of pairs. -/
theorem Sq.run (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t) :
    ∃ T, (∀ t < T, (s t).1 * (s t).1 < 10 ^ d) ∧ ¬ (s T).1 * (s T).1 < 10 ^ d ∧
      (∀ m r, (m, r) ∈ (s T).2.1 ↔ 0 < m ∧ r * r = m ∧ (Nat.digits 10 m).length ≤ d) ∧
      (s T).2.1.Pairwise (fun p q => p.1 < q.1) ∧ (s T).2.2 = (s T).2.1.length :=
  sorry

/-- HEADLINE. Where the list ends, for an even digit limit `2 * m`. At every round at which the
loop has stopped, the count is `10 ^ m - 1`, the first pair is `(1, 1)`, and the last pair is the
square of `10 ^ m - 1` with its root. This is Python's loop; Rust's too up to 19 digits, by
`Sq.words`. For ten digits, the only size that the command line of the programs allows, the
count is 99999 and the last pair is `(9999800001, 99999)`. -/
theorem Sq.last_line (m : ℕ) (hm : 0 < m) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ)
    (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ (2 * m) then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) (ht : ¬ (s t).1 * (s t).1 < 10 ^ (2 * m)) :
    (s t).2.2 = 10 ^ m - 1 ∧ (s t).2.1.head? = some (1, 1) ∧
      (s t).2.1.getLast? = some ((10 ^ m - 1) ^ 2, 10 ^ m - 1) :=
  sorry

/-- HEADLINE. Four wheels give the third powers by adding alone. They start at 6, 6, 1 and 0. A turn
adds the third wheel to the fourth, then the second to the third, then the first to the second.
After `n` turns the fourth wheel shows `n ^ 3`; the third shows the gap to the next cube, and the
second the gap between that gap and the one after it. -/
theorem Sq.third_powers (w : ℕ → ℕ × ℕ × ℕ × ℕ) (w0 : w 0 = (6, 6, 1, 0))
    (hw : ∀ n, w (n + 1) = ((w n).1, (w n).2.1 + (w n).1, (w n).2.2.1 + (w n).2.1,
      (w n).2.2.2 + (w n).2.2.1)) (n : ℕ) :
    (w n).2.2.2 = n ^ 3 ∧ (w n).2.2.1 = (n + 1) ^ 3 - n ^ 3 ∧
      (w n).2.1 = ((n + 2) ^ 3 - (n + 1) ^ 3) - ((n + 1) ^ 3 - n ^ 3) ∧ (w n).1 = 6 :=
  sorry

/-- HEADLINE. The three ways of the lesson write the same list, for every digit limit `d`. The
first multiplies (`s`, as in `Sq.run`, at any round at which the loop has stopped); this is Python's
loop, and Rust's too up to 19 digits, by `Sq.words`. Babbage's wheels (`w`) only add: the list is
what the third wheel shows after turn 1, 2, 3 and so on, each with the number of the turn, up to the
last root. The third way asks every number from 1 to `10 ^ d - 1` whether it is a square. -/
theorem Sq.three_ways (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (w : ℕ → ℕ × ℕ × ℕ) (w0 : w 0 = (2, 1, 0))
    (hw : ∀ n, w (n + 1) = ((w n).1, (w n).2.1 + (w n).1, (w n).2.2 + (w n).2.1))
    (t : ℕ) (ht : ¬ (s t).1 * (s t).1 < 10 ^ d) :
    (s t).2.1 = (List.range' 1 (Nat.sqrt (10 ^ d - 1))).map (fun n => ((w n).2.2, n)) ∧
      (s t).2.1 = ((List.range' 1 (10 ^ d - 1)).filter (fun m => Nat.sqrt m * Nat.sqrt m = m)).map
        (fun m => (m, Nat.sqrt m)) :=
  sorry

/-- HEADLINE. The Rust program's loop with its 64-bit words. The limit is `10 ^ d` modulo `2 ^ 64`,
as `pow` gives it in a release build (a build with overflow checks gives the same up to 19 digits).
A round runs when `k * k` fits in a word (`checked_mul`) and is
below the limit, and `k` and the count wrap around at `2 ^ 64`. For every digit limit up to 19 this
run is, round by round, the run of `Sq.run` with whole numbers of any size: nothing is lost. -/
theorem Sq.words (d : ℕ) (hd : d ≤ 19) (s u : ℕ → ℕ × List (ℕ × ℕ) × ℕ)
    (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (u0 : u 0 = (1, [], 0))
    (hu : ∀ t, u (t + 1) =
      if (u t).1 * (u t).1 < 2 ^ 64 ∧ (u t).1 * (u t).1 < 10 ^ d % 2 ^ 64 then
        (((u t).1 + 1) % 2 ^ 64, (u t).2.1 ++ [((u t).1 * (u t).1, (u t).1)],
          ((u t).2.2 + 1) % 2 ^ 64) else u t) (t : ℕ) :
    u t = s t :=
  sorry

/-- HEADLINE. The file of the Python program at ten digits, the limit that the input N = 1 stands
for. `x` is the text that is made by writing the line `square | root` for each pair, one after the
other. At every round at which the loop has stopped, the count is 99999. The characters of `x` are,
for each root `k` from 1 to 99999 in order, the decimal digits of `k * k` with the highest first, a
space, a bar, a space, the decimal digits of `k`, and the end of the line. And `x` is 1842635 bytes
long. -/
theorem Sq.the_file (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ 10 then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) (ht : ¬ (s t).1 * (s t).1 < 10 ^ 10) (x : String)
    (hx : x = (s t).2.1.foldl
      (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "") :
    (s t).2.2 = 99999 ∧
      x.toList = (List.range' 1 99999).flatMap (fun k =>
        (Nat.digits 10 (k * k)).reverse.map Nat.digitChar ++ [' ', '|', ' '] ++
          (Nat.digits 10 k).reverse.map Nat.digitChar ++ ['\n']) ∧
      x.utf8ByteSize = 1842635 :=
  sorry

/-- HEADLINE. The file of the Rust program at ten digits, the limit that the input N = 1 stands for.
The loop is the one of `Sq.words`, with 64-bit words, and it has stopped when its own test fails:
when `k * k` does not fit in a word or is not below the limit. The count, the characters and the
length are those of `Sq.the_file`. -/
theorem Sq.the_file_rust (u : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (u0 : u 0 = (1, [], 0))
    (hu : ∀ t, u (t + 1) =
      if (u t).1 * (u t).1 < 2 ^ 64 ∧ (u t).1 * (u t).1 < 10 ^ 10 % 2 ^ 64 then
        (((u t).1 + 1) % 2 ^ 64, (u t).2.1 ++ [((u t).1 * (u t).1, (u t).1)],
          ((u t).2.2 + 1) % 2 ^ 64) else u t)
    (t : ℕ) (ht : ¬ ((u t).1 * (u t).1 < 2 ^ 64 ∧ (u t).1 * (u t).1 < 10 ^ 10 % 2 ^ 64))
    (x : String) (hx : x = (u t).2.1.foldl
      (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "") :
    (u t).2.2 = 99999 ∧
      x.toList = (List.range' 1 99999).flatMap (fun k =>
        (Nat.digits 10 (k * k)).reverse.map Nat.digitChar ++ [' ', '|', ' '] ++
          (Nat.digits 10 k).reverse.map Nat.digitChar ++ ['\n']) ∧
      x.utf8ByteSize = 1842635 :=
  sorry
