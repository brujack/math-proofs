module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

/-! ## What a digit limit means -/

/-- The text of a whole number above 0 has as many characters as the number has decimal digits. -/
theorem Sq.text_length (m : ℕ) (hm : 0 < m) :
    (toString m).length = (Nat.digits 10 m).length := by
  sorry

/-- The condition `0 < m` of `Sq.text_length` is needed: the text of 0 has one character, and
Mathlib's list of the digits of 0 is empty. -/
theorem Sq.text_length_zero :
    (toString 0).length = 1 ∧ (Nat.digits 10 0).length = 0 := by
  sorry

/-- What the Python docstring says of its stopping test: for a whole number `m` above 0, the
comparison `m < 10 ^ d` gives the same answer as `len(str(m)) <= d`. -/
theorem Sq.digit_test (d m : ℕ) (hm : 0 < m) :
    m < 10 ^ d ↔ (toString m).length ≤ d := by
  sorry

/-- A square `k * k` is below `10 ^ d` exactly when its root `k` is at most the whole-number
square root of `10 ^ d - 1`. -/
theorem Sq.root_below (d k : ℕ) : k * k < 10 ^ d ↔ k ≤ Nat.sqrt (10 ^ d - 1) := by
  sorry

/-- The last root for an even digit limit `2 * m`: the whole-number square root of
`10 ^ (2 * m) - 1` is `10 ^ m - 1`. -/
theorem Sq.even_root (m : ℕ) : Nat.sqrt (10 ^ (2 * m) - 1) = 10 ^ m - 1 := by
  sorry

/-- How to find a whole-number square root: when `a` lies between the square of `b` and the next
square, it is `b`. -/
theorem Sq.root_between (a b : ℕ) (h1 : b * b ≤ a) (h2 : a < (b + 1) * (b + 1)) :
    Nat.sqrt a = b := by
  sorry

/-- The last roots for the digit limits 1, 5, 7 and 10: 3, 316, 3162 and 99999. -/
theorem Sq.small_roots :
    Nat.sqrt (10 ^ 1 - 1) = 3 ∧ Nat.sqrt (10 ^ 5 - 1) = 316 ∧
      Nat.sqrt (10 ^ 7 - 1) = 3162 ∧ Nat.sqrt (10 ^ 10 - 1) = 99999 := by
  sorry

/-! ## The loop -/

/-- Every loop of this file exists, whatever its state is: from any start and any rule for one round
there is a function that gives the state after each round. So the conditions on the loops of both
programs and on the wheels can hold. -/
theorem Sq.loops_exist (α : Type) (a : α) (f : α → α) :
    ∃ s : ℕ → α, s 0 = a ∧ ∀ t, s (t + 1) = f (s t) := by
  sorry

/-- The loop before it stops. After `t` rounds, where `t` is at most the last root, the next root
is `t + 1`, the pairs written are `(1, 1), (4, 2), ..., (t * t, t)` in this order, and the count
is `t`. -/
theorem Sq.during (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) (ht : t ≤ Nat.sqrt (10 ^ d - 1)) :
    s t = (t + 1, (List.range t).map (fun i => ((i + 1) * (i + 1), i + 1)), t) := by
  sorry

/-- The loop after it stops. From round `Nat.sqrt (10 ^ d - 1)` on, the state no longer changes:
the next root, all pairs in order, and the count. -/
theorem Sq.after (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) (ht : Nat.sqrt (10 ^ d - 1) ≤ t) :
    s t = (Nat.sqrt (10 ^ d - 1) + 1, (List.range (Nat.sqrt (10 ^ d - 1))).map
      (fun i => ((i + 1) * (i + 1), i + 1)), Nat.sqrt (10 ^ d - 1)) := by
  sorry

/-- The test `k * k < 10 ^ d` fails at round `t` exactly when `t` is at least the last root,
`Nat.sqrt (10 ^ d - 1)`. So the loop runs that many rounds, and makes one test more. -/
theorem Sq.stops_at (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) : ¬ (s t).1 * (s t).1 < 10 ^ d ↔ Nat.sqrt (10 ^ d - 1) ≤ t := by
  sorry

/-- The list `(1, 1), (4, 2), ..., (n * n, n)` is in increasing order of the squares. -/
theorem Sq.in_order (n : ℕ) :
    ((List.range n).map (fun i => ((i + 1) * (i + 1), i + 1))).Pairwise
      (fun p q => p.1 < q.1) := by
  sorry

/-- What is in the list `(1, 1), (4, 2), ...` up to the last root for the digit limit `d`: the pair
`(m, r)` is there exactly when `m` is above 0, `r * r` is `m`, and `m` has at most `d` digits. -/
theorem Sq.members (d m r : ℕ) :
    (m, r) ∈ (List.range (Nat.sqrt (10 ^ d - 1))).map (fun i => ((i + 1) * (i + 1), i + 1)) ↔
      0 < m ∧ r * r = m ∧ (Nat.digits 10 m).length ≤ d := by
  sorry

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
      (s T).2.1.Pairwise (fun p q => p.1 < q.1) ∧ (s T).2.2 = (s T).2.1.length := by
  sorry

/-- The condition `0 < m` in `Sq.run` is needed: 0 is a square with at most `d` digits in Mathlib's
count, and the loop never writes it at any round. This is Python's loop; Rust's too up to 19 digits,
by `Sq.words`. -/
theorem Sq.zero_left_out (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t) :
    0 * 0 = 0 ∧ (Nat.digits 10 0).length ≤ d ∧ ∀ t, (0, 0) ∉ (s t).2.1 := by
  sorry

/-- The description in `Sq.run` leaves no choice: two lists of pairs with the same members, both in
increasing order of the first number, are the same list. -/
theorem Sq.only_one_list (l l' : List (ℕ × ℕ)) (h : ∀ p, p ∈ l ↔ p ∈ l')
    (hl : l.Pairwise (fun p q => p.1 < q.1)) (hl' : l'.Pairwise (fun p q => p.1 < q.1)) :
    l = l' := by
  sorry

/-- In `Sq.only_one_list` both lists must be in increasing order. The list of the first two squares
and the same list backwards have the same members, the first is in order, and they are not the same.
-/
theorem Sq.order_needed : (∀ p, p ∈ [(1, 1), (4, 2)] ↔ p ∈ [(4, 2), (1, 1)]) ∧
    [(1, 1), (4, 2)].Pairwise (fun p q : ℕ × ℕ => p.1 < q.1) ∧
      [((1 : ℕ), (1 : ℕ)), (4, 2)] ≠ [(4, 2), (1, 1)] := by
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
      (s t).2.1.getLast? = some ((10 ^ m - 1) ^ 2, 10 ^ m - 1) := by
  sorry

/-- The condition `0 < m` in `Sq.last_line` is needed: with no digits allowed there is no first and
no last pair, at any round. -/
theorem Sq.last_line_needs_digits (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ (2 * 0) then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) : (s t).2.1.head? = none ∧ (s t).2.1.getLast? = none := by
  sorry

/-- The condition of `Sq.last_line`, `Sq.three_ways`, `Sq.the_file` and `Sq.the_file_rust` that the
loop has stopped is needed; by `Sq.words` the Rust loop is in the same state. For ten digits, one
round before the end, the test still succeeds, there are 99998 pairs and not 99999, and the last one
is the square of 99998. -/
theorem Sq.one_round_short (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ 10 then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t) :
    (s 99998).1 * (s 99998).1 < 10 ^ 10 ∧ (s 99998).2.2 = 99998 ∧
      (s 99998).2.1.length = 99998 ∧ (s 99998).2.1.getLast? = some (9999600004, 99998) := by
  sorry

/-! ## Squares from adding -/

/-- Babbage's three wheels. They start at 2, 1 and 0. A turn adds the second wheel to the third, and
then the first to the second. After `n` turns they show 2, `2 * n + 1` and `n * n`: two additions
a turn give the squares. -/
theorem Sq.wheels (w : ℕ → ℕ × ℕ × ℕ) (w0 : w 0 = (2, 1, 0))
    (hw : ∀ n, w (n + 1) = ((w n).1, (w n).2.1 + (w n).1, (w n).2.2 + (w n).2.1)) (n : ℕ) :
    w n = (2, 2 * n + 1, n * n) := by
  sorry

/-- HEADLINE. Four wheels give the third powers by adding alone. They start at 6, 6, 1 and 0. A turn
adds the third wheel to the fourth, then the second to the third, then the first to the second.
After `n` turns the fourth wheel shows `n ^ 3`; the third shows the gap to the next cube, and the
second the gap between that gap and the one after it. -/
theorem Sq.third_powers (w : ℕ → ℕ × ℕ × ℕ × ℕ) (w0 : w 0 = (6, 6, 1, 0))
    (hw : ∀ n, w (n + 1) = ((w n).1, (w n).2.1 + (w n).1, (w n).2.2.1 + (w n).2.1,
      (w n).2.2.2 + (w n).2.2.1)) (n : ℕ) :
    (w n).2.2.2 = n ^ 3 ∧ (w n).2.2.1 = (n + 1) ^ 3 - n ^ 3 ∧
      (w n).2.1 = ((n + 2) ^ 3 - (n + 1) ^ 3) - ((n + 1) ^ 3 - n ^ 3) ∧ (w n).1 = 6 := by
  sorry

/-- The slow way, which asks each number from 1 to `10 ^ d - 1` whether it is a square, gives the
list `(1, 1), (4, 2), ...` up to the last root. -/
theorem Sq.asking (d : ℕ) :
    ((List.range' 1 (10 ^ d - 1)).filter (fun m => Nat.sqrt m * Nat.sqrt m = m)).map
        (fun m => (m, Nat.sqrt m)) =
      (List.range (Nat.sqrt (10 ^ d - 1))).map (fun i => ((i + 1) * (i + 1), i + 1)) := by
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
        (fun m => (m, Nat.sqrt m)) := by
  sorry

/-! ## The 64-bit numbers of the Rust program -/

/-- Up to 19 digits the limit `10 ^ d` fits in a 64-bit word. At 20 digits it does not. -/
theorem Sq.word_limit (d : ℕ) : 10 ^ d < 2 ^ 64 ↔ d ≤ 19 := by
  sorry

/-- Up to 19 digits no product of the loop leaves a 64-bit word, the one that ends the loop
included. So for these limits `checked_mul` in the Rust program never fails. -/
theorem Sq.products_fit (d : ℕ) (hd : d ≤ 19) (k : ℕ) (hk : k ≤ Nat.sqrt (10 ^ d - 1) + 1) :
    k * k < 2 ^ 64 := by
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
    u t = s t := by
  sorry

/-- The condition `d ≤ 19` in `Sq.words` is needed. With 20 digits the limit of the Rust loop wraps
around to 7766279631452241920 in a release build. The square of 9999999999 has 20 digits. The loop
with whole numbers of any size (`s`) writes it, and the Rust loop (`u`) never does. The command line
accepts only the input N = 1, which means ten digits, so no user meets this. -/
theorem Sq.words_need_limit (s u : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ 20 then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (u0 : u 0 = (1, [], 0))
    (hu : ∀ t, u (t + 1) =
      if (u t).1 * (u t).1 < 2 ^ 64 ∧ (u t).1 * (u t).1 < 10 ^ 20 % 2 ^ 64 then
        (((u t).1 + 1) % 2 ^ 64, (u t).2.1 ++ [((u t).1 * (u t).1, (u t).1)],
          ((u t).2.2 + 1) % 2 ^ 64) else u t) :
    10 ^ 20 % 2 ^ 64 = 7766279631452241920 ∧
      (∃ t, (9999999999 * 9999999999, 9999999999) ∈ (s t).2.1) ∧
      ∀ t, (9999999999 * 9999999999, 9999999999) ∉ (u t).2.1 := by
  sorry

/-! ## The text of the file -/

/-- The characters of a digit: 0 to 9 are written `0` to `9`. -/
theorem Sq.digit_characters : (List.range 10).map Nat.digitChar =
    ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'] := by
  sorry

/-- The text of a whole number above 0 is its decimal digits, the highest first. Mathlib's list of
digits has the lowest first, so it is turned round. -/
theorem Sq.text_digits (m : ℕ) (hm : 0 < m) :
    (toString m).toList = (Nat.digits 10 m).reverse.map Nat.digitChar := by
  sorry

/-- The characters of the file, for the roots 1 to `n`: line after line, the digits of the square, a
space, a bar, a space, the digits of the root, and the end of the line. For a proof about 99999
lines: rewrite with this theorem while `n` is still written as a square root, and put in the number
after that. Lean must not unfold the list of 99999 numbers; it meets its recursion limit. -/
theorem Sq.text_lines (n : ℕ) :
    (((List.range n).map (fun i => ((i + 1) * (i + 1), i + 1))).foldl
        (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "").toList =
      (List.range' 1 n).flatMap (fun k => (Nat.digits 10 (k * k)).reverse.map Nat.digitChar ++
        [' ', '|', ' '] ++ (Nat.digits 10 k).reverse.map Nat.digitChar ++ ['\n']) := by
  sorry

/-! ## The size of the file -/

/-- The number of digits of `m` is the number of powers of ten, among 1, 10, 100 and so on below
`10 ^ d`, that are at most `m`, when `m` itself is below `10 ^ d`. -/
theorem Sq.digits_by_powers (d m : ℕ) (hm : m < 10 ^ d) :
    (Nat.digits 10 m).length = ∑ j ∈ Finset.range d, if 10 ^ j ≤ m then 1 else 0 := by
  sorry

/-- How many of the numbers 1 to `n` are above `a`: `n - a`, which is 0 when `a` is larger. -/
theorem Sq.how_many_above (n a : ℕ) :
    (∑ i ∈ Finset.range n, if a < i + 1 then 1 else 0) = n - a := by
  sorry

/-- The digits of all the roots 1 to `n` together, when `n` has at most `d` digits. For each power
of ten below `10 ^ d`, count the roots that reach it. -/
theorem Sq.digits_of_roots (d n : ℕ) (hn : n < 10 ^ d) :
    (∑ i ∈ Finset.range n, (Nat.digits 10 (i + 1)).length) =
      ∑ j ∈ Finset.range d, (n - (10 ^ j - 1)) := by
  sorry

/-- The digits of all the squares `1, 4, ..., n * n` together, when `n * n` has at most `d` digits.
For each power of ten below `10 ^ d`, count the squares that reach it. -/
theorem Sq.digits_of_squares (d n : ℕ) (hn : n * n < 10 ^ d) :
    (∑ i ∈ Finset.range n, (Nat.digits 10 ((i + 1) * (i + 1))).length) =
      ∑ j ∈ Finset.range d, (n - Nat.sqrt (10 ^ j - 1)) := by
  sorry

/-- A text made only of the characters 0 to 9 takes one byte for each character. -/
theorem Sq.digit_bytes (l : List Char) (h : ∀ c ∈ l, c.isDigit) :
    (String.ofList l).utf8ByteSize = l.length := by
  sorry

/-- The text of a whole number above 0 takes one byte for each decimal digit. -/
theorem Sq.text_bytes (m : ℕ) (hm : 0 < m) :
    (toString m).utf8ByteSize = (Nat.digits 10 m).length := by
  sorry

/-- One line of the file, `m | r` and the end of the line, takes the digits of `m`, the digits of
`r`, and four bytes more. -/
theorem Sq.line_bytes (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (toString m ++ " | " ++ toString r ++ "\n").utf8ByteSize =
      (Nat.digits 10 m).length + (Nat.digits 10 r).length + 4 := by
  sorry

/-- The size of the text made by writing the lines for the roots 1 to `n` one after the other. -/
theorem Sq.text_size (n : ℕ) :
    (((List.range n).map (fun i => ((i + 1) * (i + 1), i + 1))).foldl
        (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "").utf8ByteSize =
      ∑ i ∈ Finset.range n, ((Nat.digits 10 ((i + 1) * (i + 1))).length +
        (Nat.digits 10 (i + 1)).length + 4) := by
  sorry

/-- The size of the file in bytes for every digit limit `d`, where `n` is the last root: the digits
of the squares, the digits of the roots, and four bytes a line. -/
theorem Sq.size_formula (d : ℕ) (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0))
    (hs : ∀ t, s (t + 1) = if (s t).1 * (s t).1 < 10 ^ d then
      ((s t).1 + 1, (s t).2.1 ++ [((s t).1 * (s t).1, (s t).1)], (s t).2.2 + 1) else s t)
    (t : ℕ) (ht : ¬ (s t).1 * (s t).1 < 10 ^ d) (n : ℕ) (hn : n = Nat.sqrt (10 ^ d - 1)) :
    ((s t).2.1.foldl
        (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "").utf8ByteSize =
      (∑ j ∈ Finset.range d, (n - Nat.sqrt (10 ^ j - 1))) +
        (∑ j ∈ Finset.range d, (n - (10 ^ j - 1))) + 4 * n := by
  sorry

/-- The condition of `Sq.size_formula` that the loop has stopped is needed. For one digit, where the
last root is 3, the text before the first round is empty, and the formula gives 18 bytes. -/
theorem Sq.size_unfinished (s : ℕ → ℕ × List (ℕ × ℕ) × ℕ) (h0 : s 0 = (1, [], 0)) :
    (s 0).1 * (s 0).1 < 10 ^ 1 ∧ 3 = Nat.sqrt (10 ^ 1 - 1) ∧
      ((s 0).2.1.foldl
        (fun x p => x ++ (toString p.1 ++ " | " ++ toString p.2 ++ "\n")) "").utf8ByteSize = 0 ∧
      (∑ j ∈ Finset.range 1, (3 - Nat.sqrt (10 ^ j - 1))) +
        (∑ j ∈ Finset.range 1, (3 - (10 ^ j - 1))) + 4 * 3 = 18 := by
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
      x.utf8ByteSize = 1842635 := by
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
      x.utf8ByteSize = 1842635 := by
  sorry
