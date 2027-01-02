# sq

[![CI](https://github.com/brujack/math-proofs/actions/workflows/sq.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/sq.yml)

Why two programs write every square of at most ten digits, each once and in order, and what is in their file to the last byte, in Lean 4. Back to the [root](../README.md). The programs are in the [`sq` project of the `math` repo](https://github.com/brujack/math/tree/master/sq).

## What it proves

Two programs, in Python and in Rust, take 1, 2, 3 and so on and multiply each number by itself. While the square is below `10^d` they write a line with the square and the number, its root. They accept only the input N = 1, which means ten digits, so `d = 10`. The mathematics is at school level. What the theorems add is an exact tie to the two programs: where they stop, what they write, in which order, in which words, and how long the file is. Seven things are proved, the first three and the sixth about the loop of the Python program:

- for every `d` the loop stops, and then it has written exactly the squares above 0 with at most `d` digits, each once with its root, in increasing order, and its count is right;
- for `2m` digits, with `m` at least 1, the count is `10^m - 1`, the first line is `1 | 1`, and the last is the square of `10^m - 1` with its root;
- the three ways of the lesson in the `math` repo, multiplying, [Babbage's wheels](https://www.gutenberg.org/ebooks/57532) that only add, and asking every number whether it is a square, give the same list;
- four such wheels, set to 6, 6, 1 and 0, show the third powers;
- up to 19 digits the Rust program's loop, with its 64-bit words, goes through the same states as the loop with whole numbers of any size;
- for ten digits, when the loop has stopped, the count is 99,999, the text has the digits that it should, character by character, and it is 1,842,635 bytes long;
- the same for the Rust program's loop with its 64-bit words.

By the fifth, the first three hold for the Rust loop too, up to 19 digits. The second, the third and the last two are about a loop that has stopped.

Not covered:

- the programs' code, the command line, and the way the file is saved and replaced;
- the encoding of the file, beyond that each of its characters takes one byte in UTF-8;
- the commas in the printed count;
- the running time;
- a build of the Rust program with overflow checks and more than 19 digits. It stops with an error, and the theorem for 20 digits is about a release build. The command line accepts neither;
- Babbage's machine itself. The wheels here hold numbers of any size, and his had a fixed number of places.

Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. See [Who proved it](#who-proved-it).

## Quick start

```bash
make build LIB=Sq
make check-proofs LIB=Sq
make fidelity LIB=Sq
```

## The mathematics

- **Where the list ends.** A larger number has a larger square. So the first square that reaches `10^d` ends the list, and none is missed after it. The last root is the whole-number square root of `10^d - 1`. For `2m` digits this is `10^m - 1`, because the next square is `10^(2m)` itself.
- **Adding.** From the square of `n` to the next one it takes `n + n + 1`, a corner of dots. The second wheel shows this corner, and it grows by 2 each turn.
- **Words.** Up to 19 digits the limit and every product that the loop makes, the last one included, are below `2^64`. So no number is cut off.
- **The bytes.** A line has the digits of the square, the digits of the root, and four bytes more: a space, a bar, a space and the end of the line. To add up all the digits, do not go line by line. Ask for each power of ten how many of the numbers reach it. For ten digits this leaves twenty small subtractions instead of 99,999 lines.

### What it rests on

Main lemmas:

- `Nat.digits_length_le_iff`: a number has at most `d` digits exactly when it is below `10^d`.
- `Nat.le_sqrt`: a number is at most the whole-number square root of `n` exactly when its square is at most `n`.
- `List.Perm.eq_of_pairwise`: two lists with the same members in the same strict order are equal.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | The text of a number above 0 has as many characters as the number has digits | `Sq/Basic.lean:Sq.text_length` |
| 2 | For 0 this fails: its text has one character, and its list of digits is empty | `Sq/Basic.lean:Sq.text_length_zero` |
| 3 | For a number above 0, being below `10^d` is the same as having a text of at most `d` characters | `Sq/Basic.lean:Sq.digit_test` |
| 4 | A square is below `10^d` exactly when its root is at most the last root | `Sq/Basic.lean:Sq.root_below` |
| 5 | For `2m` digits the last root is `10^m - 1` | `Sq/Basic.lean:Sq.even_root` |
| 6 | A number between two neighbouring squares has the root of the smaller one | `Sq/Basic.lean:Sq.root_between` |
| 7 | The last roots for 1, 5, 7 and 10 digits are 3, 316, 3162 and 99999 | `Sq/Basic.lean:Sq.small_roots` |
| 8 | Every loop that a start and a rule for one round describe exists | `Sq/Basic.lean:Sq.loops_exist` |
| 9 | The state after each round, before the loop stops | `Sq/Basic.lean:Sq.during` |
| 10 | The state after the loop stops | `Sq/Basic.lean:Sq.after` |
| 11 | The round at which the test fails for the first time | `Sq/Basic.lean:Sq.stops_at` |
| 12 | The list of squares is in increasing order | `Sq/Basic.lean:Sq.in_order` |
| 13 | What is in the list | `Sq/Basic.lean:Sq.members` |
| 14 | The loop stops with exactly the squares of at most `d` digits, in order, and the right count | `Sq/Basic.lean:Sq.run` |
| 15 | 0 is a square too, and the loop never writes it | `Sq/Basic.lean:Sq.zero_left_out` |
| 16 | Only one list fits the description | `Sq/Basic.lean:Sq.only_one_list` |
| 17 | For this both lists must be in order | `Sq/Basic.lean:Sq.order_needed` |
| 18 | The count, the first and the last pair for an even number of digits | `Sq/Basic.lean:Sq.last_line` |
| 19 | With no digits allowed there is no first and no last pair | `Sq/Basic.lean:Sq.last_line_needs_digits` |
| 20 | One round before the end the list is not complete | `Sq/Basic.lean:Sq.one_round_short` |
| 21 | What the three wheels show after each turn | `Sq/Basic.lean:Sq.wheels` |
| 22 | The four wheels show the third powers, their gaps and the gaps of the gaps | `Sq/Basic.lean:Sq.third_powers` |
| 23 | Asking every number gives the list | `Sq/Basic.lean:Sq.asking` |
| 24 | Multiplying, adding and asking give the same list | `Sq/Basic.lean:Sq.three_ways` |
| 25 | `10^d` fits in 64 bits up to 19 digits and not from 20 on | `Sq/Basic.lean:Sq.word_limit` |
| 26 | Up to 19 digits no product of the loop leaves 64 bits | `Sq/Basic.lean:Sq.products_fit` |
| 27 | The Rust loop with its 64-bit words is the loop with whole numbers, for up to 19 digits | `Sq/Basic.lean:Sq.words` |
| 28 | With 20 digits it is not: a square is left out | `Sq/Basic.lean:Sq.words_need_limit` |
| 29 | The characters of the digits 0 to 9 | `Sq/Basic.lean:Sq.digit_characters` |
| 30 | The text of a number above 0 is its digits, the highest first | `Sq/Basic.lean:Sq.text_digits` |
| 31 | The characters of the lines for the roots 1 to `n` | `Sq/Basic.lean:Sq.text_lines` |
| 32 | The number of digits is the number of powers of ten that are not larger | `Sq/Basic.lean:Sq.digits_by_powers` |
| 33 | How many of the numbers 1 to `n` are above `a` | `Sq/Basic.lean:Sq.how_many_above` |
| 34 | All digits of the roots together | `Sq/Basic.lean:Sq.digits_of_roots` |
| 35 | All digits of the squares together | `Sq/Basic.lean:Sq.digits_of_squares` |
| 36 | A digit takes one byte | `Sq/Basic.lean:Sq.digit_bytes` |
| 37 | The text of a number above 0 takes one byte for each digit | `Sq/Basic.lean:Sq.text_bytes` |
| 38 | A line takes the digits of its two numbers and four bytes more | `Sq/Basic.lean:Sq.line_bytes` |
| 39 | The bytes of all lines together | `Sq/Basic.lean:Sq.text_size` |
| 40 | The size of the file for every digit limit | `Sq/Basic.lean:Sq.size_formula` |
| 41 | Before the loop has stopped the formula is wrong | `Sq/Basic.lean:Sq.size_unfinished` |
| 42 | The file of the Python loop for ten digits: its count, its characters and its 1,842,635 bytes | `Sq/Basic.lean:Sq.the_file` |
| 43 | The file of the Rust loop for ten digits: the same | `Sq/Basic.lean:Sq.the_file_rust` |

### Who proved it

@@WHO@@

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory `docs/superpowers/specs/2027-01-01-sq/`. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. @@WHO@@

## Statement fidelity

The seven headline statements live in `challenge/SqChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Sq` checks that the proofs match them. Mathlib has none of them.

`Sq.zero_left_out` shows that `Sq.run` must leave out 0. `Sq.last_line_needs_digits` shows that `Sq.last_line` needs at least one digit, and `Sq.one_round_short` that the theorems about the finished list need a loop that has stopped. `Sq.words_need_limit` shows that `Sq.words` needs the limit of 19 digits. Two steps have one too: `Sq.order_needed` for `Sq.only_one_list` and `Sq.size_unfinished` for `Sq.size_formula`. The other conditions say what a run is; `Sq.loops_exist` shows that there are such runs, and `Sq.stops_at` that each one stops.

## Build and test

`make build LIB=Sq`, then `make check-proofs LIB=Sq` and `make fidelity LIB=Sq`.

## References

- OEIS A000290, The squares: a(n) = n^2 (https://oeis.org/A000290).
- The mathlib Community, The Lean mathematical library, 2020 (https://doi.org/10.1145/3372885.3373824).
