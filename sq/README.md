# sq

[![CI](https://github.com/brujack/math-proofs/actions/workflows/sq.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/sq.yml)

Why two programs write every square of at most ten digits, each once and in order, and what is in their file to the last byte, in Lean 4. Back to the [root](../README.md). The programs are in the [`sq` project of the `math` repo](https://github.com/brujack/math/tree/master/sq).

## What it proves

Two programs, in Python and in Rust, take `k` = 1, 2, 3 and so on and multiply each `k` by itself. While `k · k` is below `10^d` they write the line `k·k | k`, the square and its root, and count it. A number is below `10^d` exactly when it has at most `d` digits. They accept only the input N = 1, which means ten digits, so `d = 10`. The mathematics is at school level. What the theorems add is an exact tie to the two programs: where they stop, what they write, in which order, in which words, and how long the file is. Seven things are proved, the first three and the sixth about the loop of the Python program:

- for every `d` the loop stops, and then it has written exactly the squares above 0 with at most `d` digits, each once with its root, in increasing order, and its count is right;
- for `2m` digits, with `m` at least 1, the count is `10^m - 1`, the first line is `1 | 1`, and the last is the square of `10^m - 1` with its root;
- the three ways of the lesson in the `math` repo, multiplying, the [wheels](https://www.gutenberg.org/ebooks/57532) of the calculating machine that Charles Babbage designed in the 19th century, which only add, and asking every number whether it is a square, give the same list. Three wheels start at 2, 1 and 0, and a turn adds the second to the third and then the first to the second. After turn `n` the third shows `n · n`;
- four such wheels, set to 6, 6, 1 and 0, show `n³` on the fourth wheel after `n` turns. The third wheel shows the gap `(n+1)³ - n³`, the second the gap between this gap and the next, and the first stays at 6;
- up to 19 digits the Rust program's loop, with its 64-bit words (whole numbers from 0 to 2^64 - 1), goes through the same states as the loop with whole numbers of any size;
- for ten digits, when the loop has stopped, the count is 99,999, and the text is right character by character: for `k` from 1 to 99,999 the decimal digits of `k · k`, a space, a bar, a space, the decimal digits of `k`, and the end of the line. It is 1,842,635 bytes long;
- the same for the Rust program's loop with its 64-bit words.

By the fifth, the first three hold for the Rust loop too, up to 19 digits. The second, the third and the last two are about a loop that has stopped.

Not covered:

- the programs' code, the command line, and the way the file is saved and replaced;
- the encoding of the file, beyond that each of its characters takes one byte in UTF-8, the usual way to store text;
- the commas in the printed count;
- the running time;
- a build of the Rust program with overflow checks (it looks after every sum and product whether the result still fits into its word) and more than 19 digits. It stops with an error. The theorem for 20 digits is about a release build, the one that users get, which does not look and goes on with the remainder. The command line accepts neither;
- Babbage's machine itself. The wheels here hold numbers of any size, and his had a fixed number of places.

The statements were written from the programs at commit `3f301890` of the `math` repo. Up to its commit `57aa9017` the method has not changed in either program. Reading them showed two wrong numbers in the project's pages, how many multiplications each program makes and the largest product that the Rust program checks. They were found by this work and are repaired in math#411.

Formal work on powers that come from adding alone exists elsewhere: R. Krebbers, L. Parlant and A. Silva proved Moessner's theorem, which gets all the powers by leaving out numbers and adding up the rest, in Coq ([2016](https://doi.org/10.1007/978-3-319-30734-3_21)). A web search on 2027-01-02 found no formal proof about the output of a program like these two; its terms are in `search.txt` in the evidence directory.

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
- `List.foldl_append`: a loop over two lists one after the other is the loop over the first and then, from there, over the second. So the text grows line by line.
- `Finset.sum_comm`: a table of numbers has the same sum by rows and by columns. This turns the digits of each number into the numbers that reach each power of ten.

That two lists with the same members, both in increasing order, are the same is proved here by going through the lists (`Sq.only_one_list`).

## The proof in Lean

### From math to Lean

In the table `d` is the number of digits allowed. The last root is the largest whole number whose square is below `10^d`, which is the whole-number square root of `10^d - 1`. `m` and `n` are any whole numbers.

| Step | Mathematics | Lean |
|---|---|---|
| 1 | The text of a number above 0 has as many characters as the number has digits | `Sq/Basic.lean:Sq.text_length` |
| 2 | For 0 this fails: its text has one character, and its list of digits is empty | `Sq/Basic.lean:Sq.text_length_zero` |
| 3 | A number above 0 is below `10^d` exactly when its text has at most `d` characters | `Sq/Basic.lean:Sq.digit_test` |
| 4 | A square is below `10^d` exactly when its root is at most the last root | `Sq/Basic.lean:Sq.root_below` |
| 5 | For `2m` digits the last root is `10^m - 1` | `Sq/Basic.lean:Sq.even_root` |
| 6 | When `a` is at least `b · b` and below `(b+1) · (b+1)`, its whole-number square root is `b` | `Sq/Basic.lean:Sq.root_between` |
| 7 | The last roots for 1, 5, 7 and 10 digits are 3, 316, 3162 and 99999 | `Sq/Basic.lean:Sq.small_roots` |
| 8 | Every loop that a start and a rule for one round describe exists | `Sq/Basic.lean:Sq.loops_exist` |
| 9 | The state after `t` rounds, for `t` up to the last root: `t` pairs, the count `t`, and `t + 1` is next | `Sq/Basic.lean:Sq.during` |
| 10 | From then on the state stays the same | `Sq/Basic.lean:Sq.after` |
| 11 | The test fails at round `t` exactly when `t` is at least the last root | `Sq/Basic.lean:Sq.stops_at` |
| 12 | The list of the squares of 1 to `n` is in increasing order | `Sq/Basic.lean:Sq.in_order` |
| 13 | A pair is in the list up to the last root exactly when it is a square above 0 with at most `d` digits and its root | `Sq/Basic.lean:Sq.members` |
| 14 | For every `d` the loop stops, with exactly the squares above 0 of at most `d` digits and their roots, in increasing order, and the right count | `Sq/Basic.lean:Sq.run` |
| 15 | 0 is a square too, and the loop never writes it | `Sq/Basic.lean:Sq.zero_left_out` |
| 16 | Two lists with the same members, both in increasing order, are the same | `Sq/Basic.lean:Sq.only_one_list` |
| 17 | Two lists with the same members, one of them not in order, can differ | `Sq/Basic.lean:Sq.order_needed` |
| 18 | When the loop has stopped, for `2m` digits with `m` at least 1: the count, the first and the last pair | `Sq/Basic.lean:Sq.last_line` |
| 19 | With no digits allowed there is no first and no last pair | `Sq/Basic.lean:Sq.last_line_needs_digits` |
| 20 | For ten digits, one round before the end there are 99,998 pairs | `Sq/Basic.lean:Sq.one_round_short` |
| 21 | After `n` turns the three wheels show 2, `2n + 1` and `n · n` | `Sq/Basic.lean:Sq.wheels` |
| 22 | After `n` turns the four wheels show 6, the gap of the gaps, the gap and `n³` | `Sq/Basic.lean:Sq.third_powers` |
| 23 | Asking every number below `10^d` gives the list up to the last root | `Sq/Basic.lean:Sq.asking` |
| 24 | When the loop has stopped, multiplying, adding and asking give the same list | `Sq/Basic.lean:Sq.three_ways` |
| 25 | `10^d` fits in 64 bits up to 19 digits and not from 20 on | `Sq/Basic.lean:Sq.word_limit` |
| 26 | Up to 19 digits `k · k` is below `2^64` for every `k` up to the last root plus 1 | `Sq/Basic.lean:Sq.products_fit` |
| 27 | For up to 19 digits the Rust loop is in the same state as the loop with whole numbers after every round | `Sq/Basic.lean:Sq.words` |
| 28 | For 20 digits it is not: the Rust loop never writes the square of 9,999,999,999 | `Sq/Basic.lean:Sq.words_need_limit` |
| 29 | The characters of the digits 0 to 9 | `Sq/Basic.lean:Sq.digit_characters` |
| 30 | The text of a number above 0 is its digits, the highest first | `Sq/Basic.lean:Sq.text_digits` |
| 31 | The characters of the lines for the roots 1 to `n` | `Sq/Basic.lean:Sq.text_lines` |
| 32 | A number below `10^d` has as many digits as there are powers among `1, 10, ..., 10^(d-1)` that are not larger | `Sq/Basic.lean:Sq.digits_by_powers` |
| 33 | Of the numbers 1 to `n`, `n - a` are above `a`, and none when `a` is larger than `n` | `Sq/Basic.lean:Sq.how_many_above` |
| 34 | All digits of 1 to `n` together, counted by powers of ten, when `n` is below `10^d` | `Sq/Basic.lean:Sq.digits_of_roots` |
| 35 | All digits of the squares of 1 to `n` together, when `n · n` is below `10^d` | `Sq/Basic.lean:Sq.digits_of_squares` |
| 36 | A text made only of the characters 0 to 9 has one byte for each | `Sq/Basic.lean:Sq.digit_bytes` |
| 37 | The text of a number above 0 takes one byte for each digit | `Sq/Basic.lean:Sq.text_bytes` |
| 38 | The line of two numbers above 0 has their digits and four bytes more | `Sq/Basic.lean:Sq.line_bytes` |
| 39 | The bytes of the lines for the roots 1 to `n` together | `Sq/Basic.lean:Sq.text_size` |
| 40 | The size of the text for every `d`, when the loop has stopped | `Sq/Basic.lean:Sq.size_formula` |
| 41 | For one digit, before the first round, the text is empty and the formula gives 18 | `Sq/Basic.lean:Sq.size_unfinished` |
| 42 | When the Python loop has stopped for ten digits: the count, the characters and the 1,842,635 bytes of its text | `Sq/Basic.lean:Sq.the_file` |
| 43 | The same for the Rust loop | `Sq/Basic.lean:Sq.the_file_rust` |

### Who proved it

Every body arrived through `worker_client.py prove sq <theorem> --engine opus --apply`; the evidence for each run is in `docs/superpowers/specs/2027-01-01-sq/`, indexed in its `INDEX.txt`. There are no helper statements beyond those of the approved spec.

| Headline | Help | Closed by | Engine |
|---|---|---|---|
| `Sq.run` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Sq.last_line` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Sq.third_powers` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Sq.three_ways` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Sq.words` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Sq.the_file` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Sq.the_file_rust` | unaided | run 1, attempt 1 | `claude-opus-5-6` |

`claude-opus-5-6`, through the worker's frontier engine, closed all 43 theorems on 2027-01-02, each in its first run, in 59 attempts. No other engine was used. The 36 side theorems were in the spec from the start, and many of them are steps that lead to a headline: "unaided" means that nothing was added to them.

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory `docs/superpowers/specs/2027-01-01-sq/`. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. No proof uses `decide +kernel` or a raised limit. What Lean works out by `decide` is small, such as the characters of the ten digits, and that a space, a bar and a space take three bytes. The list of 99,999 lines is never written out.

## Statement fidelity

The seven headline statements live in `challenge/SqChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Sq` checks that the proofs match them. Mathlib has none of them.

`Sq.zero_left_out` shows that `Sq.run` must leave out 0. `Sq.last_line_needs_digits` shows that `Sq.last_line` needs at least one digit, and `Sq.one_round_short` that the theorems about the finished list need a loop that has stopped. `Sq.words_need_limit` shows that `Sq.words` needs the limit of 19 digits. Three steps have one too: `Sq.order_needed` for `Sq.only_one_list`, `Sq.size_unfinished` for `Sq.size_formula`, and `Sq.text_length_zero` for `Sq.text_length`, whose number must be above 0. `Sq.text_digits`, `Sq.text_bytes` and `Sq.line_bytes` have the same condition. The other conditions say what a run is; `Sq.loops_exist` shows that there are such runs, and `Sq.stops_at` that each one stops.

A theorem whose conditions contradict each other would say nothing. These do not. `Sq.loops_exist` gives the loop of each program and the wheels, whatever the number of digits, and this is enough for `Sq.run`, `Sq.third_powers` and `Sq.words`. `Sq.last_line`, `Sq.three_ways` and `Sq.the_file` also need a round at which the loop has stopped, and `Sq.run` gives one. `Sq.the_file_rust` needs one for the Rust loop: by `Sq.words` it is the same round.

The file `runs_exist.lean.txt` in the evidence directory applies each headline to such a run; `runs_exist.txt` is what Lean says to it. No gate runs that file.

## Build and test

`make build LIB=Sq`, then `make check-proofs LIB=Sq` and `make fidelity LIB=Sq`.

## References

- OEIS A000290, The squares: a(n) = n^2 (https://oeis.org/A000290).
- The mathlib Community, The Lean mathematical library, 2020 (https://doi.org/10.1145/3372885.3373824).
