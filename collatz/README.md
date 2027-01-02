# collatz

[![CI](https://github.com/brujack/math-proofs/actions/workflows/collatz.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/collatz.yml)

Why two programs that stop at the first number they know find the right step counts and the right record holders of the Collatz walk, in Lean 4, without assuming that every number comes down to 1. Back to the [root](../README.md). The programs are in the [`collatz` project of the `math` repo](https://github.com/brujack/math/tree/master/collatz).

## What it proves

Think of a number. If it is even, halve it. If it is odd, multiply it by 3 and add 1. Go on with the result. The length of a number is the count of steps until the walk is first at 1: 8 for the number 6. Two programs, in Python and in Rust, send every number up to a limit on its walk and write down the record holders, those with a longer walk than every smaller number.

They do not walk every step. They keep a list of the lengths that are known. A walk stops at the first number that is on the list, and then a loop goes back along the way and writes down the lengths of the numbers passed. Five things are proved:

- in a Python run, also in one that is not over, the list is right after every turn: each entry is the true length plus 1, and every number that had its turn has one;
- there is a finished Python run up to `N` exactly when every number up to `N` comes down to 1;
- the result of a finished Python run is exactly the record holders, in order, with their true lengths;
- in a finished Rust run the list is right after every turn, and the result is exactly the record holders. That program counts in 64 bits, goes on in 128 bits where a number does not fit, and puts placeholders into its path. The theorem asks that the limit plus 1 is below 2^64 and that no walk reaches 2^128;
- up to 1,000 the result of a finished Python run is the list of 20 pairs that the reference page of the programs prints, and there is such a run.

The first three, `Collatz.table`, `Collatz.finishes` and `Collatz.records`, hold for any step rule, not only for this one. They are about the method of the list.

Not covered:

- **The Collatz conjecture.** Nobody knows whether every number comes down to 1. Where a theorem needs that walks end, it says so as a condition.
- **That no walk of a start up to 10^12 reaches 2^128.** This is published and computed, but not proved: here it is a condition. In E. Roosendaal's [table of path records](http://www.ericr.nl/wondrous/pathrecs.html) the highest point for these starts is 400,558,740,821,250,122,033,728, about 2^78.4, and a scan of all of them found the same. Its source and output are in `docs/superpowers/specs/2027-01-01-collatz/`.
- **The size of an entry.** Entries are whole numbers without a limit here, and have 32 bits in both programs.
- **The first largest length.** Python begins with minus infinity and Rust with -1. All theorems have -1. No length is below 0, so the result is the same, but no theorem says so.
- **The record holders above 1,000.** Of 837,799 the length and the highest point are proved, not that it is a record holder.
- **The speed**, the memory, the files, the command line, and the programs' code.

@@WHO@@ See [Who proved it](#who-proved-it).

## Quick start

```bash
make build LIB=Collatz
make check-proofs LIB=Collatz
make fidelity LIB=Collatz
```

## The mathematics

- **Back-fill.** A number other than 1 has one step more than the number that follows it. So when a walk meets a number of known length `l` after `p` steps, and was not at 1 before, the number after `j` steps has length `l + (p - j)`. The number 1 is on the list from the start, so no walk passes it.
- **The list.** An entry is the length plus 1, so that 0 can mean "not known yet". The loop writes only right entries and empties none. So a right list with an entry for 1 stays right, turn after turn.
- **The end of a run.** If a number comes down to 1, its walk meets an entry at the latest there. If the run has ended, every number has an entry, and an entry is a length.
- **The records.** The loop keeps the largest length so far. A length is above it exactly when it is above every earlier length.
- **The Rust walk.** When `3n + 1` is too large, the program walks on in wide words until a number fits again. Each number passed on that piece is too large for the list, and so is the placeholder that stands for it. So the walk can have missed no entry, the path has the right length, and the loop writes the same list. In the other direction, the Rust walk never holds a number that is not on the walk, so when it stops, the plain walk stops too.

### What it rests on

Main lemmas:

- `Function.iterate_add_apply` and `Function.iterate_succ_apply'`: some steps and then more steps are all the steps.
- `IsLeast.unique`: there is only one first time.
- `Nat.sInf_mem`: if there is a time at all, there is a first one.
- `List.foldl_ext`: two loops that do the same at each place give the same.

`forbidden.json` bans nothing: no file of Mathlib, its Archive or its Counterexamples speaks of Collatz.

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | A walk that starts above 0 stays above 0 | `Collatz/Basic.lean:Collatz.stays_positive` |
| 2 | After `3n + 1` a halving follows | `Collatz/Basic.lean:Collatz.halving_follows` |
| 3 | From 1 the walk goes 4, 2, 1 | `Collatz/Basic.lean:Collatz.circle` |
| 4 | The number 1 has length 0 | `Collatz/Basic.lean:Collatz.length_one` |
| 5 | A number other than 1 has one step more than the next one | `Collatz/Basic.lean:Collatz.length_next` |
| 6 | The back-fill rule: a number on the way has the known length plus the steps to it | `Collatz/Basic.lean:Collatz.back_fill` |
| 7 | The rule fails for a walk that has passed 1 | `Collatz/Basic.lean:Collatz.back_fill_past_one` |
| 8 | What the writing loop leaves in each place of the list | `Collatz/Basic.lean:Collatz.fill_entry` |
| 9 | The writing loop empties no entry | `Collatz/Basic.lean:Collatz.fill_keeps` |
| 10 | The start of the walk gets the entry of the stop plus the steps | `Collatz/Basic.lean:Collatz.fill_first` |
| 11 | One turn keeps the list right | `Collatz/Basic.lean:Collatz.turn` |
| 12 | Without an entry for 1, a turn can write a wrong one | `Collatz/Basic.lean:Collatz.turn_without_one` |
| 13 | The list is right after every turn of the Python program, also in a run that is not over | `Collatz/Basic.lean:Collatz.table` |
| 14 | When walks are broken off, 2 gets no entry and is missing in the result | `Collatz/Basic.lean:Collatz.table_broken_off` |
| 15 | With more turns than the list has places, 2 gets no entry | `Collatz/Basic.lean:Collatz.table_too_short` |
| 16 | A walk is over, at the latest, when it falls below its start | `Collatz/Basic.lean:Collatz.stops_early` |
| 17 | The run up to `N` ends exactly when all numbers up to `N` come down to 1 | `Collatz/Basic.lean:Collatz.finishes` |
| 18 | The record loop keeps the numbers that are longer than all before | `Collatz/Basic.lean:Collatz.record_loop` |
| 19 | The result of the Python program is the list of record holders | `Collatz/Basic.lean:Collatz.records` |
| 20 | What is not passed before 1 is not passed after | `Collatz/Basic.lean:Collatz.highest` |
| 21 | That needs a bound of at least 4 | `Collatz/Basic.lean:Collatz.highest_from_one` |
| 22 | Placeholders leave no mark in the list | `Collatz/Basic.lean:Collatz.fill_same` |
| 23 | The piece of a Rust walk above 64 bits ends on the walk | `Collatz/Basic.lean:Collatz.overflow_wide` |
| 24 | The Rust walk stops where the plain one does, with the same path but for placeholders | `Collatz/Basic.lean:Collatz.overflow_walk` |
| 25 | One whole Rust walk leaves the same list and counts the same steps | `Collatz/Basic.lean:Collatz.overflow` |
| 26 | The Rust walk never leaves the walk | `Collatz/Basic.lean:Collatz.overflow_on_walk` |
| 27 | The lists of a Rust run are the lists of a plain run | `Collatz/Basic.lean:Collatz.rust_run` |
| 28 | The list of the Rust program is right, and its result is the list of record holders | `Collatz/Basic.lean:Collatz.rust_records` |
| 29 | The Rust run ends exactly when all numbers up to `N` come down to 1 | `Collatz/Basic.lean:Collatz.rust_finishes` |
| 30 | The conditions can hold together when walks leave the small words | `Collatz/Basic.lean:Collatz.rust_met` |
| 31 | With wide words that are too small, 3 gets the length 5 | `Collatz/Basic.lean:Collatz.rust_too_narrow` |
| 32 | With a list that is too long, the record holder 6 is missing | `Collatz/Basic.lean:Collatz.rust_list_too_long` |
| 33 | Counting by hand gives the length | `Collatz/Basic.lean:Collatz.count_on` |
| 34 | Counting that gives up too soon does not | `Collatz/Basic.lean:Collatz.count_on_gives_up` |
| 35 | There is only one way to count by hand | `Collatz/Basic.lean:Collatz.count_one_way` |
| 36 | 21 lengths, among them 111 for 27 and 524 for 837,799 | `Collatz/Basic.lean:Collatz.lengths` |
| 37 | The highest points of 27, 837,799 and 12,327,829,503 | `Collatz/Basic.lean:Collatz.climbs` |
| 38 | 12,327,829,503 passes 2^64, stays below 2^128 and has length 543 | `Collatz/Basic.lean:Collatz.overflow_met` |
| 39 | Counting by hand ends within 179 steps for every number up to 1,000 | `Collatz/Basic.lean:Collatz.counts_end` |
| 40 | Every number up to 1,000 comes down to 1 | `Collatz/Basic.lean:Collatz.home_to_1000` |
| 41 | The record loop over the numbers 1 to 250 | `Collatz/Basic.lean:Collatz.loop_to_250` |
| 42 | The record loop from 251 to 500 | `Collatz/Basic.lean:Collatz.loop_to_500` |
| 43 | The record loop from 501 to 750 | `Collatz/Basic.lean:Collatz.loop_to_750` |
| 44 | The record loop from 751 to 1,000 | `Collatz/Basic.lean:Collatz.loop_to_1000` |
| 45 | The 20 record holders up to 1,000 | `Collatz/Basic.lean:Collatz.records_to_1000` |

### Who proved it

@@WHO@@

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory `docs/superpowers/specs/2027-01-01-collatz/`. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. @@WHO@@

## Statement fidelity

The five headline statements live in `challenge/CollatzChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Collatz` checks that the proofs match them. Mathlib has none of them.

`Collatz.turn_without_one` shows that a turn needs the entry for 1. `Collatz.table_broken_off` shows that `Collatz.table` and `Collatz.records` need walks that end at an entry, and `Collatz.table_too_short` that `Collatz.table` needs a place in the list for each number that has its turn. `Collatz.rust_too_narrow` and `Collatz.rust_list_too_long` show that `Collatz.rust_records` needs wide words that are wide enough and a list that is short enough. The other conditions say what a run is. `Collatz.finishes` with `Collatz.home_to_1000` gives a run up to 1,000, and `Collatz.rust_finishes` with `Collatz.rust_met` a Rust run with small words in which a walk leaves them. `Collatz.overflow_met` has one walk that passes the real 2^64.

## Build and test

`make build LIB=Collatz`, then `make check-proofs LIB=Collatz` and `make fidelity LIB=Collatz`.

## References

- J. C. Lagarias, The 3x + 1 Problem and Its Generalizations, American Mathematical Monthly 92, 1985 (https://doi.org/10.1080/00029890.1985.11971528).
- The mathlib Community, The Lean mathematical library, 2020 (https://doi.org/10.1145/3372885.3373824).
