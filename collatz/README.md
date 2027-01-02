# collatz

[![CI](https://github.com/brujack/math-proofs/actions/workflows/collatz.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/collatz.yml)

Why two programs that stop at the first number they know find the right step counts and the right record holders of the Collatz walk, in Lean 4, without assuming that every number comes down to 1. Back to the [root](../README.md). The programs are in the [`collatz` project of the `math` repo](https://github.com/brujack/math/tree/master/collatz).

## What it proves

Think of a number. If it is even, halve it. If it is odd, multiply it by 3 and add 1. Go on with the result: from `n` to `n / 2` or to `3n + 1`. The length of a number is the count of steps until the walk is first at 1: 8 for the number 6. Two programs, in Python and in Rust, send every number up to a limit on its walk and write down the record holders, those with a longer walk than every smaller number.

They do not walk every step. They keep a list of the lengths that are known. A walk stops at the first number that is on the list, and then a loop goes back along the way and writes down the lengths of the numbers passed. Five things are proved:

- in a Python run, also in one that is not over, the list is right after every turn: each entry that is not 0 is the true length plus 1, every number that had its turn has one, and the new entry of a number is the entry where its walk stopped plus the steps that it walked;
- there is a finished Python run up to `N` exactly when every number from 1 to `N` comes down to 1;
- the result of a finished Python run is exactly the record holders, each number with its true length, in increasing order. A number as long as an earlier one is no record holder;
- in a finished Rust run the list is right after every turn, and the result is exactly the record holders. That program counts in 64 bits, goes on in 128 bits where a number does not fit, and puts placeholders into its path. The theorem asks that the limit plus 1 is below 2^64, and that no walk of a number up to the limit reaches 2^128;
- up to 1,000 the result of a finished Python run is the list of 20 pairs that the reference page of the programs prints, from 1 with 0 steps to 871 with 178, and there is such a run.

The first three, `Collatz.table`, `Collatz.finishes` and `Collatz.records`, hold for any step rule, not only for this one. They are about the method of the list.

Not covered:

- **The Collatz conjecture.** Nobody knows whether every number comes down to 1. Where a theorem needs that walks end, it says so as a condition.
- **That no walk of a start up to 10^12 reaches 2^128.** This is published and computed, but not proved: here it is a condition. In E. Roosendaal's [table of path records](http://www.ericr.nl/wondrous/pathrecs.html) the highest point for these starts is 400,558,740,821,250,122,033,728, about 2^78.4, and a scan of all of them found the same. Its source and output are in `docs/superpowers/specs/2027-01-01-collatz/`.
- **A finished Rust run up to 10^12.** At such a limit `Collatz.rust_records` rests on two conditions that this project does not prove: that no walk reaches 2^128, and that the run ends. It says what the result is if they hold. With the real 64 and 128 bits there is a finished run up to 30, which never needs the 128 bits ([Statement fidelity](#statement-fidelity)). For the detour itself there is one walk and not a run: that of 12,327,829,503, which goes above 2^64 and for which `Collatz.overflow` gives the same stop, the same count and the same list as the plain walk.
- **The size of an entry.** Entries are whole numbers without a limit here, and have 32 bits in both programs.
- **The first largest length.** Python begins with minus infinity and Rust with -1. All theorems have -1. No length is below 0, so the result is the same, but no theorem says so.
- **The record holders above 1,000.** Of 837,799 the length and the highest point are proved, not that it is a record holder.
- **The speed**, the memory, the files, the command line, and the programs' code.

The statements were written from the programs at commit `3f301890` of the `math` repo. Up to its commit `670bbcb7` the method has not changed in either program.

Formal work on the Collatz walk itself exists elsewhere. Among it, the Lean project [`terras_density_one`](https://github.com/lechmazur/terras_density_one) proves Terras's theorem that almost every number comes below its start (among the numbers from 1 to n, the share of those that do gets as near to 1 as one likes when n grows), and [`msharpe248/collatz`](https://github.com/msharpe248/collatz) proves, among other things, that no fixed number of steps is enough for every number to fall below its start. A web search on 2027-01-02, whose terms are in the evidence directory, showed none about programs that keep a list of lengths.

Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. See [Who proved it](#who-proved-it).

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
- **The Rust walk.** When `3n + 1` is too large, the program walks on in wide words, numbers of 128 bits, until a number fits again into 64 bits. Each number passed on that piece is too large for the list, and so is the placeholder that stands for it. So the walk can have missed no entry, the path has the right length, and the loop writes the same list. In the other direction, the Rust walk never holds a number that is not on the walk, so when it stops, the plain walk stops too.

### What it rests on

Main lemmas:

- `Function.iterate_add_apply` and `Function.iterate_succ_apply'`: some steps and then more steps are all the steps.
- `IsLeast.unique`: there is only one first time.
- `Nat.sInf_mem`: if there is a time at all, there is a first one.
- `List.foldl_append`: a loop over two lists one after the other is the loop over the first and then, from there, over the second. The record loop up to 1,000 is put together from four pieces this way.

`forbidden.json` bans nothing: no file of Mathlib, its Archive or its Counterexamples speaks of Collatz.

## The proof in Lean

### From math to Lean

In the table `N` is the limit, `U` the first number that is too large for the ordinary numbers of the Rust program, and `V` the first that is too large for its wide ones. In the program they are 2^64 and 2^128; the theorems hold for any `U` and `V` that meet the conditions named.

| Step | Mathematics | Lean |
|---|---|---|
| 1 | A walk that starts above 0 stays above 0 | `Collatz/Basic.lean:Collatz.stays_positive` |
| 2 | When `n` is odd, a halving follows after `3n + 1` | `Collatz/Basic.lean:Collatz.halving_follows` |
| 3 | From 1 the walk goes 4, 2, 1 | `Collatz/Basic.lean:Collatz.circle` |
| 4 | The number 1 has length 0 | `Collatz/Basic.lean:Collatz.length_one` |
| 5 | A number other than 1 has length `l + 1` exactly when the next one has length `l` | `Collatz/Basic.lean:Collatz.length_next` |
| 6 | The back-fill rule: when a walk that was not at 1 before meets a number of known length, each number on the way has that length plus the steps to it | `Collatz/Basic.lean:Collatz.back_fill` |
| 7 | The rule fails for a walk that has passed 1 | `Collatz/Basic.lean:Collatz.back_fill_past_one` |
| 8 | What the writing loop leaves in each place of the list | `Collatz/Basic.lean:Collatz.fill_entry` |
| 9 | The writing loop empties no entry | `Collatz/Basic.lean:Collatz.fill_keeps` |
| 10 | When the start of the walk is at most `N`, it gets the entry of the stop plus the steps | `Collatz/Basic.lean:Collatz.fill_first` |
| 11 | From a right list with an entry for 1, one turn that ends makes a right list | `Collatz/Basic.lean:Collatz.turn` |
| 12 | Without an entry for 1, a turn can write a wrong one | `Collatz/Basic.lean:Collatz.turn_without_one` |
| 13 | After any number of turns that ended, at most `N`, the list of the Python program is right, for any step rule | `Collatz/Basic.lean:Collatz.table` |
| 14 | When walks are broken off before they meet an entry, 2 gets no entry and is missing in the result | `Collatz/Basic.lean:Collatz.table_broken_off` |
| 15 | With more turns than the list has places, 2 gets no entry | `Collatz/Basic.lean:Collatz.table_too_short` |
| 16 | In a finished run, a walk is over, at the latest, when it falls below its start | `Collatz/Basic.lean:Collatz.stops_early` |
| 17 | There is a finished Python run up to `N` exactly when all numbers from 1 to `N` come down to 1, for any step rule | `Collatz/Basic.lean:Collatz.finishes` |
| 18 | The record loop keeps exactly the numbers that are longer than all before, for any lengths | `Collatz/Basic.lean:Collatz.record_loop` |
| 19 | The result of a finished Python run is the list of record holders up to `N`, for any step rule | `Collatz/Basic.lean:Collatz.records` |
| 20 | When no number before the walk comes to 1 is above a bound of at least 4, none is after | `Collatz/Basic.lean:Collatz.highest` |
| 21 | That needs a bound of at least 4 | `Collatz/Basic.lean:Collatz.highest_from_one` |
| 22 | When `N + 1` is below `U`, two paths that differ only in numbers from `U - 1` on leave the same list | `Collatz/Basic.lean:Collatz.fill_same` |
| 23 | When the plain walk comes back below `U` and stays below `V`, the piece in wide words ends on the walk, and all it passed was at least `U` | `Collatz/Basic.lean:Collatz.overflow_wide` |
| 24 | When `N + 1` is below `U`, the plain walk stops and no number on it reaches `V`, the Rust walk stops there too, with the same path but for numbers from `U - 1` on | `Collatz/Basic.lean:Collatz.overflow_walk` |
| 25 | Under these conditions one Rust walk leaves the same list and counts the same steps | `Collatz/Basic.lean:Collatz.overflow` |
| 26 | When the walk stays below `V`, the Rust walk never holds a number that is not on it | `Collatz/Basic.lean:Collatz.overflow_on_walk` |
| 27 | When `N + 1` is below `U` and the walks stay below `V`, the lists of the finished turns of a Rust run are those of a plain run | `Collatz/Basic.lean:Collatz.rust_run` |
| 28 | When `N + 1` is below `U`, no walk reaches `V` and the run is finished, the list of the Rust program is right, and its result is the list of record holders | `Collatz/Basic.lean:Collatz.rust_records` |
| 29 | When `N + 1` is below `U` and no walk reaches `V`, there is a finished Rust run exactly when all numbers from 1 to `N` come down to 1 | `Collatz/Basic.lean:Collatz.rust_finishes` |
| 30 | These conditions can hold together: up to 9, with words below 16 and wide words below 64 | `Collatz/Basic.lean:Collatz.rust_met` |
| 31 | With wide words that are too small, 3 gets the length 5 | `Collatz/Basic.lean:Collatz.rust_too_narrow` |
| 32 | With a list that is too long for the words, the record holder 6 is missing | `Collatz/Basic.lean:Collatz.rust_list_too_long` |
| 33 | When counting by hand ends within its bound, it gives the length | `Collatz/Basic.lean:Collatz.count_on` |
| 34 | When it gives up first, it need not | `Collatz/Basic.lean:Collatz.count_on_gives_up` |
| 35 | The two rules of counting by hand leave only one way to count | `Collatz/Basic.lean:Collatz.count_one_way` |
| 36 | 21 lengths, among them 111 for 27 and 524 for 837,799 | `Collatz/Basic.lean:Collatz.lengths` |
| 37 | The highest points of 27, 837,799 and 12,327,829,503 | `Collatz/Basic.lean:Collatz.climbs` |
| 38 | 12,327,829,503 passes 2^64, stays below 2^128 and has length 543 | `Collatz/Basic.lean:Collatz.overflow_met` |
| 39 | Counting by hand ends within 179 steps for every number up to 1,000 | `Collatz/Basic.lean:Collatz.counts_end` |
| 40 | Every number up to 1,000 comes down to 1 | `Collatz/Basic.lean:Collatz.home_to_1000` |
| 41 | The record loop over the numbers 1 to 250 | `Collatz/Basic.lean:Collatz.loop_to_250` |
| 42 | The record loop from 251 to 500 | `Collatz/Basic.lean:Collatz.loop_to_500` |
| 43 | The record loop from 501 to 750 | `Collatz/Basic.lean:Collatz.loop_to_750` |
| 44 | The record loop from 751 to 1,000 | `Collatz/Basic.lean:Collatz.loop_to_1000` |
| 45 | The result of a finished Python run up to 1,000 is the list of 20 record holders | `Collatz/Basic.lean:Collatz.records_to_1000` |

### Who proved it

Every body arrived through `worker_client.py prove collatz <theorem> --engine opus --apply`; the evidence for each run is in `docs/superpowers/specs/2027-01-01-collatz/`, indexed in its `INDEX.txt`. There are no helper statements beyond those of the approved spec.

| Headline | Help | Closed by | Engine |
|---|---|---|---|
| `Collatz.table` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Collatz.finishes` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Collatz.records` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `Collatz.rust_records` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `Collatz.records_to_1000` | unaided | run 1, attempt 2 | `claude-opus-5-6` |

`claude-opus-5-6`, through the worker's frontier engine, closed all 45 theorems from late 2027-01-01 to early 2027-01-02, each in its first run, in 61 attempts. No other engine was used. The 40 side theorems were in the spec from the start, and many of them are steps that lead to a headline: "unaided" means that nothing was added to them.

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory `docs/superpowers/specs/2027-01-01-collatz/`. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. In seven theorems the kernel, the part of Lean that checks proofs, does calculations itself (`decide +kernel`):

- `Collatz.counts_end` counts the steps of every number from 1 to 1,000.
- `Collatz.loop_to_250`, `Collatz.loop_to_500`, `Collatz.loop_to_750` and `Collatz.loop_to_1000` run the record loop over the numbers from 1 to 250, from 251 to 500, from 501 to 750 and from 751 to 1,000.
- `Collatz.lengths` counts the steps of the 21 numbers that it names, and `Collatz.climbs` goes through the walks of 27, 837,799 and 12,327,829,503.

This adds no axiom.

## Statement fidelity

The five headline statements live in `challenge/CollatzChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=Collatz` checks that the proofs match them. Mathlib has none of them.

`Collatz.turn_without_one` shows that a turn needs the entry for 1. `Collatz.table_broken_off` shows that `Collatz.table` and `Collatz.records` need walks that end at an entry, and `Collatz.table_too_short` that `Collatz.table` needs a place in the list for each number that has its turn. `Collatz.rust_too_narrow` and `Collatz.rust_list_too_long` show that `Collatz.rust_records` needs wide words that are wide enough and a list that is short enough. `hU`, that the limit plus 1 is below 2^64, holds for every limit that the Rust program takes, because the largest is 10^12. `hV`, that no walk reaches 2^128, is not checked by the program and not proved here. The other conditions say what a run is.

A theorem whose conditions contradict each other would say nothing. These do not:

- `Collatz.finishes` has only a condition that says what the writing loop is. With `Collatz.home_to_1000` it gives a finished Python run up to 1,000, and that run meets the conditions of `Collatz.table`, `Collatz.records` and `Collatz.records_to_1000`.
- `Collatz.rust_finishes` gives finished Rust runs for `Collatz.rust_records`. With `Collatz.rust_met` there is one up to 9 with words below 16 and wide words below 64, in which the walk of 9 leaves the small words.
- With the real sizes, 2^64 and 2^128, `runs_exist.lean.txt` has a finished Rust run up to 30. No walk in it needs the 128 bits. The walk of 12,327,829,503 does, and for it the same file applies the side theorem `Collatz.overflow`, with the limit 10^12 and the starting list, in which only 1 has an entry. In a real run up to that limit the list already has the entries of all smaller numbers when this one has its turn.

The file `runs_exist.lean.txt` in the evidence directory applies each headline to such a run; `runs_exist.txt` is what Lean says to it. No gate runs that file.

## Build and test

`make build LIB=Collatz`, then `make check-proofs LIB=Collatz` and `make fidelity LIB=Collatz`.

## References

- J. C. Lagarias, The 3x + 1 Problem and Its Generalizations, American Mathematical Monthly 92, 1985 (https://doi.org/10.1080/00029890.1985.11971528).
- The mathlib Community, The Lean mathematical library, 2020 (https://doi.org/10.1145/3372885.3373824).
