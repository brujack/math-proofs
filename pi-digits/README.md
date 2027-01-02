# pi-digits

[![CI](https://github.com/brujack/math-proofs/actions/workflows/pi-digits.yml/badge.svg?event=pull_request)](https://github.com/brujack/math-proofs/actions/workflows/pi-digits.yml)

The digits of π from two programs, in Lean 4. Up to 1,000 decimals the number that they write is proved to be exactly π cut off, and Chudnovsky's formula is not assumed. Above that, up to 4,294,967,295 decimals, **if Chudnovsky's formula holds**, the number is at most 1 off in the last place, and exact unless the next 28 digits of π are all 0 or all 9. The formula is a published theorem. Mathlib, Lean's library of proved mathematics, states it without a proof, so here it is an assumption. Back to the [root](../README.md). The programs are in the [`pi` project of the `math` repo](https://github.com/brujack/math/tree/master/pi).

## What it proves

The brothers David and Gregory Chudnovsky published a series for 1/π in 1988. With `A` = 13591409 and `B` = 545140134 their formula says

    1/π = 12 · Σ (-1)^k · (6k)! · (A + B·k) / ( (3k)! · (k!)³ · 640320^(3k + 3/2) )

Here Σ means: add this for k = 0, 1, 2 and so on, without end. The sign ! means: multiply all whole numbers from 1 up to this one, and 0! is 1. That the right side is 1/π is **Chudnovsky's formula**. Mathlib calls the right side `chudnovskySum`.

The programs, in Python (with the library `gmpy2`) and in Rust, add the first `N = D/14 + 10` terms for `D` decimals; the division is rounded down. They cut the sum into ranges, the ranges into smaller ones, and form three whole numbers `P`, `Q` and `T` for each. Then they calculate in whole numbers, every division and the root rounded down:

    426880 · √(10005 · 2^(2w)) · Q / T,   then times 10^D, divided by 2^w

Here `w` is the number of bits, digits in the system of two, that they keep after the point. Before that they drop the last `e` bits of both `Q` and `T`, which are not needed. The result is a whole number of `D` + 1 digits; they write it with the point after the first. "π cut off after `D` decimals" is the whole number `⌊π · 10^D⌋`, where ⌊ ⌋ means: round down.

**What is taken from the code**, and not proved: the three rules by which the programs form `P`, `Q` and `T`, the number of terms, `w`, `e` and this last calculation. They were read in the source and tested. The theorems ask two things of them. At least `w` bits of `Q` are kept, or none is dropped; Python keeps `w` and Rust `w + 64`. And `w` is large enough, `2^97 · 10^D ≤ 2^w`. The programs multiply `D` by 3.3219280948873626 in 64-bit numbers, round down and add 100; that is their `w`. `PiDigits.bits` shows that it is large enough up to 4,294,967,295 decimals, if this 64-bit product, rounded down, is at most 1 too low, which is tested and not proved.

Six things are proved. Without Chudnovsky's formula, and with nothing said about π:

- **The splitting** (`PiDigits.split`). Wherever the ranges are cut, `Q` is above 0 and `T/Q` is exactly the sum of the first `N` terms `(-1)^k · (6k)! · (A + B·k) / ( (3k)! · (k!)³ · 640320^(3k) )`.
- **What is left out** (`PiDigits.tail`). The whole sum less its first `N` terms has the sign of the next term, `(-1)^N`, and is smaller than that term.
- **The value** (`PiDigits.value`). When `w` is large enough, the number that the programs write is `⌊10^D / chudnovskySum⌋`, or 1 more or less.

About π, if Chudnovsky's formula holds:

- **At most 1 off** (`PiDigits.program`). When `w` is large enough, the number is `⌊π · 10^D⌋`, or 1 more or less.
- **Exact** (`PiDigits.exact`). When `w` is large enough, it is exactly `⌊π · 10^D⌋`, unless the next 28 digits of π are all 0 or all 9. In the theorem: what follows the point in `π · 10^D` is from `1/10^28` to `1 - 1/10^28`.

About π, and Chudnovsky's formula is not assumed:

- **Up to 1,000 decimals** (`PiDigits.thousand`). When `w` is large enough and `D` is at most 1,000, the number is exactly `⌊π · 10^D⌋`. Machin's formula from 1706, which Mathlib proves, takes the place of Chudnovsky's here.

What is proved here about Chudnovsky's formula is that `1/chudnovskySum` and π differ by less than `1/10^1060`. That is no proof that they are equal. The proofs on paper use a deep part of number theory, called complex multiplication.

A difference of 1 in the last place can change many digits, as from 2999 to 3000. That is why `PiDigits.exact` matters.

Not covered: `mpmath`, which gives the digits when Python has no `gmpy2`; Python's preview; the 64-bit product of `D` and 3.3219280948873626 that gives `w`; any size above 4,294,967,295 decimals; the text with its point, files, processes and threads; GMP, the library that multiplies; memory, time, and the programs' code.

The statements were written from the programs at commit `e51070c3` of the `math` repo. Up to its commit `57aa9017` the calculation has not changed. Reading it showed one sentence in the README there that claimed slightly more than is known, that the programs give "the true first digits of π" at every size; it was found by this work and repaired in math#411.

Formal work on the same things exists elsewhere. Y. Bertot, L. Rideau and L. Théry computed one million decimals of π in Coq, with a proof in Coq that they are right, by another method, the arithmetic-geometric mean ([2017](https://arxiv.org/abs/1709.01743)). Isabelle's library has [approximations of π](https://isabelle.in.tum.de/website-Isabelle2019/dist/library/HOL/HOL-Analysis-ex/Approximations.html) from formulas like Machin's. A public Lean project, [`lean-eval-chudnovsky`](https://github.com/ldct/lean-eval-chudnovsky/tree/4a7505195632d378c8b5cb888864b344621e1d4d), says that it proves Chudnovsky's formula, `chudnovskySum = π⁻¹`, and the benchmark LeanEval [lists it as accepted](https://lean-lang.org/eval/problems/chudnovsky_formula_for_pi_inv). We have not audited it yet; an audit is planned. It has no licence and a project here imports only Mathlib, so nothing of it is used, and the formula stays an assumption. The terms of the web search, made on 2027-01-02, are in `search.txt` in the evidence directory.

Every proof body came through the worker's `prove --apply` (ADR-0006); none was written by hand. See [Who proved it](#who-proved-it).

## Quick start

```bash
make build LIB=PiDigits
make check-proofs LIB=PiDigits
make fidelity LIB=PiDigits
```

The library is called `PiDigits`, because Mathlib has its own namespace `Pi`, and a directory here has the name of its library.

## The mathematics

- **Splitting.** A coefficient of the series is the one before it times the fraction `(6k - 5)(2k - 1)(6k - 1) / (k³ · 10939058860032000)`. `P` multiplies the tops of these fractions, `Q` the bottoms, and `T` carries the sum. Two neighbouring ranges merge by `P = P₁P₂`, `Q = Q₁Q₂`, `T = Q₂T₁ + P₁T₂`. Step by step from short ranges to long ones, this is right for every way of cutting.
- **The rest.** The terms change their sign each time, and each is less than 1.9/10¹⁴ of the one before. So the sum lies between any two neighbouring partial sums, and with `D/14 + 10` terms the error is more than 100 places behind the last decimal.
- **Whole numbers.** The programs work in units of `1/2^w`. The root and the division each lose less than one unit. Dropping the last bits of `Q` and `T` costs up to 6.29 units in Python, which keeps `w` bits of `Q`, and almost nothing in Rust, which keeps `w + 64`. All errors together are below `1/10^(D + 28)`.
- **The cut.** Two numbers that are so close have the same first `D` decimals, unless one of them lies just beside a number with at most `D` decimals. Then a row of digits 0 or 9 follows. Nobody can rule that out for every size. For π this means, if Chudnovsky's formula holds and `w` is large enough: the number is π cut off or 1 away, and exactly π cut off unless the next 28 digits are all 0 or all 9. Without the formula the same calculation speaks of one over `chudnovskySum` only.
- **The first 1,000 decimals.** Machin's formula is `π = 16 · arctan(1/5) - 4 · arctan(1/239)`, where arctan(x) is the angle with the tangent x, measured so that 180° is π. An angle is the sum `x - x³/3 + x⁵/5 - x⁷/7 + …`. Lean takes the first 390 and 115 pairs of these pieces in whole units of `1/10^1070`, and the first 86 terms of Chudnovsky's series in whole units of `1/10^1100`. Then it compares `1/chudnovskySum` with π, and looks at what follows each of the decimals 0 to 1,000. Nowhere are the next 28 digits all 0 or all 9.

### What it rests on

Main lemmas:

- `Real.four_mul_arctan_inv_5_sub_arctan_inv_239`: Machin's formula. `PiDigits.machin` uses it, and through it `PiDigits.thousand`, `PiDigits.formula_thousand`, `PiDigits.room_thousand`, `PiDigits.needs_terms` and `PiDigits.fifty`.
- `Real.hasSum_arctan`: the series for an angle from its tangent.
- `summable_of_ratio_norm_eventually_le`: a series whose terms shrink by a fixed factor has a sum.
- `tsum_of_norm_bounded`: the sum of a series is at most the sum of larger terms, here of `1, 1/4, 1/16, …`.
- `Finset.prod_Ico_consecutive` and `Finset.sum_Ico_consecutive`: a product or a sum over a range is that over its two parts. This is the merging of triples.
- `Nat.lt_size`: a number has more than `m` digits in the system of two exactly when it is at least `2^m`.

Mathlib has the series as a definition, `chudnovskySum`, and none of the six headlines, so nothing is banned.

## The proof in Lean

### From math to Lean

`D`, `N`, `w`, `e`, `P`, `Q`, `T`, `A` and `B` are as above. "The number" is the whole number that the programs write, and "`w` is large enough" means `2^97 · 10^D ≤ 2^w`. In steps 22, 28 to 30 and 45, `Q` also keeps at least `w` bits or loses none.

| Step | Mathematics | Lean |
|---|---|---|
| 1 | Merging triples gives products and one sum, for any three rows of whole numbers, when every cut lies before the end of its range | `PiDigits/Basic.lean:PiDigits.merge` |
| 2 | The step from one coefficient of the series to the next | `PiDigits/Basic.lean:PiDigits.step` |
| 3 | The two rows of factors give the coefficients | `PiDigits/Basic.lean:PiDigits.coefficient` |
| 4 | `T/Q` is exactly the sum of the first `N` terms, wherever the ranges are cut, and `Q` is above 0 | `PiDigits/Basic.lean:PiDigits.split` |
| 5 | With a cut at the end of a range allowed, this is false | `PiDigits/Basic.lean:PiDigits.split_needs_cut` |
| 6 | Such triples exist, for every rule that cuts inside the range and every `N` from 1 on | `PiDigits/Basic.lean:PiDigits.split_exists` |
| 7 | Two terms, by hand | `PiDigits/Basic.lean:PiDigits.split_two` |
| 8 | The sign of a term, and its size | `PiDigits/Basic.lean:PiDigits.term_sign` |
| 9 | Each term is less than 1.9/10¹⁴ of the one before | `PiDigits/Basic.lean:PiDigits.shrink` |
| 10 | The size of term number `N` is at most `(A + B·N)/151931373056000^N` | `PiDigits/Basic.lean:PiDigits.term_bound` |
| 11 | Term number `D/14 + 10` is below 1/10^(`D` + 117) | `PiDigits/Basic.lean:PiDigits.enough` |
| 12 | The series has a sum | `PiDigits/Basic.lean:PiDigits.summable` |
| 13 | What is left out is at most twice the next term | `PiDigits/Basic.lean:PiDigits.rest` |
| 14 | What is left out has the sign of the next term and is smaller than it | `PiDigits/Basic.lean:PiDigits.tail` |
| 15 | `chudnovskySum` times `426880·√10005` is the plain sum of the terms | `PiDigits/Basic.lean:PiDigits.constant` |
| 16 | That sum lies between 13591408.5 and 13591409 | `PiDigits/Basic.lean:PiDigits.sum_size` |
| 17 | A whole-number division by a number from 0 on loses less than 1 | `PiDigits/Basic.lean:PiDigits.div_units` |
| 18 | So does the whole-number square root of `10005·2^(2w)` | `PiDigits/Basic.lean:PiDigits.sqrt_units` |
| 19 | Dropping low bits changes `Q/T` by at most `2/(13591408·2^g)` when `Q` keeps `g` bits and `T` is at least `13591408·Q` | `PiDigits/Basic.lean:PiDigits.drop_bits` |
| 20 | Under the same conditions, with `g` at least 1, the last calculation is right to less than `1.07 + 6.29·2^w/2^g` units of `1/2^w` | `PiDigits/Basic.lean:PiDigits.fixed_point` |
| 21 | The first `D/14 + 10` terms give one over `chudnovskySum` to `D` + 117 places | `PiDigits/Basic.lean:PiDigits.cut_off` |
| 22 | Before the cut the number is right to `D` + 28 places, when `w` is large enough | `PiDigits/Basic.lean:PiDigits.close` |
| 23 | Multiplying by `10^D` and dividing by `2^w` cuts the number off after `D` decimals | `PiDigits/Basic.lean:PiDigits.to_decimal` |
| 24 | Two numbers less than 1 apart have whole parts at most 1 apart | `PiDigits/Basic.lean:PiDigits.cut_one` |
| 25 | Two numbers closer than δ have the same whole part, when the part of one of them after the point is from δ to 1 - δ | `PiDigits/Basic.lean:PiDigits.cut_same` |
| 26 | 4/5 and 1 are closer than 1/4, and their whole parts differ | `PiDigits/Basic.lean:PiDigits.cut_needs_room` |
| 27 | One over `chudnovskySum` lies between 3.14 and 3.15 | `PiDigits/Basic.lean:PiDigits.near` |
| 28 | **Without the formula, and nothing about π:** the number is one over `chudnovskySum` cut off after `D` decimals, or 1 away, when `w` is large enough | `PiDigits/Basic.lean:PiDigits.value` |
| 29 | **If the formula holds:** the number is π cut off after `D` decimals, or 1 away, when `w` is large enough | `PiDigits/Basic.lean:PiDigits.program` |
| 30 | **If the formula holds:** it is exactly π cut off after `D` decimals, when `w` is large enough and the next 28 digits are not all 0 or all 9 | `PiDigits/Basic.lean:PiDigits.exact` |
| 31 | For 0 decimals, a program that drops all bits of `Q` writes 0 and not 3 | `PiDigits/Basic.lean:PiDigits.needs_shift` |
| 32 | For 2 decimals, a program with `w` = 0 writes 300 and not 314 | `PiDigits/Basic.lean:PiDigits.needs_bits` |
| 33 | The series for an angle with the tangent 1/`x`, for whole `x` from 2 on, in pairs | `PiDigits/Basic.lean:PiDigits.arctan_pairs` |
| 34 | What rounding down costs in a sum of fractions | `PiDigits/Basic.lean:PiDigits.round_down` |
| 35 | π from Machin's formula in whole numbers | `PiDigits/Basic.lean:PiDigits.machin` |
| 36 | The sum of the Chudnovsky terms in whole numbers | `PiDigits/Basic.lean:PiDigits.sum_units` |
| 37 | π in units of 1/10¹⁰⁷⁰, to within 7000 units | `PiDigits/Basic.lean:PiDigits.pi_units` |
| 38 | What is left out after 86 terms is below one unit of 1/10¹¹⁰⁰ | `PiDigits/Basic.lean:PiDigits.last_term` |
| 39 | The two sums of `PiDigits.sum_units` joined into one whole number, with the rest counted as one unit | `PiDigits/Basic.lean:PiDigits.join_units` |
| 40 | The sum of the terms in units of 1/10¹¹⁰⁰, to within 44 units | `PiDigits/Basic.lean:PiDigits.series_units` |
| 41 | The calculation on these two numbers | `PiDigits/Basic.lean:PiDigits.check_units` |
| 42 | There are two whole numbers that pass it and stand for π and for the sum | `PiDigits/Basic.lean:PiDigits.two_numbers` |
| 43 | One over `chudnovskySum` and π differ by less than 1/10¹⁰⁶⁰ | `PiDigits/Basic.lean:PiDigits.formula_thousand` |
| 44 | For `D` up to 1,000, the next 28 digits of π are not all 0 or all 9 | `PiDigits/Basic.lean:PiDigits.room_thousand` |
| 45 | **Without the formula, `D` at most 1,000:** the number is exactly π cut off after `D` decimals, when `w` is large enough | `PiDigits/Basic.lean:PiDigits.thousand` |
| 46 | `w` is large enough for `D` up to 4,294,967,295, when it is at least `D · 7480317065143154 / 2^51`, rounded down, plus 99; that fraction is the exact value of the 64-bit number 3.3219280948873626 | `PiDigits/Basic.lean:PiDigits.bits` |
| 47 | For 15 decimals and `w` = 160, one term in place of 11 gives a number that is 59 too small in the last place | `PiDigits/Basic.lean:PiDigits.needs_terms` |
| 48 | The first 50 decimals of π | `PiDigits/Basic.lean:PiDigits.fifty` |

### Who proved it

Every body arrived through `worker_client.py prove pi-digits <theorem> --engine opus --apply`; the evidence for each run is in `docs/superpowers/specs/2027-01-01-pi/`, indexed in its `INDEX.txt`. There are no helper statements beyond those of the approved spec.

| Headline | Help | Closed by | Engine |
|---|---|---|---|
| `PiDigits.split` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `PiDigits.tail` | unaided | run 1, attempt 2 | `claude-opus-5-6` |
| `PiDigits.value` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `PiDigits.program` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `PiDigits.exact` | unaided | run 1, attempt 1 | `claude-opus-5-6` |
| `PiDigits.thousand` | unaided | run 1, attempt 1 | `claude-opus-5-6` |

`claude-opus-5-6`, through the worker's frontier engine, closed all 48 theorems on 2027-01-02, each in its first run, in 64 attempts. No other engine was used. The 42 side theorems were in the spec from the start, and many of them are steps that lead to a headline: "unaided" means that nothing was added to them.

The statements were written by Claude (Opus 5.6), which also proved them all once before they were approved, to be sure that they are true. That draft is in the evidence directory `docs/superpowers/specs/2027-01-01-pi/`. The worker's engine was sent this project's Lean files without the challenge, and `forbidden.json`, not the draft.

## Axioms

The proofs use only `propext`, `Quot.sound` and `Classical.choice`; `make check-proofs` checks every constant. Chudnovsky's formula is not an axiom here: it is a condition, `chudnovskySum = Real.pi⁻¹`, that stands in the statements of `PiDigits.program` and `PiDigits.exact`, and in no other.

In four theorems the kernel, the small part of Lean that checks every proof, calculates itself (`decide +kernel`). This adds no axiom.

- `PiDigits.check_units`: the comparison of the two numbers for π and for the series, of 1,071 and 1,108 digits, and what follows each of the decimals 0 to 1,000.
- `PiDigits.bits`: `10^97879` is at most `2^325147`.
- `PiDigits.needs_terms`: two bounds for the root of `10005 · 2^320`.
- `PiDigits.fifty`: 50 decimals of π, from sums in units of `1/10^60`.

`PiDigits.thousand` rests on the first of these.

## Statement fidelity

The six headline statements live in `challenge/PiDigitsChallenge.lean` and are signed off by the operator's review of the PR that adds them; `make fidelity LIB=PiDigits` checks that the proofs match them. Mathlib has none of the six, so the challenge has no converse.

These conditions have named counterexamples: `PiDigits.split_needs_cut` for the cut inside a range, `PiDigits.needs_bits` for the number of bits, and `PiDigits.needs_shift` for the bits that are dropped. `PiDigits.needs_terms` shows that the number of terms matters. Four conditions have none, in three groups:

- **Chudnovsky's formula** (`hF`) is a theorem, so it cannot fail. It is a condition because Mathlib has no proof.
- **What follows the last decimal is not below 1/10²⁸ and not above 1 - 1/10²⁸** (`h1` and `h2` of `PiDigits.exact`). No place in π is known where this fails. `PiDigits.cut_needs_room` shows with two other numbers why the step needs it.
- **`D` is at most 1,000** (`hD` of `PiDigits.thousand`). This is how far Lean was made to calculate, and nothing is known to go wrong above it.

A theorem whose conditions contradict each other would say nothing. These do not:

- `PiDigits.split`, `PiDigits.value` and `PiDigits.thousand`: `PiDigits.split_exists` gives triples for every number of terms and every rule of cutting inside the range, `PiDigits.bits` a `w` that is large enough, and `e` may be 0.
- `PiDigits.tail` has no condition.
- `PiDigits.program` and `PiDigits.exact` are about something only if Chudnovsky's formula holds. If it does, the same triples meet their other conditions, and `PiDigits.room_thousand` shows that `h1` and `h2` hold for sizes up to 1,000.

The file `runs_exist.lean.txt` in the evidence directory applies each headline to such a run: `PiDigits.value` and `PiDigits.program` for 2,000 decimals, `PiDigits.exact` and `PiDigits.thousand` for 1,000. For `PiDigits.program` and `PiDigits.exact` the formula stays a condition there. `runs_exist.txt` is what Lean says to it. No gate runs that file.

## Build and test

`make build LIB=PiDigits`, then `make check-proofs LIB=PiDigits` and `make fidelity LIB=PiDigits`.

## References

- D. V. Chudnovsky, G. V. Chudnovsky, Approximations and complex multiplication according to Ramanujan, in: Ramanujan Revisited, Academic Press, 1988, 375-472, ISBN 0-12-058560-X. The series.
- L. Milla, A detailed proof of the Chudnovsky formula with means of basic complex analysis, 2018, arXiv:1809.00533 (https://arxiv.org/abs/1809.00533). A proof on paper of the formula that is assumed here.
- Y. Bertot, L. Rideau, L. Théry, Distant decimals of π: Formal proofs of some algorithms computing them and guarantees of exact computation, Journal of Automated Reasoning, 2017 (https://doi.org/10.1007/s10817-017-9444-2).
- The mathlib Community, The Lean mathematical library, arXiv:1910.09336 (https://arxiv.org/abs/1910.09336).
