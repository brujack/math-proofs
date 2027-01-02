Tools: Bash, Read, SubagentHandback

The mathematics and its match with the code are right; do not change them. I read `pi.py` and the Rust `lib.rs` at `e51070c3`. The three triple rules, `D/14 + 10` terms, `w`, the dropped bits (counted on `q`, the same number from `t`), the order of the last calculation and the final cut are what the statements say. The committed draft compiles here with no error (pinned Mathlib `fc4f59e5`, 10 s). `#print axioms` on `thousand`, `exact` and `tail` gives only `propext`, `Classical.choice` and `Quot.sound`. All 48 statements and docstrings are equal in draft and skeleton, and the six in the spec equal the skeleton. Both sha256 values are right. `last_term`, `join_units`, the stronger `sum_size` and the stronger `needs_terms` do what their sentences say. Keep the split into two kinds of theorem, and `hF` in the open. All findings below are about sentences, measured against the operator's rule.

## F1.1 "Only if Chudnovsky's formula holds" says the wrong direction

**Defect.** The docstrings of `PiDigits.program` and `PiDigits.exact` begin "**Only if Chudnovsky's formula holds** … the number … is `π` cut off …". The theorems say "if". "Only if" claims that the result fails without the formula, and nothing here proves that.

**Failure.** For `D ≤ 1000` the claim is contradicted in the same file: `PiDigits.thousand` proves the conclusions of both theorems with no `hF`. The operator signs off this sentence in the challenge, and R5 fixes its wording. Line 10 of the spec has it too ("and only if Chudnovsky's formula holds").

**Smallest fix.** "**If Chudnovsky's formula holds**", or "**Chudnovsky's formula is assumed**", which pairs with "is not assumed" in the other two. Change the two docstrings, line 10 and R5.

## F1.2 Four headline docstrings say that `PiDigits.bits` proves something about the programs' `w`; it does not, and N1 forbids the claim

**Defect.** `value`, `program`, `exact` and `thousand` say "`PiDigits.bits` shows that the programs' `w` is [large enough], for sizes up to 4294967295 decimals". The docstring of `bits` and sections 2 and 4 say the same. `PiDigits.bits` proves it for a `w` that meets `D * 7480317065143154 / 2 ^ 51 + 99 ≤ w`. That the programs' 64-bit product gives such a `w` is, in section 4's own words, "not proved".

**Failure.** N1 says that no docstring claims "that the 64-bit product is never too low". These docstrings need that claim to be true, so the challenge breaks N1 as written. The point matters, because the product does fall short at larger sizes. I ran Python's formula and 60-digit decimals at `D` = 10899783817960713:

| Quantity | Value |
| -------- | ----- |
| `int(d*3.3219280948873626)+100` | 36208298093082428 |
| exact product, rounded down, plus 100 | 36208298093082435 |
| needed for `hw` | above 36208298093082429.06 |

Below 2^32 I found no shortfall in 300,000 random sizes, which agrees with the spec. So the claim is very likely true there, but it is not what the theorem shows.

**Smallest fix.** One clause in the four headline docstrings and in `bits`, for example: "`PiDigits.bits` shows this up to 4294967295 decimals for the `w` that the programs calculate, if their 64-bit product is at most 1 too low, which is tested and not proved". Adjust R5 to match. No statement changes.

## F1.3 R10, R11 and R16 prescribe a claim about π with no upper size

**Defect.** R9 gives the limit of 4,294,967,295 decimals. R10 (the project's `CLAUDE.md`), R11 (the root README row) and R16 (the first sentences of the audit page) prescribe the sentence without it: "above that, if the formula holds, at most 1 off in the last place, and exact unless …". Section 2, "Cut off after `D` decimals", also leaves it out.

**Failure.** Python has no largest size. At the size in F1.2 its `w` fails `hw`, so no theorem covers it, and the prescribed sentence does. R10 then says that the project claims "this and no more", which makes the sentence without a limit the rule for later writers. N1 does not catch it.

**Smallest fix.** Put "up to 4,294,967,295 decimals" into the sentence in R10, R11, R16 and section 2, and add "any claim about a larger size" to N1.

## F1.4 The docstrings about π do not say that the number is the programs' by reading, not by proof

**Defect.** `program`, `exact` and `thousand` say "the whole number that Python … and Rust turn into text for `D` decimals is …". They do not say that the three rules, the number of terms, `e` and the last calculation were read from the source. `program` and `exact` do not mention `R`, `D / 14 + 10` or `e` at all.

**Failure.** The spec's opening and R9 disclose this, but the challenge file does not, and that file is what the operator signs. N1 forbids a docstring that claims anything about "the programs' code". Read alone, these three claim that the code is proved. R16 also lists only "triples, `w` and `e`" as taken from the code, and leaves out the number of terms and the last calculation, which R9 includes.

**Smallest fix.** One sentence in `value`, `program`, `exact` and `thousand`: "That the programs calculate this number was read in their code and tested; it is not proved." Ask for it in R5, and make R16's list equal to R9's.

## Smaller items

- F1.5 The docstring of `PiDigits.tail` says that after `N` terms the sum "lies between the last two partial sums". The theorem puts it between the sum of `N` terms and the sum of `N + 1` terms, and for `N = 0` there are no "last two". Say "between this partial sum and the next one". It is a headline, so fix it before the sign-off.
- F1.6 Section 4, "Above 1,000 decimals everything about π hangs on `hF`", says too little. `PiDigits.value` with `PiDigits.formula_thousand` bounds the distance to π at every covered size without `hF`. "Every claim that this project makes about the last places hangs on `hF`" is right. No new theorem is needed.

Checked and left alone:
- "outside these bounds only when the next 28 digits of `π` are all 0 or all 9" is exactly right at both ends.
- The counts 48, 42 and 33, the list of seven `decide +kernel` theorems and the proof-length table agree with the files.
- The fallback and chunk paths in Python are covered by `hR`.
- I did not rerun `check.py.txt`, the Rust build, `make fidelity` or the three external kernels.

There is no earlier external round, so there are no `Author response` rows to answer.

F1.1 to F1.5 must be fixed before PR1, because they are in the challenge text or in the requirements that fix the public text; a later change would need a new sign-off. They change docstrings, so the skeleton and draft sha256 values in section 9 change too. None touches a statement, a proof or the design. Another round is not worth running: compare the edited docstrings with the fixes above, and compile the draft once more.

Recommend: stop
