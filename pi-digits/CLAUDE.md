# pi-digits — Claude Code Instructions

The digits of π, in Lean 4: the splitting of Chudnovsky's series, its error, the last calculation in whole numbers, and the cut after `D` decimals. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- **Two kinds of theorem.** `PiDigits.thousand` does not assume Chudnovsky's formula: up to 1,000 decimals the number is exactly π cut off. `PiDigits.program` and `PiDigits.exact` assume it (`hF : chudnovskySum = Real.pi⁻¹`; Mathlib states it without a proof): then, up to 4,294,967,295 decimals, the number is at most 1 off in the last place, and exact unless the next 28 digits of π are all 0 or all 9. `PiDigits.split`, `PiDigits.tail` and `PiDigits.value` do not assume it and say nothing about π. Never write "the programs print π", and never "nothing is assumed": the rules for the triples, the number of terms, `w`, `e` and the last calculation were read in the programs' code and tested, not proved. Claim nothing about a larger size.
- The library is `PiDigits` and the directory `pi-digits`, not `Pi` and `pi`: Mathlib has its own namespace `Pi`, and the layout checker wants both names alike.
- `challenge/PiDigitsChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass. Nothing is banned. If Mathlib proves the formula, that theorem removes the assumption and must not be banned.
- Every proof body arrives through `worker_client.py prove pi-digits <theorem> --engine opus --apply`; never write one by hand (spec 2027-01-01-pi-design).
- The text of `PiDigits/Basic.lean` outside the proof bodies is the spec's `skeleton.lean.txt`, and `verify_prove_journal.py` needs it to be what the engine was sent. Add helper statements only, and import modules under `Mathlib.` by name, never `Mathlib`, `Mathlib.Tactic` or the Archive. `bash docs/superpowers/specs/2027-01-01-pi/inputs.sh.txt` checks the imports, and the challenge against the skeleton.
- The theorems with calculations by the kernel stand last in the file, because every check of a later theorem repeats them.
- Sanity checks are named `theorem`s, never `example`s.
- Gates: `make fidelity LIB=PiDigits`, `make check-proofs LIB=PiDigits`.
