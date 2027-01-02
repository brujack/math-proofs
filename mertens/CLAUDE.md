# mertens — Claude Code Instructions

The Mertens function of two programs, in Lean 4: the line for y, the fast way with a table and in pieces, both sieves, and the two walks that find where M(n)/√n is highest and lowest. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/MertensChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- Every proof body arrives through `worker_client.py prove mertens <theorem> --engine opus --apply`; never write one by hand (spec 2027-01-01-mertens-design).
- `Mertens/Basic.lean` holds the proofs.
- Nothing is banned. `ArithmeticFunction.sum_Ioc_mul_eq_sum_sum` nearly gives `Mertens.line`, and it is allowed.
- The text of `Mertens/Basic.lean` outside the proof bodies is the spec's `skeleton.lean.txt`, and `verify_prove_journal.py` needs it to be what the engine was sent. Add helper statements only, and import modules under `Mathlib.` by name, never `Mathlib`, `Mathlib.Tactic` or the Archive.
- Sanity checks are named `theorem`s, never `example`s.
- Gates: `make fidelity LIB=Mertens`, `make check-proofs LIB=Mertens`.
