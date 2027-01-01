# factorial — Claude Code Instructions

The prime swing method for n!, in Lean 4: the swing formula, the size of its factors, the sieves of the Rust and Python programs, and each whole method. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/FactorialChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- Every proof body arrives through `worker_client.py prove factorial <theorem> --engine opus --apply`; never write one by hand (spec 2027-01-01-factorial-design).
- `Factorial/Basic.lean` holds the proofs. It must not cite any constant in `forbidden.json`, or anything that reaches one.
- Banned: `Nat.pow_factorization_choose_le`, `Nat.factorization_choose_le_log` and `Nat.factorization_add_factorization_choose_le_log`, so that `Factorial.share` is not read off the binomial coefficient. Legendre's formula, `Nat.factorization_factorial`, is allowed.
- The text of `Factorial/Basic.lean` outside the proof bodies is the spec's `skeleton.lean.txt`, and `verify_prove_journal.py` needs it to be what the engine was sent. Add helper statements only, and import named modules only, never `Mathlib` or `Mathlib.Tactic`.
- Sanity checks are named `theorem`s, never `example`s.
- Gates: `make fidelity LIB=Factorial`, `make check-proofs LIB=Factorial`.
