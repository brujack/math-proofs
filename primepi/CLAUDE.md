# primepi — Claude Code Instructions

Counting the primes up to x without listing them, in Lean 4: the methods `legendre`, `table`, `meissel` and `lmo` of two programs, each with its own recursion, lists, bounds and, in `lmo`, running count. The order of `table` and the order and running count of `lmo` are those of the Python program; the Rust program goes another way there, which is not covered, so never write that its `lmo` is proved. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/PrimepiChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- Every proof body arrives through `worker_client.py prove primepi <theorem> --engine opus --apply`; never write one by hand (spec 2027-01-01-primepi-design).
- `Primepi/Basic.lean` holds the proofs. Nothing is banned: Mathlib has none of the four headlines. `Primepi.meissel` is Legendre's formula with the lookup rule of the program, not Meissel's formula of 1870; never describe it as that.
- The text of `Primepi/Basic.lean` outside the proof bodies is the spec's `skeleton.lean.txt`, and `verify_prove_journal.py` needs it to be what the engine was sent. Add helper statements only, and import modules under `Mathlib.` by name, never `Mathlib`, `Mathlib.Tactic` or the Archive.
- Sanity checks are named `theorem`s, never `example`s.
- Gates: `make fidelity LIB=Primepi`, `make check-proofs LIB=Primepi`.
