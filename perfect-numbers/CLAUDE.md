# perfect-numbers — Claude Code Instructions

The even perfect numbers, in Lean 4: Euclid and Euler, the Lucas-Lehmer test as a game of squares, the ten up to 10^54, and the whole methods of two programs and a library function that list them. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/PerfectNumbersChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- Every proof body arrives through `worker_client.py prove perfect-numbers <theorem> --engine opus --apply`; never write one by hand (spec 2027-01-01-perfect-numbers-design).
- `PerfectNumbers/Basic.lean` holds the proofs. It must not cite any constant in `forbidden.json`, or anything that reaches one.
- Banned, so that `PerfectNumbers.zero_prime` is this project's own proof: `lucas_lehmer_sufficiency` and `LucasLehmer.order_ineq` in `forbidden.json`, and four more that the file cannot hold, because its check takes only ASCII names: `LucasLehmer.ω_pow_formula`, `LucasLehmer.ω_pow_eq_neg_one`, `LucasLehmer.ω_pow_eq_one` and `LucasLehmer.order_ω`. `bash docs/superpowers/specs/2027-01-01-perfect-numbers/ban.sh.txt` checks all six; run it after any change to a proof. The other direction, `lucas_lehmer_necessity`, is allowed.
- The text of `PerfectNumbers/Basic.lean` outside the proof bodies is the spec's `skeleton.lean.txt`, and `verify_prove_journal.py` needs it to be what the engine was sent. Add helper statements only, and import modules under `Mathlib.` by name, never `Mathlib`, `Mathlib.Tactic` or the Archive.
- Sanity checks are named `theorem`s, never `example`s.
- Gates: `make fidelity LIB=PerfectNumbers`, `make check-proofs LIB=PerfectNumbers`.
