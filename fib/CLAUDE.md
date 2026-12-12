# fib — Claude Code Instructions

Fibonacci identities in Lean 4. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/FibChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- Every proof body arrives through `worker_client.py prove fib <theorem> --apply`; never write one by hand (spec 2026-12-11-fib-qwen4, N1).
- `Fib/Basic.lean` holds the proofs. It must not cite any constant in `forbidden.json`, or anything that reaches one.
- No comment, docstring or statement in `fib/` states a proof method or step (N5).
- Sanity checks are named `theorem`s, never `example`s.
- Import named Mathlib modules only; never `import Mathlib`. Import every module that declares a constant a proof cites, even when another import already brings it in, so a Mathlib reshuffle cannot drop it silently; `public import` only what a statement mentions.
- Gates: `make fidelity LIB=Fib`, `make check-proofs LIB=Fib`.
