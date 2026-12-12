# E: fib, the first project the model proves

- **Date:** 2026-12-11
- **Status:** Draft
- **Requested by:** the operator, 2026-12-11: "Ideally we start proving from the projects in math repo. Obviously some are not possible. Start with the easiest after Euclid."

## Problem

The D3 worker's model, `qwen4:35b-a3b`, now proves Euclid's two theorems through `worker_client.py prove --apply` (`docs/superpowers/specs/2026-12-11-euclid-qwen4/`). Euclid is probably among the most-trained theorems there are, and D3's loop was tuned on those two goals, so it is the lowest bar. The next project should come from the `math` repo, whose projects compute what this repo proves, and should be the easiest one Mathlib supports.

`fib` is that project. Its identities are inductions over Mathlib's `Nat.fib`, Mathlib has each result under a name the citation ban can block, and one of them, `Nat.fib_gcd`, needs a chain of lemmas, so it is a real step up from Euclid. The other `math` projects were ranked in the brainstorm: `sq` is as easy but tied weakly to its project; perfect numbers, amicable pairs and factorial are medium; pi, zeta, e, triangle, descartes and clique are hard; collatz, goldbach and twin primes are open problems.

## Design

### 1. The project and its statements

A project `fib`, library `Fib`, laid out like `euclid`: `fib/Fib.lean`, `fib/Fib/Basic.lean`, `fib/challenge/FibChallenge.lean`, `fib/comparator.json`, `fib/forbidden.json`, `fib/README.md`, `fib/CLAUDE.md` and a rendered `.github/workflows/fib.yml`.

The headline theorems:

```lean
theorem Fib.sum_add_one (n : ℕ) : (∑ k ∈ Finset.range n, Nat.fib k) + 1 = Nat.fib (n + 1)
theorem Fib.coprime_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1))
theorem Fib.fib_gcd (m n : ℕ) : Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n)
```

Mathlib has all three, so the challenge carries a `type_of%` converse of each, with a docstring naming the Mathlib lemma:

```lean
theorem Fib.sum_mathlib_form : type_of% @Nat.fib_succ_eq_succ_sum
theorem Fib.coprime_mathlib_form : type_of% @Nat.fib_coprime_fib_succ
theorem Fib.gcd_mathlib_form : type_of% @Nat.fib_gcd
```

The citation ban lists every Mathlib constant that states one of the results or that `Nat.fib_gcd`'s own proof is built from: `Nat.fib_succ_eq_succ_sum`, `Nat.fib_coprime_fib_succ`, `Nat.gcd_fib_add_self`, `Nat.gcd_fib_add_mul_self`, `Nat.fib_gcd`, `Nat.isStrongDvdSequence_fib` and `Nat.isDvdSequence_fib` from `Mathlib.Data.Nat.Fib.Basic`, and `Int.gcd_fib` and `Int.fib_dvd` from `Mathlib.Data.Int.Fib.Basic`, which would otherwise be a way round through the integers. The `forbidden` mode walks the transitive closure, so a lemma whose proof uses a banned constant is caught too. The recurrences (`Nat.fib_add_two`, `Nat.fib_add`, `Nat.fib_two_mul` and the rest) stay allowed (operator, Section 1): they are the definition and its addition formula, not the results, and banning `Nat.fib_add` would make `fib_gcd` far harder.

Sanity theorems: `Fib.fib_ten : Nat.fib 10 = 55`, `Fib.sum_five : (∑ k ∈ Finset.range 5, Nat.fib k) + 1 = Nat.fib 6`, and `Fib.not_coprime_three_six : ¬ Nat.Coprime (Nat.fib 3) (Nat.fib 6)`, which shows that the `n + 1` in `coprime_succ` matters (2 and 8). No headline has a hypothesis, so there are no counterexamples to carry.

### 2. How the proofs are made

1. The challenge and `forbidden.json` are written first, then `Fib/Basic.lean` with every theorem's statement and a placeholder body of `sorry`. The client replaces the target's body by `sorry` in memory anyway, and the worker tolerates a `sorry` in any other theorem (`worker/pipeline.py` `_build_findings`: "a sibling's sorry never refuses").
2. Each theorem, in file order, goes through `python3 scripts/worker_client.py prove fib <theorem> --apply` against the deployed worker. A proof that cites a theorem still holding `sorry` is refused at the axiom check, so a theorem is proved only after every theorem it may cite; file order (helper lemmas, then each headline, then its converse and sanity theorems) gives that.
3. Every proof body is the model's: the headlines, the converses, the sanity theorems and any helper lemma. The session writes the statements and the file around them, and never a proof.
4. When a theorem stays `open` after two `prove` runs of 8 attempts, the session writes intermediate lemma statements above it in `Fib/Basic.lean` (for `fib_gcd`, a form of `gcd (fib m) (fib (n + m)) = gcd (fib m) (fib n)` and its k-fold form, under the session's own names, since Mathlib's are banned), and the model proves each one, then the theorem. A lemma that stays open is split the same way, to a depth of 3. Past that the session stops and asks the operator; it does not write the proof.
5. The evidence goes to `docs/superpowers/specs/2026-12-11-fib-qwen4/`: the client's JSON output for every `prove` run that closed, named `<theorem>.json`, and `INDEX.txt` listing each theorem with the attempt that closed it, each `open` run, and each helper lemma with "statement by Claude".
6. One PR. `make fidelity`, `make build` and `make check-proofs` gate it like any project; the operator's review of the challenge and `forbidden.json` in that PR is the sign-off.

### 3. Testing

The project carries no new tooling, so no new unit tests. The gates are `make fidelity LIB=Fib`, `make build LIB=Fib`, `make check-proofs` and the README checker's stage 2, which resolves every cell of `fib/README.md` through lake. A model proof that passes `/prove` still has to pass all of them: a `pass` certifies the target only.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Fib` with `srcDir = "fib"` and `globs = ["Fib.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `FibChallenge` that is not in `defaultTargets`, in the same form as the `Euclid` and `EuclidChallenge` entries.
- **R2.** `[PR1]` `fib/challenge/FibChallenge.lean` declares exactly six theorems: `theorem Fib.sum_add_one (n : ℕ) : (∑ k ∈ Finset.range n, Nat.fib k) + 1 = Nat.fib (n + 1)`, `theorem Fib.coprime_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1))`, `theorem Fib.fib_gcd (m n : ℕ) : Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n)`, `theorem Fib.sum_mathlib_form : type_of% @Nat.fib_succ_eq_succ_sum`, `theorem Fib.coprime_mathlib_form : type_of% @Nat.fib_coprime_fib_succ` and `theorem Fib.gcd_mathlib_form : type_of% @Nat.fib_gcd`, each converse with a docstring naming its Mathlib lemma; `fib/comparator.json` names those six in `theorem_names`, with `challenge_module` `FibChallenge`, `solution_module` `Fib` and `permitted_axioms` `propext`, `Quot.sound` and `Classical.choice`.
- **R3.** `[PR1]` `fib/forbidden.json` lists exactly nine constants: `Nat.fib_succ_eq_succ_sum`, `Nat.fib_coprime_fib_succ`, `Nat.gcd_fib_add_self`, `Nat.gcd_fib_add_mul_self`, `Nat.fib_gcd`, `Nat.isStrongDvdSequence_fib` and `Nat.isDvdSequence_fib` with module `Mathlib.Data.Nat.Fib.Basic`, and `Int.gcd_fib` and `Int.fib_dvd` with module `Mathlib.Data.Int.Fib.Basic`.
- **R4.** `[PR1]` `fib/Fib/Basic.lean` declares the six theorems of R2 under the same names with verbatim statements, and the sanity theorems `Fib.fib_ten : Nat.fib 10 = 55`, `Fib.sum_five : (∑ k ∈ Finset.range 5, Nat.fib k) + 1 = Nat.fib 6` and `Fib.not_coprime_three_six : ¬ Nat.Coprime (Nat.fib 3) (Nat.fib 6)`.
- **R5.** `[PR1]` Every theorem body in `fib/Fib/Basic.lean` equals the `proof` field of a JSON file with `"status": "closed"` under `docs/superpowers/specs/2026-12-11-fib-qwen4/`, named `<theorem>.json` after the fully qualified theorem name.
- **R6.** `[PR1]` `docs/superpowers/specs/2026-12-11-fib-qwen4/INDEX.txt` lists every theorem in `fib/Fib/Basic.lean` with the attempt number that closed it and the outcome of every attempt, every `prove` run that ended `open`, and each helper lemma marked "statement by Claude", with the worker rev, the Mathlib rev and the model.
- **R7.** `[PR1]` Any helper lemma in `fib/Fib/Basic.lean` is a `theorem` named `Fib.<name>`, stated above the theorem it serves, at a decomposition depth of at most 3 below a headline.
- **R8.** `[PR1]` `fib/README.md` has the same headings as `euclid/README.md` (What it proves, Quick start, The mathematics, What it rests on, The proof in Lean, From math to Lean, Axioms, Statement fidelity, Build and test, References) and says the proofs were found by `qwen4:35b-a3b` through the worker; `fib/CLAUDE.md` follows `euclid/CLAUDE.md`; `.github/workflows/fib.yml` is the output of `python3 scripts/render_project_files.py --write`; the root `README.md` Projects table has a `fib` row.
- **R9.** `[PR1]` `worker/README.md`'s section "The model as a Lean prover" records, for `fib`, which theorems the model closed unaided, which needed helper lemmas, and the attempt counts, citing `docs/superpowers/specs/2026-12-11-fib-qwen4/`.
- **V1.** `make fidelity LIB=Fib`, `make build LIB=Fib`, `make check-proofs` and `make test` pass at the PR head, and CI is green.
- **V2.** Every JSON under `docs/superpowers/specs/2026-12-11-fib-qwen4/` is the unedited output of a `prove` run against the deployed worker, whose `/health` reported `worker_rev` `b0d3a06b9953421d83abcfce7f050c2470a59e28` at the time.
- **N1.** No proof body in `fib/Fib/Basic.lean` is written or edited by the session; every body arrives through `prove --apply`.
- **N2.** The PR changes nothing under `worker/`, `scripts/` or `euclid/`, apart from the `worker/README.md` section of R9 and the workflow R8 renders.
- **N3.** `fib/forbidden.json` bans none of the recurrences `Nat.fib_add_two`, `Nat.fib_add`, `Nat.fib_two_mul`, `Nat.fib_two_mul_add_one` or `Nat.fib_two_mul_add_two`.
- **N4.** No challenge statement is changed to make a proof or a comparison pass.
