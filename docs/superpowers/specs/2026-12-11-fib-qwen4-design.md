# E: fib, the first project the model proves

- **Date:** 2026-12-11
- **Status:** Draft
- **Requested by:** the operator, 2026-12-11: "Ideally we start proving from the projects in math repo. Obviously some are not possible. Start with the easiest after Euclid."

## Problem

The D3 worker's model, `qwen4:35b-a3b`, now proves Euclid's two theorems through `worker_client.py prove --apply` (`docs/superpowers/specs/2026-12-11-euclid-qwen4/`, on master once the Euclid PR, branch `feat/euclid-qwen4-proof`, merges; this spec's work starts after that merge). Euclid is probably among the most-trained theorems there are, and D3's loop was tuned on those two goals, so it is the lowest bar. The next project should come from the `math` repo, whose projects compute what this repo proves, and should be the easiest one Mathlib supports.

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
2. Each theorem, in file order, goes through `python3 scripts/worker_client.py prove fib <theorem> --apply` against the deployed worker. A proof that cites a theorem still holding `sorry` is refused at the axiom check, so a theorem is proved only after every theorem it may cite. The order runs easy to hard (operator, 2026-12-11: "We do from easy to hard"): `sum_add_one`, its converse and `sum_five`; `coprime_succ`, its converse and `not_coprime_three_six`; then any helper lemmas, `fib_gcd` and its converse; `fib_ten` first, as a warm-up.
3. Every proof body is the model's: the headlines, the converses, the sanity theorems and any helper lemma. The session writes the statements and the file around them, and never a proof.
4. When a theorem stays `open` after two `prove` runs of 8 attempts (an unaided measurement, recorded whatever follows), the session writes intermediate lemma statements above it in `Fib/Basic.lean` (for `fib_gcd`, a form of `gcd (fib m) (fib (n + m)) = gcd (fib m) (fib n)` and its k-fold form, under the session's own names, since Mathlib's are banned), and the model proves each one, then the theorem. A lemma that stays open is split the same way, to a depth of 3. Past that the session stops and asks the operator; it does not write the proof.
5. The evidence goes to `docs/superpowers/specs/2026-12-11-fib-qwen4/`, written by one runner script kept there as `run.sh.txt` (it runs from the session scratchpad and is not repository tooling, so it stays out of `scripts/`). For each `prove` run, open or closed, the runner saves the client's stdout unedited as `<theorem>-<n>.json` (n counting from 1 per theorem), the output of `worker_client.py health` taken just before the run as `<theorem>-<n>.health.json`, and one line `<theorem> <n> rc=<rc> start=<UTC ISO time> end=<UTC ISO time>` appended to `runs.txt`. `INDEX.txt` points at those files: per theorem, which run closed it and at which attempt, and each helper lemma marked "statement by Claude" with the theorem it serves and its depth. It transcribes no attempt log.
6. Attribution. The gates check a proof, not who wrote it, and every file in the evidence directory is written by the session. The independent record is the worker host's journal: `lean_worker.py` writes one line per `/prove` attempt (`prove attempt=<n> outcome=<outcome> completion_tokens=<t> wall_s=<s> ...`). Before merge the operator compares every JSON's `log` entries (attempt, outcome, completion_tokens, wall_s) with `journalctl -u lean-worker` on the worker host over the `start`..`end` window of `runs.txt` (V3). The proper fix, a client that writes the evidence itself stamped with `/health` and a worker that logs a sha256 of each closed proof, is a Backlog row, out of scope here (N2).
7. What the README may claim. Per theorem, `fib/README.md` and `worker/README.md` say either "proved by `qwen4:35b-a3b` unaided" or "proved by `qwen4:35b-a3b` with <k> helper statements by Claude, to depth <d>", and when a helper's statement matches a banned Mathlib lemma's statement up to names, they say that too. A theorem closed only through helpers that each closed at attempt 1 with a one-tactic body is reported as the session's decomposition, not as a model proof of the headline.
8. One PR. `make fidelity`, `make build` and `make check-proofs` gate it like any project; the operator's review of the challenge and `forbidden.json` in that PR is the sign-off.

### 3. Testing

The project carries no new tooling, so no new unit tests. The gates are `make fidelity LIB=Fib`, `make build LIB=Fib`, `make check-proofs` and the README checker's stage 2, which resolves every cell of `fib/README.md` through lake. A model proof that passes `/prove` still has to pass all of them: a `pass` certifies the target only.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Fib` with `srcDir = "fib"` and `globs = ["Fib.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `FibChallenge` that is not in `defaultTargets`, in the same form as the `Euclid` and `EuclidChallenge` entries.
- **R2.** `[PR1]` `fib/challenge/FibChallenge.lean` declares exactly six theorems: `theorem Fib.sum_add_one (n : ℕ) : (∑ k ∈ Finset.range n, Nat.fib k) + 1 = Nat.fib (n + 1)`, `theorem Fib.coprime_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1))`, `theorem Fib.fib_gcd (m n : ℕ) : Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n)`, `theorem Fib.sum_mathlib_form : type_of% @Nat.fib_succ_eq_succ_sum`, `theorem Fib.coprime_mathlib_form : type_of% @Nat.fib_coprime_fib_succ` and `theorem Fib.gcd_mathlib_form : type_of% @Nat.fib_gcd`, each converse with a docstring naming its Mathlib lemma; `fib/comparator.json` names those six in `theorem_names`, with `challenge_module` `FibChallenge`, `solution_module` `Fib` and `permitted_axioms` `propext`, `Quot.sound` and `Classical.choice`.
- **R3.** `[PR1]` `fib/forbidden.json` lists exactly nine constants: `Nat.fib_succ_eq_succ_sum`, `Nat.fib_coprime_fib_succ`, `Nat.gcd_fib_add_self`, `Nat.gcd_fib_add_mul_self`, `Nat.fib_gcd`, `Nat.isStrongDvdSequence_fib` and `Nat.isDvdSequence_fib` with module `Mathlib.Data.Nat.Fib.Basic`, and `Int.gcd_fib` and `Int.fib_dvd` with module `Mathlib.Data.Int.Fib.Basic`.
- **R4.** `[PR1]` `fib/Fib/Basic.lean` declares the six theorems of R2 under the same names with verbatim statements, and the sanity theorems `Fib.fib_ten : Nat.fib 10 = 55`, `Fib.sum_five : (∑ k ∈ Finset.range 5, Nat.fib k) + 1 = Nat.fib 6` and `Fib.not_coprime_three_six : ¬ Nat.Coprime (Nat.fib 3) (Nat.fib 6)`.
- **R5.** `[PR1]` Every theorem body in `fib/Fib/Basic.lean` equals, after `strip()`, the `proof` field of a JSON file with `"status": "closed"` under `docs/superpowers/specs/2026-12-11-fib-qwen4/`, named `<theorem>-<n>.json` after the fully qualified theorem name and the run number.
- **R6.** `[PR1]` `docs/superpowers/specs/2026-12-11-fib-qwen4/` holds, for every `prove` run against `fib`, open or closed, `<theorem>-<n>.json`, `<theorem>-<n>.health.json` and a `runs.txt` line `<theorem> <n> rc=<rc> start=<UTC ISO time> end=<UTC ISO time>`; it holds the runner as `run.sh.txt`; and `INDEX.txt` names, per theorem, the run and attempt that closed it, and each helper lemma marked "statement by Claude" with the theorem it serves and its depth.
- **R7.** `[PR1]` Any helper lemma in `fib/Fib/Basic.lean` is a `theorem` named `Fib.<name>`, stated above the theorem it serves, at a decomposition depth of at most 3 below a headline.
- **R8.** `[PR1]` `fib/README.md` has the same headings as `euclid/README.md` (What it proves, Quick start, The mathematics, What it rests on, The proof in Lean, From math to Lean, Axioms, Statement fidelity, Build and test, References) and says the proofs were found by `qwen4:35b-a3b` through the worker; `fib/CLAUDE.md` follows `euclid/CLAUDE.md`; `.github/workflows/fib.yml` is the output of `python3 scripts/render_project_files.py --write`; the root `README.md` Projects table has a `fib` row.
- **R9.** `[PR1]` `worker/README.md`'s section "The model as a Lean prover" and `fib/README.md` state for each headline either "unaided" or "with <k> helper statements by Claude, to depth <d>", the run and attempt that closed it, and, for a helper whose statement matches a banned Mathlib lemma up to names, that match; they cite `docs/superpowers/specs/2026-12-11-fib-qwen4/`.
- **V1.** `make fidelity LIB=Fib`, `make build LIB=Fib`, `make check-proofs` and `make test` pass at the PR head, and CI is green.
- **V2.** Every `<theorem>-<n>.health.json` reports `worker_rev` `b0d3a06b9953421d83abcfce7f050c2470a59e28`, and every JSON under `docs/superpowers/specs/2026-12-11-fib-qwen4/` is the unedited output of a `prove` run against the deployed worker, whose `/health` reported `worker_rev` `b0d3a06b9953421d83abcfce7f050c2470a59e28` at the time.
- **V3.** Before merge the operator compares the `log` entries (attempt, outcome, completion_tokens, wall_s) of every `<theorem>-<n>.json` with the `prove attempt=` lines of `journalctl -u lean-worker` on the worker host over that run's `runs.txt` window, and finds every entry there.
- **N1.** No proof body in `fib/Fib/Basic.lean` is written or edited by the session; every body arrives through `prove --apply`.
- **N2.** The PR changes nothing under `worker/`, `scripts/` or `euclid/`, apart from the `worker/README.md` section of R9 and the workflow R8 renders.
- **N3.** `fib/forbidden.json` bans none of the recurrences `Nat.fib_add_two`, `Nat.fib_add`, `Nat.fib_two_mul`, `Nat.fib_two_mul_add_one` or `Nat.fib_two_mul_add_two`.
- **N4.** No challenge statement is changed to make a proof or a comparison pass.

## Multi-Lens Review

Reviewed at commit: `15c6ac3` (round 1, before revision)

### Goal-Fit

Finding: Nothing in the design could tell a model proof from one the session wrote: R5, V2 and N1 rest on files the session writes, and the prove result carries no `worker_rev`. Most of the step up from Euclid is `fib_gcd` alone; the other headlines are one-line inductions. The Euclid evidence path cited in the Problem section is not on master. Premise checked: the nine banned names (plus the `fib_dvd` alias the closure walk catches) cover every Mathlib route; the worker tolerates a `sorry` sibling in the same module.
Assumption: that `qwen4:35b-a3b` closes `Fib.fib_gcd` unaided or with at most Mathlib's two lemmas as helpers within 2×8 attempts per level; otherwise the project measures the session's decomposition. Settled by running `prove fib Fib.fib_gcd` unaided twice.
Disposition: Addressed (operator, 2026-12-11: "Yes"): V3 adds the worker journal as an independent record (§2.6), with a Backlog row for client-written evidence and a proof hash in the journal; §2.7 and R9 qualify the README's claim per theorem; the Problem section notes the Euclid PR dependency. The unaided `fib_gcd` probe was not adopted: the operator ordered the work easy to hard ("We do from easy to hard"), and §2.4's two unaided runs measure the same thing in order.

### Ergonomics

Finding: §2.5 and R5 kept only the closing run's JSON, while R6 required every attempt and every open run in INDEX.txt, so hand transcription of 15 to 25 runs was the only way to satisfy it. R5's "equals the `proof` field" fails on a correct splice, since `apply_proof` strips the reply. V2 could not be falsified. Premise checked against the pinned Mathlib: all nine banned constants and five N3 recurrences exist.
Assumption: that the model closes `Fib.fib_gcd` and its helpers within depth 3 without the session writing a proof; settled by three runs on the first helper.
Disposition: Addressed (operator, 2026-12-11: "Yes"): every run is kept as `<theorem>-<n>.json` with its `health` output and a `runs.txt` line, written by `run.sh.txt`; INDEX.txt points and transcribes nothing (R6); R5 compares after `strip()`; V2 reads the saved `health` files.

### Risk

Finding: The attribution evidence can be forged and nothing would catch it; the worker keeps no copy of the proof text, so the journal is the only independent record. Premise checked: the citation ban is sound (only the nine names, plus `Nat.fib_dvd` and the private `Int.fib_natCast_dvd`, which the type-and-value closure walk catches; no `@[simp]` back route); statements correct at `n = 0` and `m = 0`.
Assumption: that if `fib_gcd` needs helpers, they are about as coarse as the two named in §2.4; near-one-line helpers would mean the session wrote the proof's structure. Settled by the count and depth of "statement by Claude" helpers in the final INDEX.txt.
Disposition: Addressed (operator, 2026-12-11: "Yes"): V3 (journal comparison, measured to work on the Euclid runs of 2026-12-11: five `prove attempt=` lines match their JSON entries field for field); §2.7 and R9 report helpers per theorem and call a chain of one-tactic, attempt-1 helpers the session's decomposition.

### Adversarial Spec Review (comparison/judge designs only)

N/A — spec has no comparison/evaluator/ambiguous-criteria trigger.
