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
2. Each theorem, in file order, goes through `python3 scripts/worker_client.py prove fib <theorem> --apply` against the deployed worker, so file order is run order. A proof that cites a theorem still holding `sorry` is refused at the axiom check, so a theorem is proved only after every theorem it may cite. The file runs easy to hard (operator, 2026-12-11: "We do from easy to hard"): `fib_ten`; `sum_add_one`, `sum_mathlib_form`, `sum_five`; `coprime_succ`, `coprime_mathlib_form`, `not_coprime_three_six`; any helper lemmas, then `fib_gcd` and `gcd_mathlib_form`.
3. Every proof body is the model's: the headlines, the converses, the sanity theorems and any helper lemma. The session writes the statements and the file around them, and never a proof.
4. When a theorem stays `open` after two `prove` runs of 8 attempts (an unaided measurement, recorded whatever follows), the session writes intermediate lemma statements above it in `Fib/Basic.lean` (for `fib_gcd`, a form of `gcd (fib m) (fib (n + m)) = gcd (fib m) (fib n)` and its k-fold form, under the session's own names, since Mathlib's are banned), and the model proves each one, then the theorem. A lemma that stays open is split the same way, to a depth of 3. Past that the session stops and asks the operator; it does not write the proof.
5. The evidence goes to `docs/superpowers/specs/2026-12-11-fib-qwen4/`, written by one runner script kept there as `run.sh.txt` (it runs from the session scratchpad and is not repository tooling, so it stays out of `scripts/`). For each `prove` run, open or closed, the runner saves the client's stdout unedited as `<theorem>-<n>.json` (n counting from 1 per theorem), the module text the client sends for that run (the target's file with its body replaced by `sorry`, exactly as in the request) as `<theorem>-<n>.module.lean`, and appends one line `<theorem> <n> rc=<rc> start=<UTC ISO time> end=<UTC ISO time>` to `runs.txt`. Every `prove` run against `fib` goes through the runner, so `runs.txt` is the complete list. `INDEX.txt` points at those files: per theorem, which run closed it and at which attempt, and each helper lemma marked "statement by Claude" with the theorem it serves and its depth. It transcribes no attempt log.
6. Attribution (operator, 2026-12-11: full binding). The gates check a proof, not who wrote it, and every file in the evidence directory is written by the session. The independent record is the worker host's journal. PR1 (§3) makes each `prove attempt=` line bind the theorem, the model's output and the model's input: `target=<theorem>`, `proof_sha256=<hex>` and `module_sha256=<hex>`. The journal is not out of the session's reach: the account sessions use on the worker host has passwordless sudo (measured 2026-12-11: `ssh -o BatchMode=yes workstation 'sudo -n true'` printed `NOPASSWD`), so root could rewrite it. The operator accepted that (2026-12-11: "Accept root, record it"). The binding below therefore catches mistakes and any forgery short of root on the worker host, and the README says so (R9, V4). The evidence directory carries `verify.sh.txt`, which the operator runs once before merge (V3). It reads `journalctl -u lean-worker -o short-iso-precise` on the worker host from PR1's first `listening` line to the present and prints one `<theorem> <n> ok|MISMATCH <reason>` line per `runs.txt` line, one `final <theorem> ok|MISMATCH` line per theorem in `Fib/Basic.lean`, and one `completeness ok|MISMATCH` line:
   - Runs are matched to the journal by order, not by time: the worker serves one `/prove` job at a time, so the k-th `POST /prove` line at or after the first run's `start` closes the k-th `runs.txt` run, and the `prove attempt=` lines since the previous `POST /prove` line are that run's attempts. Times are only a coarse bound (both hosts are NTP-synchronised, measured 0.25 s apart including the ssh connect).
   - A run is `ok` when its attempt lines equal its JSON's `log` entries (attempt, outcome, completion_tokens, wall_s), every line's `target` is the run's theorem, every line's `proof_sha256` is the sha256 of that entry's `proof`, and every line's `module_sha256` is the sha256 of `<theorem>-<n>.module.lean`. Journal fields are read with shell-word splitting, since `target` is shell-quoted.
   - A `final` line is `ok` when the journal holds an `outcome=pass target=<theorem> proof_sha256=<h>` line where `<h>` is the sha256 of the theorem's body as it stands in `Fib/Basic.lean`, so the JSON's top-level `proof` is outside the trust path.
   - Each module snapshot, with every proof body masked to `sorry` (bodies located the way the client locates a target, with `scripts/CheckProofs.lean`'s `locate` mode in bwrap), equals the final `Fib/Basic.lean` with the same masking, restricted to the declarations the snapshot holds; and every non-target body in a snapshot is `sorry` or has a journal `outcome=pass` line for its theorem with its sha256. So between runs the module changes only by model proofs and by added declarations, and every comment and docstring the model saw is in the final file, where the operator reviews it (N5).
   - Completeness is `ok` when no `prove attempt=` line with a `target` starting `Fib.` falls outside a matched run, the number of `POST /prove` lines from the first run's `start` to the last run's `end` that carry `Fib.` attempts equals the number of `runs.txt` lines, and no `listening` line falls inside a run. A `listening` line between runs is allowed when its `worker_rev` is PR1's merge commit or a descendant of it.
   - A run that fails for a recorded cause (client timeout or interrupt, a 503 from the connection cap, a restart inside the run) prints `MISMATCH <cause>`; it stays in `runs.txt`, counts as an `open` run for §2.4 and R9, and the operator decides whether it blocks the merge. An empty client output is read as an empty `log`.
7. What the README may claim. Per theorem, `fib/README.md` and `worker/README.md` say either "proved by `qwen4:35b-a3b` unaided" or "proved by `qwen4:35b-a3b` with <k> helper statements by Claude, to depth <d>", with each helper's closing attempt, and when a helper's statement matches a banned Mathlib lemma's statement up to names, they say that too. The reader judges from those numbers how much of the structure was the session's.
8. Two PRs. PR1 is the worker change of §3, deployed by terraform_ansible before any `fib` run. PR2 is the project: `make fidelity`, `make build` and `make check-proofs` gate it like any project, and the operator's review of the challenge and `forbidden.json` in that PR is the sign-off.

### 3. PR1: the journal binds the theorem, the output and the input

`worker/lean_worker.py` logs one line per `/prove` attempt. PR1 adds three fields to it: `target=<the request's theorem>`, `proof_sha256=<sha256 of the attempt's proof, UTF-8, as it appears in the attempt's log entry>` (or `none` when the attempt produced no proof), and `module_sha256=<sha256 of the request's text for the target's module, UTF-8, as received>`. Nothing else about the worker changes. The deploy follows `worker/DEPLOY.md`: a role PR in terraform_ansible bumps the pin to PR1's merge commit, and its `/health` must report that `worker_rev` before the first `fib` run. PR2's `worker/README.md` edit (R9) is also under DEPLOY.md's bump trigger; that bump follows PR2's merge, after V3, and changes nothing the evidence depends on.

### 4. Testing

PR1 is tested in `tests/test_worker_service.py` (shard `worker-service`): the journal line of a passing attempt, a refused attempt and an attempt with no proof carries the right `target`, `proof_sha256` and `module_sha256`. PR2 carries no new tooling, so no new unit tests. The gates are `make fidelity LIB=Fib`, `make build LIB=Fib`, `make check-proofs` and the README checker's stage 2, which resolves every cell of `fib/README.md` through lake. A model proof that passes `/prove` still has to pass all of them: a `pass` certifies the target only.

## Requirements

- **R1.** `[PR2]` `lakefile.toml` declares a `[[lean_lib]]` named `Fib` with `srcDir = "fib"` and `globs = ["Fib.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `FibChallenge` that is not in `defaultTargets`, in the same form as the `Euclid` and `EuclidChallenge` entries.
- **R2.** `[PR2]` `fib/challenge/FibChallenge.lean` declares exactly six theorems: `theorem Fib.sum_add_one (n : ℕ) : (∑ k ∈ Finset.range n, Nat.fib k) + 1 = Nat.fib (n + 1)`, `theorem Fib.coprime_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1))`, `theorem Fib.fib_gcd (m n : ℕ) : Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n)`, `theorem Fib.sum_mathlib_form : type_of% @Nat.fib_succ_eq_succ_sum`, `theorem Fib.coprime_mathlib_form : type_of% @Nat.fib_coprime_fib_succ` and `theorem Fib.gcd_mathlib_form : type_of% @Nat.fib_gcd`, each converse with a docstring naming its Mathlib lemma; `fib/comparator.json` names those six in `theorem_names`, with `challenge_module` `FibChallenge`, `solution_module` `Fib` and `permitted_axioms` `propext`, `Quot.sound` and `Classical.choice`.
- **R3.** `[PR2]` `fib/forbidden.json` lists exactly nine constants: `Nat.fib_succ_eq_succ_sum`, `Nat.fib_coprime_fib_succ`, `Nat.gcd_fib_add_self`, `Nat.gcd_fib_add_mul_self`, `Nat.fib_gcd`, `Nat.isStrongDvdSequence_fib` and `Nat.isDvdSequence_fib` with module `Mathlib.Data.Nat.Fib.Basic`, and `Int.gcd_fib` and `Int.fib_dvd` with module `Mathlib.Data.Int.Fib.Basic`.
- **R4.** `[PR2]` `fib/Fib/Basic.lean` declares the six theorems of R2 under the same names with verbatim statements, and the sanity theorems `Fib.fib_ten : Nat.fib 10 = 55`, `Fib.sum_five : (∑ k ∈ Finset.range 5, Nat.fib k) + 1 = Nat.fib 6` and `Fib.not_coprime_three_six : ¬ Nat.Coprime (Nat.fib 3) (Nat.fib 6)`, in this file order: `fib_ten`, `sum_add_one`, `sum_mathlib_form`, `sum_five`, `coprime_succ`, `coprime_mathlib_form`, `not_coprime_three_six`, any helper lemmas, `fib_gcd`, `gcd_mathlib_form`.
- **R5.** `[PR2]` Every theorem body in `fib/Fib/Basic.lean` equals, after `strip()`, the `proof` field of a JSON file with `"status": "closed"` under `docs/superpowers/specs/2026-12-11-fib-qwen4/`, named `<theorem>-<n>.json` after the fully qualified theorem name and the run number.
- **R6.** `[PR2]` `docs/superpowers/specs/2026-12-11-fib-qwen4/` holds, for every `prove` run against `fib`, open or closed, `<theorem>-<n>.json`, `<theorem>-<n>.module.lean` and a `runs.txt` line `<theorem> <n> rc=<rc> start=<UTC ISO time> end=<UTC ISO time>`; it holds the runner as `run.sh.txt` and the checker of V3 as `verify.sh.txt`; and `INDEX.txt` names, per theorem, the run and attempt that closed it, and each helper lemma marked "statement by Claude" with the theorem it serves and its depth.
- **R7.** `[PR2]` Any helper lemma in `fib/Fib/Basic.lean` is a `theorem` named `Fib.<name>`, stated above the theorem it serves, at a decomposition depth of at most 3 below a headline.
- **R8.** `[PR2]` `fib/README.md` has the same headings as `euclid/README.md` (What it proves, Quick start, The mathematics, What it rests on, The proof in Lean, From math to Lean, Axioms, Statement fidelity, Build and test, References) and says the proofs were found by `qwen4:35b-a3b` through the worker; `fib/CLAUDE.md` follows `euclid/CLAUDE.md`; `.github/workflows/fib.yml` is the output of `python3 scripts/render_project_files.py --write`; the root `README.md` Projects table has a `fib` row.
- **R9.** `[PR2]` `worker/README.md`'s section "The model as a Lean prover" and `fib/README.md` state for each headline either "unaided" or "with <k> helper statements by Claude, to depth <d>", the run and attempt that closed it, and, for a helper whose statement matches a banned Mathlib lemma up to names, that match; they cite `docs/superpowers/specs/2026-12-11-fib-qwen4/`.
- **R10.** `[PR1]` `worker/lean_worker.py`'s per-attempt journal line reads `prove attempt=<n> outcome=<outcome> completion_tokens=<t> wall_s=<s> target=<theorem> proof_sha256=<hex> module_sha256=<hex2> lookup=<lookup> names=<names> lookup_s=<s>`, where `<theorem>` is the request's theorem, shell-quoted, and `<hex>` is the lowercase 64-hex sha256 of the attempt log entry's `proof` encoded as UTF-8, or `none` when that `proof` is null, and `<hex2>` is the lowercase 64-hex sha256 of the request's `files` entry for the target's module, encoded as UTF-8.
- **R11.** `[PR1]` `tests/test_worker_service.py` checks the R10 line for a passing attempt, a refused attempt and an attempt whose `proof` is null, asserting `target`, `proof_sha256` and `module_sha256` against values computed in the test.
- **R12.** `[PR1]` `worker/README.md`'s "The `/prove` log" section documents the three new fields.
- **V1.** `make fidelity LIB=Fib`, `make build LIB=Fib`, `make check-proofs` and `make test` pass at the PR head, and CI is green.
- **V2.** Before the first `fib` run, the deployed worker's `/health` reports `worker_rev` equal to PR1's merge commit.
- **V3.** Before PR2 merges, the operator runs `verify.sh.txt` and every line it prints is `ok`: one per `runs.txt` line, one `final` line per theorem in `fib/Fib/Basic.lean`, and `completeness ok`; any `MISMATCH <cause>` line is accepted or refused by the operator in writing in the PR.
- **V4.** `fib/README.md` and `worker/README.md` state that the journal V3 reads is reachable by root through the account sessions use on the worker host, which has passwordless sudo (operator decision, 2026-12-11), so attribution rests on V3 plus the operator's review, not on a record the session cannot touch.
- **N1.** No final proof body in `fib/Fib/Basic.lean` is written or edited by the session; every final body arrives through `prove --apply`, and the session writes only statements and `sorry` placeholders.
- **N2.** PR1 changes only `worker/lean_worker.py`, `tests/test_worker_service.py` and `worker/README.md`. PR2 changes nothing under `worker/`, `scripts/` or `euclid/`, apart from the `worker/README.md` section of R9.
- **N3.** `fib/forbidden.json` bans none of the recurrences `Nat.fib_add_two`, `Nat.fib_add`, `Nat.fib_two_mul`, `Nat.fib_two_mul_add_one` or `Nat.fib_two_mul_add_two`.
- **N4.** No challenge statement is changed to make a proof or a comparison pass.
- **N5.** No comment, docstring or statement in `fib/` sent to the model states a proof method or a proof step; helper lemma statements are the one exception, each disclosed under R6 and R9.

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

### Round 2

Reviewed at commit: `dea7559` (after the round-1 revision)

#### Goal-Fit (round 2)

Finding: V3 checked one direction only (every saved entry is in the journal), so dropped runs went unseen and the "unaided after two runs" claim rested on an unchecked count. Measured: the journal for 2026-12-11 holds 8 `POST /prove` requests after the 17:24 `listening` line, while the Euclid evidence holds 2 (the other 6 are D3's V2 runs, kept in `2026-12-11-d3-verification/`), and V3 as written could not tell that from cherry-picking. Fix proposed: compare counts over the whole window, both ways, and refuse a `listening` line inside it.
Assumption: that `qwen4:35b-a3b` closes `Fib.fib_gcd` in two unaided runs or with depth-1 helpers no finer than Mathlib's two; settled by the first two §2.4 runs.
Disposition: Addressed (operator, 2026-12-11: "Addressed"): §2.6 and V3 check completeness over the whole window (`POST /prove` count equals `runs.txt` lines, every attempt line inside a run's window, no `listening` line).

#### Ergonomics (round 2)

Finding: V3 as a hand comparison of about 20 to 100 log entries against the journal would be skimmed, and `runs.txt` is UTC while the journal shows local time (5 h off). Proposed a `verify.sh.txt` the operator runs once, printing one verdict per run plus a completeness verdict. Premise checked: the journal line's `wall_s` is the same rounded value as the JSON's; `bruce` reads the journal without sudo; retention reaches 2026-10-07.
Assumption: that the operator will carry out V3 himself rather than skim it; settled by asking him whether he wants a script.
Disposition: Addressed (operator, 2026-12-11: "Addressed"): V3 is `verify.sh.txt`, run once by the operator, one verdict per run plus `completeness`, UTC times passed to `journalctl`.

#### Risk (round 2)

Finding: the journal bound that runs happened and their numbers, not the theorem or the proof text, so swapping a real run's proof text or relabelling a real `fib_ten` run as `fib_gcd` passed every check. Only a proof hash and the theorem in the journal close it, which N2 forbade. Also: N1 contradicted the session-written `sorry` placeholders; §2.2's order was ambiguous; §2.7's one-tactic rule had a loophole.
Assumption: that the operator's attribution concern is fabricated runs, not swapped text; settled by asking him.
Disposition: operator chose the worker change first (2026-12-11, "Worker change first"): PR1 (§3, R10-R12) adds `target` and `proof_sha256` to the journal line before any `fib` run.

### Round 3

Reviewed at commit: `af555ec` (after the round-2 revision)

#### Goal-Fit (round 3)

Finding: the journal bound the model's output, not its input. The worker puts the whole module source, comments and docstrings included, into the prompt, so a session could plant the answer, the model would copy it, and every check would pass. Also: `bruce` probably holds passwordless sudo on the worker host (`/etc/sudoers.d/bruce` is 30 bytes, the length of `bruce ALL=(ALL) NOPASSWD: ALL`), and a session reaches it by `ssh` with no prompt, so root could rewrite the journal. Runs before the first `start` were outside the completeness check.
Assumption: that the session cannot edit the worker host's journal; settled by the operator running `ssh -o BatchMode=yes workstation 'sudo -n true'`.
Disposition: Addressed (operator, 2026-12-11: "Full binding"): PR1 adds `module_sha256`, the runner saves each run's module text, `verify.sh.txt` checks snapshots against the final file and scans from PR1's first `listening` line, and V4 makes the sudo check a precondition of V3. The check printed `NOPASSWD`; the operator accepted root reachability and had it recorded ("Accept root, record it"), so V4 became a README disclosure.

#### Ergonomics (round 3)

Finding: completeness refused any `listening` line and any other `POST /prove` across the whole campaign, while the worker has restarted about daily since 2026-12-09 (each a deploy), so a multi-day `fib` campaign would end in a permanent MISMATCH with no recovery rule. With `target=` in the journal, completeness can be scoped to `Fib.` targets and allow restarts between runs.
Assumption: that the campaign runs within one worker lifetime with no other `/prove` caller; settled by counting `listening` and `POST /prove` lines over the window.
Disposition: Addressed (operator, 2026-12-11: "Addressed"): completeness is scoped to `Fib.` targets, a `listening` line is allowed between runs at PR1's rev or later, and a `MISMATCH <cause>` is decided by the operator in writing in the PR.

#### Risk (round 3)

Finding: the same input-binding gap, with a precedent: the Euclid module docstring sent to the model during its runs states the proof idea (`git show 8947877^:euclid/Euclid/Basic.lean`), so those proofs are the model's text but not unaided (disclosed on the Euclid branch in `a1f8057`). Also: R5 trusted the JSON's top-level `proof`, which nothing checked against the journal; second-truncated `end` times would cut off a run's last lines, so runs should be matched by order; and a timeout, a connection-cap 503 or a restart had no recovery rule. No journal injection: the theorem passes `LEAN_NAME_RE` before any attempt line, and the proof is hashed, never echoed.
Assumption: that the module text the model receives carries no proof content beyond the statements and its own earlier bodies; settled by saving each run's module text and diffing it against the final file.
Disposition: Addressed (operator, 2026-12-11: "Full binding"): `module_sha256` and snapshots (§2.5, §2.6, R10), the `final` check against the journal hash of each body in `Fib/Basic.lean`, order-based matching, `MISMATCH <cause>` with the operator's written decision, and N5 (no proof method in any text sent to the model).

