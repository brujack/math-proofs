# E: fib, the first project the model proves

- **Date:** 2026-12-11
- **Status:** Approved
- **Approved:** 2026-12-11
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
5. The evidence goes to `docs/superpowers/specs/2026-12-11-fib-qwen4/`, written by one runner script kept there as `run.sh.txt` (it runs from the session scratchpad and is not repository tooling, so it stays out of `scripts/`). For each `prove` run, open or closed, the runner saves the client's stdout unedited as `<theorem>-<n>.json` (n counting from 1 per theorem), its stderr as `<theorem>-<n>.stderr`, the module text the client sends for that run, recomputed by calling `worker_client.load_project("fib", <theorem>)` and taking its `files` entry for the module (the client prints no request), as `<theorem>-<n>.module.lean.txt`, computed before the `prove` call (after `--apply` the file has changed), and appends one line `<theorem> <n> rc=<rc>` to `runs.txt`. Every `prove` run against `fib` goes through the runner, so `runs.txt` is the complete list. `INDEX.txt` points at those files: per theorem, which run closed it and at which attempt, and each helper lemma marked "statement by Claude" with the theorem it serves and its depth. It transcribes no attempt log.
6. Attribution (operator, 2026-12-11: full binding). The gates check a proof, not who wrote it, and every file in the evidence directory is written by the session. The independent record is the worker host's journal. PR1 (§3) makes the journal bind the theorem, the model's output and the model's input: each `prove attempt=` line gains `target=<theorem>` and `proof_sha256=<hex>`, and each `/prove` job ends with one `prove job` line carrying `target`, `status`, `module_sha256` and `attempts`. The journal is not out of the session's reach: the account sessions use on the worker host has passwordless sudo (measured 2026-12-11: `ssh -o BatchMode=yes workstation 'sudo -n true'` printed `NOPASSWD`), so root could rewrite it. The operator accepted that (2026-12-11: "Accept root, record it"). The binding below therefore catches mistakes and any forgery short of root on the worker host, and the README says so (R9, V4). The checker is `scripts/verify_prove_journal.py`, written, tested and merged in PR1, before any `fib` evidence exists (operator, 2026-12-11: "Into PR1, tested"), so the session does not write the code that judges its own evidence after seeing it. It reads journal text on stdin, so the operator runs it as `ssh workstation journalctl -u lean-worker -o short-iso-precise --since '<PR1 deploy time>' | python3 scripts/verify_prove_journal.py --evidence docs/superpowers/specs/2026-12-11-fib-qwen4 --module fib/Fib/Basic.lean --worker-rev <PR1 merge sha>`, and it needs only python3 and the standard library. It prints one `<theorem> <n> ok|no-request|MISMATCH <reason>` line per `runs.txt` line, one `final <theorem> ok|MISMATCH` line per theorem in `Fib/Basic.lean`, and one `completeness ok|MISMATCH` line, and exits 0 only when every line is `ok` or `no-request`. The session runs it after the first run and after every closing run, so a runner or evidence defect shows at once rather than after the campaign; the operator's run before merge is V3.
   - A run that never reached the worker's handler prints `no-request`: `rc` 2 (the project would not load), 5 (Mathlib rev mismatch), 7 (no worker answered) or 8 (the worker reported itself unhealthy), or `rc` 3 whose stderr lacks `proving` (a connection-cap 503, sent before any handler runs). Such a run is left out of matching; a `no-request` claim for a run that did reach the worker leaves its job line unmatched, which completeness refuses.
   - The other runs are matched to the journal by content: the k-th of them for a theorem goes with the k-th `prove job` line whose `target` is that theorem, and that run's attempts are the `prove attempt=` lines with the same `target` logged since the previous `prove job` line. Jobs for other targets are skipped, so another caller's `/prove` in the window changes nothing. A run with zero attempts (a refused request or preflight, a busy 503, a job cancelled before its first attempt) binds on its job line alone.
   - A run is `ok` when its job line's `status` matches its JSON's `status` (`closed` or `open`; a refusal, a busy reply or an error is a run with no JSON log; a client timeout or interrupt during attempts gives `open` with a partial count), its `attempts` equals the JSON `log`'s length, its `module_sha256` is the sha256 of `<theorem>-<n>.module.lean.txt`, and its attempt lines equal the JSON's `log` entries (attempt, outcome, completion_tokens, wall_s, and `proof_sha256` against the sha256 of each entry's `proof`). Journal fields are read with shell-word splitting, since `target` is shell-quoted.
   - A `final` line is `ok` when the journal holds an `outcome=pass target=<theorem> proof_sha256=<h>` line where `<h>` is the sha256 of the theorem's body as it stands in `Fib/Basic.lean`, located by `_body_span` and stripped (`apply_proof` writes `" " + proof.strip()`, and the worker hashes the stripped proof), so the JSON's top-level `proof` is outside the trust path.
   - In each module snapshot the target's body is exactly `sorry` after `strip()` (which is what `load_project` writes), so nothing can be planted in the body the model reads; every other body is `sorry` or hashes to a journal pass for its theorem. Each snapshot, with every theorem's body masked to `sorry` (bodies located by `scripts/worker_client.py`'s own `_body_span`, the Python code that produced the sent text), equals the final `Fib/Basic.lean` with the same masking after removing the declarations, by name, that the snapshot does not hold, a declaration's extent running from the end of the previous declaration's body to the end of its own body (so its docstring and any comment above it go with it); and so between runs the module changes only by model proofs and by added declarations, and every comment and docstring the model saw is in the final file, where the operator reviews it (N5).
   - Completeness is `ok` when every `prove job` line with a `target` starting `Fib.` from the first `listening` line at `--worker-rev` to the present is matched to a `runs.txt` line, every `runs.txt` line is matched to one, no `prove attempt=` line with a `Fib.` target is left unmatched, and no `listening` line falls inside a run. A `listening` line between runs is allowed when its `worker_rev` equals `--worker-rev` exactly; one at any other rev prints `completeness MISMATCH restart <rev>` for the operator's written decision, since a later rev may change the worker, the prompt or the model (`worker/settings.json`).
   - A run that fails for a recorded cause (a client timeout or HTTP 5xx, told apart by the saved stderr, an interrupt, a restart inside the run) prints `MISMATCH <cause>`; it stays in `runs.txt`, counts as an `open` run for §2.4 and R9, and the operator decides whether it blocks the merge. An empty client output is read as an empty `log`.
7. What the README may claim. Per theorem, `fib/README.md` and `worker/README.md` say either "proved by `qwen4:35b-a3b` unaided" or "proved by `qwen4:35b-a3b` with <k> helper statements by Claude, to depth <d>", with each helper's closing attempt, and when a helper's statement matches a banned Mathlib lemma's statement up to names, they say that too. The reader judges from those numbers how much of the structure was the session's.
8. Two PRs. PR1 is the worker change of §3, deployed by terraform_ansible before any `fib` run. PR2 is the project: `make fidelity`, `make build` and `make check-proofs` gate it like any project, and the operator's review of the challenge and `forbidden.json` in that PR is the sign-off.

### 3. PR1: the journal binds the theorem, the output and the input

`worker/lean_worker.py` logs one line per `/prove` attempt. PR1 adds two fields to it, `target=<the request's theorem>` and `proof_sha256=<sha256 of the attempt's proof, UTF-8, as it appears in the attempt's log entry>` (or `none` when the attempt produced no proof), and logs one more line, from a `finally` in `Worker.prove`, as every request that reaches it ends, whatever its outcome: `prove job target=<theorem> status=<closed|open|refused|busy|cancelled|error> module_sha256=<sha256 of the request's text for the target's module, UTF-8, as received, or none when the request carried none> attempts=<count>`. Nothing else about the worker changes. PR1 also adds `scripts/verify_prove_journal.py` (§2.6), standard library only, with `tests/test_verify_prove_journal.py` over synthetic journal text, in the `tooling-scripts` CI shard. The deploy follows `worker/DEPLOY.md`: a role PR in terraform_ansible bumps the pin to PR1's merge commit, and its `/health` must report that `worker_rev` before the first `fib` run. PR2's `worker/README.md` edit (R9) is also under DEPLOY.md's bump trigger; that bump follows PR2's merge, after V3, and changes nothing the evidence depends on.

### 4. Testing

PR1 is tested in `tests/test_worker_service.py` (shard `worker-service`): the journal line of a passing attempt, a refused attempt and an attempt with no proof carries the right `target` and `proof_sha256`, and the job line of a closed, open, refused, busy and cancelled job carries the right `status`, `module_sha256` and `attempts`. `tests/test_verify_prove_journal.py` (shard `tooling-scripts`) feeds the verifier synthetic journals and evidence directories: an honest campaign (ok throughout), a swapped proof, a relabelled run, a dropped run, an extra run outside `runs.txt`, a snapshot with an added comment, another target's job in the window, a refused run, a restart inside a run and one between runs, and a body whose `final` hash does not match; each expects its stated verdict. PR2 carries no new tooling, so no new unit tests. The gates are `make fidelity LIB=Fib`, `make build LIB=Fib`, `make check-proofs` and the README checker's stage 2, which resolves every cell of `fib/README.md` through lake. A model proof that passes `/prove` still has to pass all of them: a `pass` certifies the target only.

## Requirements

- **R1.** `[PR2]` `lakefile.toml` declares a `[[lean_lib]]` named `Fib` with `srcDir = "fib"` and `globs = ["Fib.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `FibChallenge` that is not in `defaultTargets`, in the same form as the `Euclid` and `EuclidChallenge` entries; `fib/` holds exactly two solution modules, `fib/Fib.lean` and `fib/Fib/Basic.lean`.
- **R2.** `[PR2]` `fib/challenge/FibChallenge.lean` declares exactly six theorems: `theorem Fib.sum_add_one (n : ℕ) : (∑ k ∈ Finset.range n, Nat.fib k) + 1 = Nat.fib (n + 1)`, `theorem Fib.coprime_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1))`, `theorem Fib.fib_gcd (m n : ℕ) : Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n)`, `theorem Fib.sum_mathlib_form : type_of% @Nat.fib_succ_eq_succ_sum`, `theorem Fib.coprime_mathlib_form : type_of% @Nat.fib_coprime_fib_succ` and `theorem Fib.gcd_mathlib_form : type_of% @Nat.fib_gcd`, each converse with a docstring naming its Mathlib lemma; `fib/comparator.json` names those six in `theorem_names`, with `challenge_module` `FibChallenge`, `solution_module` `Fib` and `permitted_axioms` `propext`, `Quot.sound` and `Classical.choice`.
- **R3.** `[PR2]` `fib/forbidden.json` lists exactly nine constants: `Nat.fib_succ_eq_succ_sum`, `Nat.fib_coprime_fib_succ`, `Nat.gcd_fib_add_self`, `Nat.gcd_fib_add_mul_self`, `Nat.fib_gcd`, `Nat.isStrongDvdSequence_fib` and `Nat.isDvdSequence_fib` with module `Mathlib.Data.Nat.Fib.Basic`, and `Int.gcd_fib` and `Int.fib_dvd` with module `Mathlib.Data.Int.Fib.Basic`.
- **R4.** `[PR2]` `fib/Fib/Basic.lean` declares the six theorems of R2 under the same names with verbatim statements, and the sanity theorems `Fib.fib_ten : Nat.fib 10 = 55`, `Fib.sum_five : (∑ k ∈ Finset.range 5, Nat.fib k) + 1 = Nat.fib 6` and `Fib.not_coprime_three_six : ¬ Nat.Coprime (Nat.fib 3) (Nat.fib 6)`, in this file order: `fib_ten`, `sum_add_one`, `sum_mathlib_form`, `sum_five`, `coprime_succ`, `coprime_mathlib_form`, `not_coprime_three_six`, any helper lemmas, `fib_gcd`, `gcd_mathlib_form`.
- **R5.** `[PR2]` Every theorem body in `fib/Fib/Basic.lean`, located by `_body_span` and stripped, has a passing attempt in the evidence: some `<theorem>-<n>.json` with `"status": "closed"` whose passing `log` entry's `proof` equals it.
- **R6.** `[PR2]` `docs/superpowers/specs/2026-12-11-fib-qwen4/` holds, for every `prove` run against `fib`, open or closed, `<theorem>-<n>.json`, `<theorem>-<n>.stderr`, `<theorem>-<n>.module.lean` and a `runs.txt` line `<theorem> <n> rc=<rc>`; it holds the runner as `run.sh.txt`; and `INDEX.txt` names, per theorem, the run and attempt that closed it, and each helper lemma marked "statement by Claude" with the theorem it serves and its depth.
- **R7.** `[PR2]` Any helper lemma in `fib/Fib/Basic.lean` is a `theorem` named `Fib.<name>`, stated above the theorem it serves, at a decomposition depth of at most 3 below a headline.
- **R8.** `[PR2]` `fib/README.md` has the same headings as `euclid/README.md` (What it proves, Quick start, The mathematics, What it rests on, The proof in Lean, From math to Lean, Axioms, Statement fidelity, Build and test, References) and says the proofs were found by `qwen4:35b-a3b` through the worker; `fib/CLAUDE.md` follows `euclid/CLAUDE.md`; `.github/workflows/fib.yml` is the output of `python3 scripts/render_project_files.py --write`; the root `README.md` Projects table has a `fib` row.
- **R9.** `[PR2]` `worker/README.md`'s section "The model as a Lean prover" and `fib/README.md` state for each headline either "unaided" or "with <k> helper statements by Claude, to depth <d>", the run and attempt that closed it, and, for a helper whose statement matches a banned Mathlib lemma up to names, that match; they cite `docs/superpowers/specs/2026-12-11-fib-qwen4/`.
- **R10.** `[PR1]` `worker/lean_worker.py`'s per-attempt journal line reads `prove attempt=<n> outcome=<outcome> completion_tokens=<t> wall_s=<s> target=<theorem> proof_sha256=<hex> lookup=<lookup> names=<names> lookup_s=<s>`, where `<theorem>` is the request's theorem, shell-quoted, and `<hex>` is the lowercase 64-hex sha256 of the attempt log entry's `proof` encoded as UTF-8, or `none` when that `proof` is null; and every request that reaches `Worker.prove` ends, from a `finally` there, with one line `prove job target=<theorem> status=<status> module_sha256=<hex2> attempts=<k>`, where `<status>` is `closed`, `open`, `refused`, `busy`, `cancelled` (cancelled before the first attempt) or `error` (an exception escaped), `<hex2>` is the lowercase 64-hex sha256 of the request's `files` entry for the target's module encoded as UTF-8 (or `none` when the request has no such entry), and `<k>` is the number of attempt lines the job logged.
- **R11.** `[PR1]` `tests/test_worker_service.py` checks the R10 lines for a passing attempt, a refused attempt and an attempt whose `proof` is null, and the job line for a closed, an open, a refused, a busy, an error job and a job cancelled before preflight completes, asserting `target`, `proof_sha256`, `status`, `module_sha256` and `attempts` against values computed in the test.
- **R12.** `[PR1]` `worker/README.md`'s "The `/prove` log" section documents the two new attempt fields and the job line.
- **R13.** `[PR1]` `scripts/verify_prove_journal.py` reads journal text on stdin and takes `--evidence <dir>`, `--module <file>` and `--worker-rev <sha>`; it prints one `<theorem> <n> ok|no-request|MISMATCH <reason>` line per `runs.txt` line, one `final <theorem> ok|MISMATCH <reason>` line per theorem in the module, and one `completeness ok|MISMATCH <reason>` line, applying the rules of §2.6, including that every snapshot's target body is exactly `sorry` after `strip()`; it imports nothing outside the standard library and `scripts/worker_client.py`, and exits 0 only when every line it prints is `ok` or `no-request`.
- **R14.** `[PR1]` `tests/test_verify_prove_journal.py`, listed in the `tooling-scripts` shard of `tests/ci_shards.json`, runs the verifier over synthetic journals and evidence directories for an honest campaign (every line `ok`, exit 0) and for each of: a swapped proof text, a relabelled run, a run missing from `runs.txt`, a `runs.txt` run missing from the journal, a comment added to a snapshot, another target's job inside the window, a refused run, a restart inside a run, a restart between runs at `--worker-rev`, a restart between runs at another rev, a body whose hash matches no passing attempt, a hint inside the target's `by … sorry` in a snapshot, a health-failure run (`rc` 8), a connection-cap run (`rc` 3, no `proving` in stderr) and a slot-busy run (`rc` 3, a `busy` job line); each case asserts the exact `MISMATCH` line or the `ok` line and the exit status.
- **V1.** `make fidelity LIB=Fib`, `make build LIB=Fib`, `make check-proofs` and `make test` pass at the PR head, and CI is green.
- **V2.** Before the first `fib` run, the deployed worker's `/health` reports `worker_rev` equal to PR1's merge commit.
- **V3.** Before PR2 merges, the operator runs `scripts/verify_prove_journal.py --worker-rev <PR1 merge sha>` over the worker journal since PR1's deploy and every line it prints is `ok` or `no-request`: one per `runs.txt` line, one `final` line per theorem in `fib/Fib/Basic.lean`, and `completeness ok`; any `MISMATCH <cause>` line is accepted or refused by the operator in writing in the PR.
- **V4.** `fib/README.md` and `worker/README.md` state two limits of the attribution: the journal V3 reads is reachable by root through the account sessions use on the worker host, which has passwordless sudo (operator decision, 2026-12-11), and completeness covers only `Fib.` targets, so `/prove` runs on a copy of the module under another name would not be seen. Attribution rests on V3 plus the operator's review, not on a record the session cannot touch.
- **N1.** No final proof body in `fib/Fib/Basic.lean` is written or edited by the session; every final body arrives through `prove --apply`, and the session writes only statements and `sorry` placeholders.
- **N2.** PR1 changes only `worker/lean_worker.py`, `tests/test_worker_service.py`, `worker/README.md`, `scripts/verify_prove_journal.py`, `tests/test_verify_prove_journal.py`, `tests/ci_shards.json` and the `CLAUDE.md` layout line naming the new script. PR2 changes nothing under `worker/`, `scripts/` or `euclid/`, apart from the `worker/README.md` section of R9.
- **N3.** `fib/forbidden.json` bans none of the recurrences `Nat.fib_add_two`, `Nat.fib_add`, `Nat.fib_two_mul`, `Nat.fib_two_mul_add_one` or `Nat.fib_two_mul_add_two`.
- **N4.** No challenge statement is changed to make a proof or a comparison pass.
- **N5.** No comment, docstring or statement in `fib/` sent to the model states a proof method or a proof step; helper lemma statements are the one exception, each disclosed under R6 and R9.


## Amendments

- N2 -> PR1 changes only `worker/lean_worker.py`, `tests/test_worker_service.py`, `worker/README.md`, `scripts/verify_prove_journal.py`, `tests/test_verify_prove_journal.py`, `tests/ci_shards.json` and the `CLAUDE.md` layout line naming the new script, with the same line in `AGENTS.md`, which mirrors `CLAUDE.md`. PR2 changes nothing under `worker/`, `scripts/` or `euclid/`, apart from the `worker/README.md` section of R9. — the plan's non-goal check: `AGENTS.md` mirrors `CLAUDE.md` after its header, so the layout line changes in both.
- finding R10 (2026-12-12, PR1, reviewer both): DIFFERS — Both lines carry the required fields: target and proof_sha256 on the attempt line (worker/lean_worker.py:589-601, with none for a null proof), and the job line logged from Worker.prove's finally (worker/lean_worker.py:871 via _log_job at :663) with closed/open/refused/busy/cancelled/error, module_sha256 of files[module path] or none, and attempts=job.attempt_lines(). But <theorem> is not the request's theorem shell-quoted: _log_text (worker/lean_worker.py:647-651) cuts it to BUSY_ECHO_CAP (200) characters and applies unicode_escape before shlex.quote. So a theorem name over 200 characters or with a non-ASCII character (e.g. Fib.é logged as Fib.\xe9, per tests/test_verify_prove_journal.py:1206) differs from the request's theorem.
- R10 -> `worker/lean_worker.py`'s per-attempt journal line reads `prove attempt=<n> outcome=<outcome> completion_tokens=<t> wall_s=<s> target=<theorem> proof_sha256=<hex> lookup=<lookup> names=<names> lookup_s=<s>`, where `<theorem>` is the request's theorem cut to 200 characters with every non-printable or non-ASCII character escaped (`unicode_escape`), then shell-quoted, on both lines, and `<hex>` is the lowercase 64-hex sha256 of the attempt log entry's `proof` encoded as UTF-8 (`surrogatepass`), or `none` when that `proof` is null; and every request that reaches `Worker.prove` ends, from a `finally` there, with one line `prove job target=<theorem> status=<status> module_sha256=<hex2> attempts=<k>`, where `<status>` is `closed`, `open`, `refused`, `busy`, `cancelled` (cancelled before the first attempt) or `error` (an exception escaped), `<hex2>` is the lowercase 64-hex sha256 of the request's `files` entry for the target's module encoded as UTF-8 (or `none` when the request has no such entry), and `<k>` is the number of attempt lines the job logged, counted where they are logged. — security review of PR1: a refused or busy request's theorem reached the journal raw, and a newline in it split a record; the cap and escape keep each record one line, and `scripts/verify_prove_journal.py` applies the same transform (`journal_key`) when matching.

- N2 -> PR1 changes only `worker/lean_worker.py`, `tests/test_worker_service.py`, `worker/README.md`, `tests/test_worker_lookup.py` (its journal-line field set), `scripts/verify_prove_journal.py`, `tests/test_verify_prove_journal.py`, `tests/ci_shards.json` and the `CLAUDE.md` layout line naming the new script, with the same line in `AGENTS.md`, which mirrors `CLAUDE.md`. PR2 changes nothing under `worker/`, `scripts/` or `euclid/`, apart from the `worker/README.md` section of R9. — `make test` at 047242e: `test_worker_lookup.ProveLogTest.test_one_journal_line_per_attempt` pins the journal line's field set, which R10 extends; the plan missed this pinning test.
- adds R15 [PR1b]: `worker/lean_worker.py`'s `build_prompt` adds, after the rules, the line `Banned in this project: a proof must not cite, or use anything that reaches, any of: <names>.` listing the request's `forbidden.json` constants sorted and each in backticks, and omits the line when the list is empty. — the fib campaign (2026-12-12): on `Fib.sum_mathlib_form` and `Fib.coprime_succ` qwen4 cited the banned Mathlib lemma on 15 of 32 attempts across four runs, because the prompt never names the ban and a `refused:forbidden` reply says only `reaches <X>`, and 13 attempts ran to the 16384-token limit with no proof; operator decision "Fix worker, then resume".
- adds R16 [PR1b]: a `refused:forbidden` attempt's feedback, as the next prompt carries it, starts with the line `Banned constant reached: the proof uses a constant on the banned list, directly or through a lemma that does; prove it another way.` followed by the refusal's detail. — the fib campaign (2026-12-12): on `Fib.sum_mathlib_form` and `Fib.coprime_succ` qwen4 cited the banned Mathlib lemma on 15 of 32 attempts across four runs, because the prompt never names the ban and a `refused:forbidden` reply says only `reaches <X>`, and 13 attempts ran to the 16384-token limit with no proof; operator decision "Fix worker, then resume".
- adds R17 [PR1b]: a `no_proof` attempt whose `completion_tokens` reached the configured `max_tokens` gets the detail `the reply reached the <max_tokens>-token limit without a proof; reply with a short proof in one ```lean block` instead of `the reply held no ```lean block`, and the next prompt carries it as it carries any `no_proof` detail. — the fib campaign (2026-12-12): on `Fib.sum_mathlib_form` and `Fib.coprime_succ` qwen4 cited the banned Mathlib lemma on 15 of 32 attempts across four runs, because the prompt never names the ban and a `refused:forbidden` reply says only `reaches <X>`, and 13 attempts ran to the 16384-token limit with no proof; operator decision "Fix worker, then resume".
- N2 -> PR1 changes only `worker/lean_worker.py`, `tests/test_worker_service.py`, `worker/README.md`, `tests/test_worker_lookup.py` (its journal-line field set), `scripts/verify_prove_journal.py`, `tests/test_verify_prove_journal.py`, `tests/ci_shards.json` and the `CLAUDE.md` layout line naming the new script, with the same line in `AGENTS.md`, which mirrors `CLAUDE.md`. PR1b changes only `worker/lean_worker.py`, `tests/test_worker_service.py`, `tests/test_worker_lookup.py` and `worker/README.md`. PR2 changes nothing under `worker/`, `scripts/` or `euclid/`, apart from the `worker/README.md` section of R9. — the fib campaign (2026-12-12): on `Fib.sum_mathlib_form` and `Fib.coprime_succ` qwen4 cited the banned Mathlib lemma on 15 of 32 attempts across four runs, because the prompt never names the ban and a `refused:forbidden` reply says only `reaches <X>`, and 13 attempts ran to the 16384-token limit with no proof; operator decision "Fix worker, then resume".
- adds R18 [PR1c]: `worker/settings.json` sets `max_tokens` to 24000; every other key keeps its value. — the fib campaign (2026-12-12): `Fib.fib_gcd` stayed open in four runs, two of them with its helpers proved; 31 of its 32 attempts ended at the 16384-token limit with no proof, and llama-server gives each slot a 32768-token context; operator decision "Both, limit first" (raise the limit, run `Fib.fib_gcd` twice with its current helpers, then add a helper only if it stays open).
- N2 -> PR1 changes only `worker/lean_worker.py`, `tests/test_worker_service.py`, `worker/README.md`, `tests/test_worker_lookup.py` (its journal-line field set), `scripts/verify_prove_journal.py`, `tests/test_verify_prove_journal.py`, `tests/ci_shards.json` and the `CLAUDE.md` layout line naming the new script, with the same line in `AGENTS.md`, which mirrors `CLAUDE.md`. PR1b changes only `worker/lean_worker.py`, `tests/test_worker_service.py`, `tests/test_worker_lookup.py` and `worker/README.md`. PR1c changes only `worker/settings.json`, `tests/test_worker_service.py` and `worker/README.md`. PR2 changes nothing under `worker/`, `scripts/` or `euclid/`, apart from the `worker/README.md` section of R9. — the fib campaign (2026-12-12): `Fib.fib_gcd` stayed open in four runs, two of them with its helpers proved; 31 of its 32 attempts ended at the 16384-token limit with no proof, and llama-server gives each slot a 32768-token context; operator decision "Both, limit first" (raise the limit, run `Fib.fib_gcd` twice with its current helpers, then add a helper only if it stays open).
- R6 -> `docs/superpowers/specs/2026-12-11-fib-qwen4/` holds, for every `prove` run against `fib`, open or closed, `<theorem>-<n>.json`, `<theorem>-<n>.stderr`, `<theorem>-<n>.module.lean.txt` and a `runs.txt` line `<theorem> <n> rc=<rc>`; it holds the runner as `run.sh.txt`; and `INDEX.txt` names, per theorem, the run and attempt that closed it, and each helper lemma marked "statement by Claude" with the theorem it serves and its depth. — stage 1 refuses any .lean file outside a library, so the .module.lean snapshots blocked every push of the fib branch (25 refusals, 2026-12-12); spec 2026-12-12-frontier-engine R1.
- R8 -> `fib/README.md` has the same headings as `euclid/README.md` (What it proves, Quick start, The mathematics, What it rests on, The proof in Lean, From math to Lean, Axioms, Statement fidelity, Build and test, References) and says every proof came through the worker's `prove --apply`, naming the engine that proved each theorem: `qwen4:35b-a3b`, or `claude-opus-5-5` through the frontier engine for `Fib.fib_gcd` and `Fib.gcd_mathlib_form`; `fib/CLAUDE.md` follows `euclid/CLAUDE.md`; `.github/workflows/fib.yml` is the output of `python3 scripts/render_project_files.py --write`; the root `README.md` Projects table has a `fib` row. — qwen4 left `Fib.fib_gcd` open in seven runs (56 attempts); the operator chose the frontier engine (option A, spec 2026-12-12-frontier-engine), whose V3 closed it with opus on 2026-12-14.
- R9 -> `worker/README.md`'s section "The model as a Lean prover" and `fib/README.md` state for each headline either "unaided" or "with <k> helper statements by Claude, to depth <d>", the run and attempt that closed it, the engine that closed it, and, for a helper whose statement matches a banned Mathlib lemma up to names, that match; they cite `docs/superpowers/specs/2026-12-11-fib-qwen4/`. — two headlines were closed by the frontier engine (spec 2026-12-12-frontier-engine, V3), so the attribution names the engine.
- finding R4 (2026-12-14, PR2, reviewer both): DIFFERS — The six headlines (verbatim) and three sanity theorems are present, but the file order is not the required one: helper Fib.coprime_step (line 40) sits between sum_five and coprime_succ instead of in the 'any helper lemmas' slot after not_coprime_three_six (R4's literal order conflicts with R7's 'stated above the theorem it serves' for this helper; the implementation followed R7).
- R4 -> `fib/Fib/Basic.lean` declares the six theorems of R2 under the same names with verbatim statements, and the sanity theorems `Fib.fib_ten : Nat.fib 10 = 55`, `Fib.sum_five : (∑ k ∈ Finset.range 5, Nat.fib k) + 1 = Nat.fib 6` and `Fib.not_coprime_three_six : ¬ Nat.Coprime (Nat.fib 3) (Nat.fib 6)`, in this file order: `fib_ten`, `sum_add_one`, `sum_mathlib_form`, `sum_five`, any helper lemmas of `coprime_succ`, `coprime_succ`, `coprime_mathlib_form`, `not_coprime_three_six`, any helper lemmas of `fib_gcd`, `fib_gcd`, `gcd_mathlib_form`. — R7 places a helper above the theorem it serves, so `Fib.coprime_step` (a helper of `coprime_succ`) sits before `coprime_succ`; the old order left no slot for it.
- finding R6 (2026-12-14, PR2, reviewer A): DIFFERS — Files are complete (27 runs.txt lines, each with .json, .stderr and .module.lean.txt; run.sh.txt present; INDEX names closing run/attempt per theorem), but INDEX.txt's helper 'serves'/depth entries do not match the final file: Fib.gcd_add_self is listed as serving Fib.fib_gcd at depth 1 yet is used only by Fib.gcd_add_mul_self (Basic.lean:114); Fib.gcd_add_mul_self is listed as serving Fib.fib_gcd at depth 1 yet is used only by Fib.gcd_fib_mod (Basic.lean:126); Fib.gcd_mul_fib_succ is listed at depth 2 but is depth 4 below Fib.fib_gcd.
- R6 reviewed: fixed by "docs(fib): state the helper dependency chain beside the depth" — INDEX.txt's depth is decomposition depth as R7 now defines it (`gcd_add_self` and `gcd_add_mul_self` were stated for `Fib.fib_gcd`, commit `feat(fib): helper statements for Fib.fib_gcd`, depth 1; `gcd_mul_fib_succ` for the open `gcd_add_self`, depth 2), and INDEX.txt now also states the final proofs' dependency chain, 4 deep.
- finding R7 (2026-12-14, PR2, reviewer A): DIFFERS — All helpers are theorems named Fib.<name> stated above their users, but the decomposition under Fib.fib_gcd is 4 deep, exceeding the max of 3: fib_gcd uses gcd_fib_mod (Basic.lean:132), which uses gcd_add_mul_self (:126), which uses gcd_add_self (:114), which uses gcd_mul_fib_succ (:105).
- R7 -> Any helper lemma in `fib/Fib/Basic.lean` is a `theorem` named `Fib.<name>`, stated above the theorem it serves, at a decomposition depth of at most 3 below a headline, where decomposition depth is the level at which the session stated it under §2.4: 1 for a helper of a headline, d+1 for a helper of an open helper of depth d. The dependency chain the final proofs form between helpers is not decomposition depth; R6 and R9 state it. — §2.4 bounds how far the session splits an open lemma ("split the same way, to a depth of 3"); the model's proofs chained the helpers 4 deep (`fib_gcd` -> `gcd_fib_mod` -> `gcd_add_mul_self` -> `gcd_add_self` -> `gcd_mul_fib_succ`) though no helper was stated below depth 2.
- finding R8 (2026-12-14, PR2, reviewer both): DIFFERS — fib/README.md carries all ten listed headings and the required prove --apply / engine attribution (qwen4:35b-a3b; claude-opus-5-5 via the frontier engine for Fib.fib_gcd and Fib.gcd_mathlib_form), fib/CLAUDE.md, fib.yml and the root fib row exist, but the README adds an eleventh heading '### Who proved it' (fib/README.md:58), so its headings are not the same as the listed set.
- R8 -> `fib/README.md` has the same `##` headings as `euclid/README.md` (What it proves, Quick start, The mathematics, The proof in Lean, Axioms, Statement fidelity, Build and test, References) and the required `###` subheadings (What it rests on, From math to Lean), with extra `###` subheadings allowed, and says every proof came through the worker's `prove --apply`, naming the engine that proved each theorem: `qwen4:35b-a3b`, or `claude-opus-5-5` through the frontier engine for `Fib.fib_gcd` and `Fib.gcd_mathlib_form`; `fib/CLAUDE.md` follows `euclid/CLAUDE.md`; `.github/workflows/fib.yml` is the output of `python3 scripts/render_project_files.py --write`; the root `README.md` Projects table has a `fib` row. — `fib/README.md` adds `### Who proved it` under `## The proof in Lean` for R9's attribution; ADR-0002's checker (`check_project_readmes.py --project fib`, exit 0) fixes the `##` headings and the two required `###`, not the absence of others.
- finding R9 (2026-12-14, PR2, reviewer A): DIFFERS — Both READMEs give per-headline unaided/helper counts, closing run and attempt, engine, the two banned-lemma matches and cite docs/superpowers/specs/2026-12-11-fib-qwen4/, but state Fib.fib_gcd's help as 'to depth 2' (fib/README.md:68, worker/README.md:311) while the helper chain in Basic.lean is 4 deep (fib_gcd -> gcd_fib_mod -> gcd_add_mul_self -> gcd_add_self -> gcd_mul_fib_succ).
- R9 reviewed: fixed by "docs(fib): state the helper dependency chain beside the depth" — "to depth 2" is decomposition depth as R7 now defines it, and both READMEs now state the final proofs' dependency chain, 4 deep, beside it.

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

### Round 4

Reviewed at commit: `c691153` (after the round-3 revision)

#### Goal-Fit (round 4)

Finding: run matching by `POST /prove` order gave MISMATCH on honest runs: the access-log line names no target, and a preflight or request refusal, a prove-slot 503 or another caller's `/prove` each write one with zero `Fib.` attempts, shifting every later match. Proposed one `prove job` line per request carrying `target`, `status`, `module_sha256` and `attempts`, matching by content. Also: §2.6 claimed the client locates bodies with `CheckProofs.lean` `locate`; it uses the Python `_body_span`.
Assumption: that no other `/prove` call and no zero-attempt `fib` run falls in the campaign window; settled by comparing `POST /prove` count with `runs.txt` after the campaign.
Disposition: Addressed (operator, 2026-12-11: "Addressed"): R10's job line, content matching (§2.6), `_body_span` masking.

#### Ergonomics (round 4)

Finding: the `locate`-based masking premise was false and would have put Lean and bwrap into the verifier (about 100 to 240 Lean runs, Linux only); `_body_span` is what produced the hashed bytes. A connection-cap 503 writes no `POST` line, and foreign calls shift order matching, so one such event turned every later run into MISMATCH.
Assumption: that a `locate` call is cheap enough to run per declaration per snapshot; removed by masking with `_body_span`.
Disposition: Addressed (operator, 2026-12-11: "Addressed"): `_body_span` masking, content matching, zero-attempt runs bound on their job line.

#### Risk (round 4)

Finding: the checker was written by the party it checks, after seeing the evidence, with no tests or review, so "every line ok" was a session assertion. Also: order matching contradicted the `Fib.`-scoped completeness (19 `POST /prove` lines from other work on 2026-12-10 and 12-11); a `locate`-range hash would miss a trailing comment; a runner bug would surface only at V3, after a nondeterministic campaign; the extent of text between declarations was undefined; `globs = ["Fib.*"]` would admit a session-written extra module.
Assumption: that no other target's `/prove` reaches the worker during the campaign; removed by content matching.
Disposition: Addressed (operator, 2026-12-11: "Into PR1, tested" and "Addressed"): the verifier is `scripts/verify_prove_journal.py` with tests in PR1 (R13, R14), the stripped `_body_span` hash, the verifier run after the first run and every closing run, declaration extents defined, `fib/` limited to two modules (R1).

Stop: round 4's findings moved from the design into the verifier's matching and masking rules, which R14's tests now pin; the next round is Phase 2's first red test, then the external review.


## External Review

### Round 1 (reviewed at `406565caf442a5c416ae6a4f88200d3da82b44e2`)

Report: [round1.md](2026-12-11-fib-qwen4-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | §2.6 and R13: every snapshot's target body must be exactly `sorry` after `strip()`, every other body `sorry` or a journal pass; R14 adds a hint-inside-`by … sorry` case. | unjudged | accepted (operator, 2026-12-11: "Yes approved") |
| F1.2 | Fixed | §2.5 and R6: the runner saves `<theorem>-<n>.stderr`; §2.6 and R13: runs with `rc` 2, 5, 7 or 8, or `rc` 3 without `proving` in stderr, print `no-request` and are left out of matching (a false claim leaves a job line unmatched, which completeness refuses); R14 adds health-failure, connection-cap and slot-busy cases. Checked: `_busy_message` prints `proving <project> <theorem>` only for the slot-busy body. | unjudged | accepted (operator, 2026-12-11: "Yes approved") |
| F1.3 | Fixed | R13 and V3 take `--worker-rev <sha>`; a restart at exactly that rev is allowed between runs, any other rev prints `completeness MISMATCH restart <rev>` for the operator's written decision; the descendant rule and its git dependency are gone. | unjudged | accepted (operator, 2026-12-11: "Yes approved") |
| F1.4 | Fixed | Disclosure chosen, consistent with "Accept root": V4 now states that completeness covers only `Fib.` targets, beside root reachability. | unjudged | accepted (operator, 2026-12-11: "Yes approved") |
| F1.5 | Fixed | The stale `verify.sh.txt` / `jq` / `ssh` text in §2.6 is removed. | unjudged | accepted (operator, 2026-12-11: "Yes approved") |
| F1.6 | Fixed | §3 and R10: the job line is logged from a `finally` in `Worker.prove` for every request that reaches it, with an `error` status for an escaped exception; the 400 for `attempts` never reaches it and is outside R10's wording. | unjudged | accepted (operator, 2026-12-11: "Yes approved") |
| F1.7 | Fixed | §2.6: a client timeout or interrupt during attempts gives `open` with a partial count; `cancelled` means cancelled before the first attempt; R11's cancelled case cancels before preflight completes; stderr tells a timeout from an HTTP 5xx. | unjudged | accepted (operator, 2026-12-11: "Yes approved") |
| F1.8 | Fixed | `runs.txt` drops `start=`/`end=`. R5 no longer reads the JSON's top-level `proof`: it checks each body against a passing `log` entry, an offline consistency check the reviewer of PR2 can run without the journal; `final` stays the journal-bound check. | unjudged | accepted (operator, 2026-12-11: "Yes approved") |
| F1.9 | Fixed | §2.5: the snapshot is computed before the `prove` call. | unjudged | accepted (operator, 2026-12-11: "Yes approved") |

Stopped: reviewer recommended stopping in round 1

## Spec alignment (2026-12-12, PR1)

- spec: docs/superpowers/specs/2026-12-11-fib-qwen4-design.md
- anchor: 61c12bb84b6de308507197757b85bb49e0df519f
- in scope: R10, R11, R12, R13, R14
- out of scope: R1, R2, R3, R4, R5, R6, R7, R8, R9

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |
| R10 | both | DIFFERS | Both lines carry the required fields: target and proof_sha256 on the attempt line (worker/lean_worker.py:589-601, with none for a null proof), and the job line logged from Worker.prove's finally (worker/lean_worker.py:871 via _log_job at :663) with closed/open/refused/busy/cancelled/error, module_sha256 of files[module path] or none, and attempts=job.attempt_lines(). But <theorem> is not the request's theorem shell-quoted: _log_text (worker/lean_worker.py:647-651) cuts it to BUSY_ECHO_CAP (200) characters and applies unicode_escape before shlex.quote. So a theorem name over 200 characters or with a non-ASCII character (e.g. Fib.é logged as Fib.\\xe9, per tests/test_verify_prove_journal.py:1206) differs from the request's theorem. | - R10 -> `worker/lean_worker.py`'s per-attempt journal line reads `prove attempt=<n> outcome=<outcome> completion_tokens=<t> wall_s=<s> target=<theorem> proof_sha256=<hex> lookup=<lookup> names=<names> lookup_s=<s>`, where `<theorem>` is the request's theorem cut to 200 characters with every non-printable or non-ASCII character escaped (`unicode_escape`), then shell-quoted, on both lines, and `<hex>` is the lowercase 64-hex sha256 of the attempt log entry's `proof` encoded as UTF-8 (`surrogatepass`), or `none` when that `proof` is null; and every request that reaches `Worker.prove` ends, from a `finally` there, with one line `prove job target=<theorem> status=<status> module_sha256=<hex2> attempts=<k>`, where `<status>` is `closed`, `open`, `refused`, `busy`, `cancelled` (cancelled before the first attempt) or `error` (an exception escaped), `<hex2>` is the lowercase 64-hex sha256 of the request's `files` entry for the target's module encoded as UTF-8 (or `none` when the request has no such entry), and `<k>` is the number of attempt lines the job logged, counted where they are logged. — security review of PR1: a refused or busy request's theorem reached the journal raw, and a newline in it split a record; the cap and escape keep each record one line, and `scripts/verify_prove_journal.py` applies the same transform (`journal_key`) when matching. |

### Reviewed

- none

### Verifications

- V1: no evidence recorded
- V2: no evidence recorded
- V3: no evidence recorded
- V4: no evidence recorded

## Spec alignment (2026-12-12, PR1b)

- spec: docs/superpowers/specs/2026-12-11-fib-qwen4-design.md
- anchor: 61c12bb84b6de308507197757b85bb49e0df519f
- in scope: R15, R16, R17
- out of scope: R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |

### Reviewed

- none

### Verifications

- V1: no evidence recorded
- V2: no evidence recorded
- V3: no evidence recorded
- V4: no evidence recorded

## Spec alignment (2026-12-14, PR2)

- spec: docs/superpowers/specs/2026-12-11-fib-qwen4-design.md
- anchor: 61c12bb84b6de308507197757b85bb49e0df519f
- in scope: R1, R2, R3, R4, R5, R6, R7, R8, R9
- out of scope: R10, R11, R12, R13, R14, R15, R16, R17, R18

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |

### Reviewed

- R6 reviewed: fixed by "docs(fib): state the helper dependency chain beside the depth" — INDEX.txt's depth is decomposition depth as R7 now defines it (`gcd_add_self` and `gcd_add_mul_self` were stated for `Fib.fib_gcd`, commit `feat(fib): helper statements for Fib.fib_gcd`, depth 1; `gcd_mul_fib_succ` for the open `gcd_add_self`, depth 2), and INDEX.txt now also states the final proofs' dependency chain, 4 deep.
- R9 reviewed: fixed by "docs(fib): state the helper dependency chain beside the depth" — "to depth 2" is decomposition depth as R7 now defines it, and both READMEs now state the final proofs' dependency chain, 4 deep, beside it.

### Verifications

- V1: make fidelity LIB=Fib: `fidelity: fib ok`; make check-proofs LIB=Fib: `2 modules replayed, 17 declarations, axioms within {propext, Classical.choice, Quot.sound}` (2026-12-14, c501534); make test and CI recorded in the PR.
- V2: journal: `lean worker baa3ff40da38ed52d979b899b9d50756ee564c3e listening` at 2026-12-12 00:54:15, before the first fib job (Fib.fib_ten, 01:00:34).
- V3: operator's run, pending. Session's run (--worker-rev baa3ff4, journal since 2026-12-11): 27 run lines and 14 final lines ok, one `completeness MISMATCH restart 2ef35c5561304fd210a050054e36e46bbcbd0f0f` from the three redeploys, for the operator's written decision.
- V4: fib/README.md (Who proved it, last paragraph) and worker/README.md (fib campaign paragraph) state both limits.
