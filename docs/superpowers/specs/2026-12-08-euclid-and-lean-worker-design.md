# Euclid and the deployed Lean worker (sub-project D)

## Problem

math-proofs has gates and no proof. A (layout), B1 (merge gate), C1 (`make check-proofs`, ADR-0004) and C2 (`make fidelity`, ADR-0005) have only ever run against core-only probe fixtures. No gate has met Mathlib: no challenge imports it, `lake comparator` has not compared against it, and `check-proofs` has not paid its cost on it (Backlog row "check-proofs cost": about 8.5 GB per mode on `import Mathlib`).

The operator also wants math-proofs' low-judgement Lean work to go to the local model on the AI host (ai-config memory `math-proofs-use-local-worker-endpoint`). The endpoint, llama-server serving `qwen4:35b-a3b` on `:8081`, is deployed by terraform_ansible's `ai` role. Nothing turns a goal into a checked proof. Phase A's loop was an untracked scratch script (ai-config spec 2026-12-05, N1), and no repo holds worker code (measured: `git ls-files` in ai-config and terraform_ansible, 2026-12-08). The operator's goal is twofold: **all of the worker's deployment is in code**, and D **proves the worker runs correctly** on real goals. The worker will move from `workstation` to `claude` when the AI stack moves, so nothing may name a host.

D therefore has two parallel tracks under one spec:

1. **Euclid**, the first project (named in the sub-project A spec, line 16: "D: the first proof (Euclid)"). It exercises every gate against Mathlib for the first time.
2. **The Lean worker**, a checking prover service whose source lives in `math-proofs/worker/` and which the ansible session deploys from a pinned math-proofs SHA. The Euclid lemmas are its first real goals.

## Decisions (operator, 2026-12-08)

1. **Euclid gets its own proof; citing Mathlib's is refused mechanically.** `exact Nat.exists_infinite_primes n` would pass every existing gate, because fidelity checks the statement and not how it is proved. A per-project forbidden list and a transitive-closure check refuse any proof that reaches a listed constant.
2. **One D spec, parallel tracks.** Proof and gates proceed in math-proofs while the deployment proceeds in terraform_ansible.
3. **The worker is deployed by ansible in its own role** (placeholder name `lean_worker`; the ansible session settles the name), with its own molecule scenario, not as part of the `ai` role (operator, relayed by the ansible session, 2026-12-08). The ansible session owns it.
4. **The worker's source lives in `math-proofs/worker/`**: math-proofs is public (no deploy key), and the worker reuses `scripts/CheckProofs.lean` and the repo's toolchain and Mathlib pins, so its acceptance checks are the merge gates' own.
5. **Approach A: the worker is a checking prover service.** It runs the loop model → candidate → sandboxed compile → integrity checks, and returns only a proof that passed. The client re-runs the merge gates on anything it uses.
6. **The headline statements** are those in R2 (operator, Section 1 of the brainstorm: "section 1 looks correct"). The PR adding the challenge is the formal sign-off (ADR-0005 decision 2).

## Measurements (2026-12-08, `claude`, Lean 4.36.0, Mathlib `fc4f59e5`)

| What                                                                 | Result                                                                                                                                                                                                                                                               | How                                 |
| -------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------- |
| Mathlib's Euclid lemmas at the pin                                   | `Nat.exists_infinite_primes (n : ℕ) : ∃ p, n ≤ p ∧ Prime p` (`Mathlib/Data/Nat/Prime/Infinite.lean:35`); `Nat.not_bddAbove_setOfPred_prime` (`:47`); `Nat.infinite_setOfPred_prime` (`Mathlib/Data/Nat/PrimeFin.lean:27`)                                            | `grep` over the pinned checkout     |
| Renames                                                              | `not_bddAbove_setOf_prime` and `infinite_setOf_prime` are deprecated aliases since 2026-07-09                                                                                                                                                                        | same files, `@[deprecated]` lines   |
| Ingredients of the n!+1 proof                                        | `Nat.minFac_prime` (`Mathlib/Data/Nat/Prime/Defs.lean:285`), `dvd_factorial` (`Mathlib.Data.Nat.Factorial.Basic`), both imported by `Infinite.lean`, so neither depends on it                                                                                        | `Infinite.lean` imports and body    |
| Endpoint                                                             | llama-server `b12977`, `/models/Qwen4-35B-A3B-Q4_K_M`, `n_ctx` 32768, 4 slots, reachable from `claude`                                                                                                                                                               | `GET http://workstation:8081/props` |
| Worker host constraints (ansible session, measured on `workstation`) | user namespaces refused inside the `ai` stack's Docker containers even unconfined ("write failed /proc/self/uid_map: Operation not permitted"); `bwrap --ro-bind / / --unshare-all --die-with-parent true` rc 0 on the host; 537 GB free; `:8082` unused by the role | ansible session report, 2026-12-08  |
| Probe-suite memory                                                   | 76 concurrent `lean` (core-only fixture) took 37.9 GiB of MemAvailable; `tests/lean_pool.py` sizes pools at 2 GiB a worker                                                                                                                                           | math-proofs#7                       |

Populations: the lemma and rename rows cover the one pinned Mathlib checkout; the host rows cover `workstation` only, and the move to `claude` repeats them (V2). The probe-suite row is a core-only fixture; a Mathlib-importing case is larger and is measured in V1.

## Design

### 1. The `euclid` project

Layout (ADR-0002, ADR-0005):

```
euclid/
  Euclid.lean                  root module, imports Euclid.Basic
  Euclid/Basic.lean            the proof and the sanity theorems
  challenge/EuclidChallenge.lean
  comparator.json
  forbidden.json
  README.md
.github/workflows/euclid.yml   rendered from scripts/templates/project.yml
```

`lakefile.toml` gains `[[lean_lib]] Euclid` (`srcDir = "euclid"`, `globs = ["Euclid.*"]`) and `[[lean_lib]] EuclidChallenge` (`srcDir = "euclid/challenge"`, no `globs`), and `defaultTargets = ["Euclid"]`. The Mathlib `[[require]]` is unchanged.

The challenge holds the three statements of R2. The first is strict (`n < p`), the form a reader means by "a prime above every number". The third binds Mathlib's own statement through `type_of%`, so the comparator checks the project's proof against Mathlib's exact type; its docstring names the lemma, as ADR-0005 decision 4 requires.

The proof is the n!+1 argument: `p = Nat.minFac (n ! + 1)` is prime because `n ! + 1 ≠ 1`, and `p ≤ n` would give `p ∣ n !`, hence `p ∣ 1`. `infinite_primes` and `mathlib_form` follow from `exists_prime_gt`. The sanity theorems are R8's. The headlines take no hypotheses, so there are no hypothesis counterexamples. That is stated here, not silently skipped.

### 2. The citation ban

`<project>/forbidden.json` lists constants that no proof in the project may reach. A new `CheckProofs.lean` mode, `forbidden`, walks the transitive dependency closure of every constant the module declares, over both types and values and across module boundaries, and refuses any listed constant it meets. The closure is what catches equivalents. `Nat.infinite_setOfPred_prime` is derived from `Nat.exists_infinite_primes`, so citing it reaches the root. A deprecated alias's value is its target, so citing it reaches the target as well. A listed name that does not exist in the environment fails closed, so a future Mathlib rename cannot silently empty the list.

The residual risk: a Mathlib proof of infinitude that does not pass through any listed constant would be accepted. The operator's review of the proof PR covers that case. The list grows when one is found.

`forbidden.json` is a reviewed file: it joins `fidelity.sh`'s reviewed-file guard and the files ADR-0005 decision 2 holds from auto-merge.

### 3. The worker (`math-proofs/worker/`)

A stdlib-only Python HTTP service, run from a math-proofs checkout at the SHA ansible pins. Its toolchain and Mathlib are that checkout's `lean-toolchain` and `lake-manifest.json`, so it cannot run a different Mathlib from the one it reports.

Endpoints:

- `GET /health`: the worker's git SHA, its `lean --version` line, the Mathlib rev from its manifest, the model alias, and whether llama-server answered.
- `POST /check`: runs only the acceptance pipeline on a supplied candidate, with no model call. This is how anyone proves that the deployed worker refuses bad output.
- `POST /prove`: up to `attempts` rounds of model → candidate → acceptance pipeline, stopping at the first pass.
- One job at a time; a second request gets `503`.

The acceptance pipeline, per candidate:

1. Copy the project's files into a fresh job directory and splice the candidate into the target theorem's `sorry`.
2. Compile with the pinned `lake env lean` inside bwrap (R16 flags), under a wall-clock timeout.
3. Run `CheckProofs.lean`'s `replay`, `axioms`, `syntax` and `forbidden` modes on the result, in the same sandbox.
4. Delete the job directory, whatever the outcome.

The model call uses the OpenAI-compatible `/v1/chat/completions` with the settings in `worker/settings.json` (Phase A's `low16k`), so a change to them is a diff. Model output is only ever written to the job directory and compiled inside the sandbox.

### 4. Deployment contract (ansible side)

The ansible session owns the deployment, in its own role (placeholder `lean_worker`). math-proofs specifies what it must provide in `worker/DEPLOY.md` (R26), and nothing more:

- The role targets the same host group as the role serving llama-server, never a host name, so it moves to `claude` with llama-server. The contract depends on exactly two facts from that role: the llama-server endpoint (`127.0.0.1:8081`, model alias `qwen4:35b-a3b`) and that both run on one host. It names nothing internal to it.
- It pins, in role defaults, a math-proofs SHA and an elan version with its sha256. Toolchain and Mathlib follow from the checkout and are never set separately.
- It creates a dedicated unprivileged user and clones math-proofs at the pinned SHA. It installs elan and the toolchain and runs `lake exe cache get` once, as that user.
- It templates a systemd unit running `worker/lean_worker.py`, with `NoNewPrivileges=yes`, `ProtectSystem=strict`, `PrivateTmp=yes`, `MemoryMax` and `CPUQuota` set, and the environment of R19.
- It opens `:8082` to the `claude` host only until co-location, after which the bind returns to localhost.
- Molecule: the role has its own scenario. The toolchain install and the Mathlib cache fetch sit behind an `enabled` variable that the scenario sets false, with an explicit absence assert.
- Every toolchain or Mathlib bump in math-proofs is followed by a role PR bumping the pinned SHA. Until it lands, the client refuses on the Mathlib mismatch (R20).

### 5. The client and the merge path

`scripts/worker_client.py` (`health`, `check`, `prove`) reads `MATH_PROOFS_WORKER_URL`. Before every `check` or `prove` it compares `/health`'s Mathlib rev with the local `lake-manifest.json`. The worker is not on the merge path: CI never calls it, and anything it closes is a candidate that passes `make fidelity` and `make check-proofs` like any hand-written proof. A worker outage costs speed, never a merge.

### 6. Proving the worker runs correctly

Offline, in `make test-python`, a fake model server replays scripted candidates through the real pipeline on a core-only fixture (R21); the Euclid-specific checks run live (V4, V5), where Mathlib is already installed. Live, from `claude` against the deployed host, V2 through V5 run the same contract on real hardware, with containment probes, the citation ban, and every Euclid lemma as a real goal. D is done when every V item passes.

### Sequencing

- `[PR1]` (math-proofs): the euclid project, the citation ban, the worker, the client, the tests, ADR-0006 and docs.
- The ansible role PR (terraform_ansible, ansible session), pinned to PR1's merge SHA.
- `[PR2]` (math-proofs): records V2–V5 and fixes whatever they force. If V5 shows the worker closing Euclid lemmas, the PR body says which, with the gate output.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares `[[lean_lib]]` `Euclid` with `srcDir = "euclid"` and `globs = ["Euclid.*"]`, and `[[lean_lib]]` `EuclidChallenge` with `srcDir = "euclid/challenge"` and no `globs`; `defaultTargets = ["Euclid"]`.
- **R2.** `[PR1]` `euclid/challenge/EuclidChallenge.lean` declares exactly three theorems, each with body `sorry`: `theorem Euclid.exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p`, `theorem Euclid.infinite_primes : {p : ℕ | Nat.Prime p}.Infinite`, and `theorem Euclid.mathlib_form : type_of% @Nat.exists_infinite_primes`, the last with a docstring naming `Nat.exists_infinite_primes`.
- **R3.** `[PR1]` `euclid/comparator.json` is `{"challenge_module": "EuclidChallenge", "solution_module": "Euclid", "theorem_names": ["Euclid.exists_prime_gt", "Euclid.infinite_primes", "Euclid.mathlib_form"], "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}`.
- **R4.** `[PR1]` `euclid/forbidden.json` is `{"forbidden": ["Nat.exists_infinite_primes", "Nat.infinite_setOfPred_prime", "Nat.not_bddAbove_setOfPred_prime"]}`. Stage 1 requires a `forbidden.json` in every project directory: a JSON object with exactly the key `forbidden`, whose value is a list of unique strings (possibly empty). Any other shape is a stage-1 finding naming the file. The probe fixture projects under `tests/fixtures/` gain a `forbidden.json` too.
- **R5.** `[PR1]` `scripts/CheckProofs.lean` gains mode `forbidden <module> <name>...`. For each constant declared in `<module>` whose transitive dependency closure (types and values, across modules) contains a listed name, it prints `forbidden: <declared constant> reaches <name>` and exits 1. It prints `forbidden: unknown constant <name>` and exits 1 when a listed name is not in the environment. Otherwise it exits 0.
- **R6.** `[PR1]` `scripts/check-proofs.sh` runs the `forbidden` mode on every built module of a library, with that project's `forbidden.json` list, after the `axioms` mode, and fails the gate on a non-zero exit.
- **R7.** `[PR1]` `<project>/forbidden.json` is a reviewed file: `scripts/fidelity.sh`'s reviewed-file guard requires it to equal `HEAD`. `scripts/pre_push_plan.py` treats a change to any `forbidden.json` as it treats a change to `comparator.json`, triggering `stage1`, `fidelity <project>` and `check-proofs`.
- **R8.** `[PR1]` `euclid/Euclid/Basic.lean` proves the three R2 theorems under the same names and verbatim statements, and these sanity theorems: `theorem Euclid.exists_prime_gt_zero : ∃ p, 0 < p ∧ Nat.Prime p`, `theorem Euclid.exists_prime_gt_ten : ∃ p, 10 < p ∧ Nat.Prime p`, and `theorem Euclid.primes_not_bounded : ¬ ∃ N, ∀ p, Nat.Prime p → p ≤ N`. None of them reaches an R4 constant.
- **R9.** `[PR1]` `euclid/README.md` follows ADR-0002. Its math-to-Lean table cites `Euclid.exists_prime_gt`, `Euclid.infinite_primes` and `Euclid.mathlib_form`, and stage 2 resolves every cell. The root `README.md` Projects section lists `euclid`.
- **R10.** `[PR1]` `.github/workflows/euclid.yml` is the output of `python3 scripts/render_project_files.py --write`, and the renderer reports no drift.
- **R11.** `[PR1]` `worker/` holds `lean_worker.py` (the service), `settings.json` (the model settings), `DEPLOY.md` (the deployment contract) and `README.md`. The worker's tests are `tests/test_worker.py` and `tests/test_worker_client.py`.
- **R12.** `[PR1]` `GET /health` returns HTTP 200 with a JSON object holding exactly the keys `worker_rev` (40-hex), `lean_version`, `mathlib_rev` (the `mathlib` rev of the worker's `lake-manifest.json`), `model`, and `model_reachable` (boolean).
- **R13.** `[PR1]` `POST /check` takes `{"source", "theorem", "project"}` and returns `{"status": "pass"}`, or `{"status": "refused", "step": <step>, "detail": <text>}` where `<step>` is one of `splice`, `compile`, `timeout`, `replay`, `axioms`, `syntax`, `forbidden`.
- **R14.** `[PR1]` `POST /prove` takes `{"source", "theorem", "project", "attempts"}`, with `attempts` an integer from 1 to 8 (default 8; anything else is HTTP 400). It returns `{"status": "closed", "proof": <text>, "log": [...]}` or `{"status": "open", "log": [...]}`. Each log entry is `{"attempt": n, "outcome": <"pass" | "refused:<step>" | "no_proof">, "completion_tokens": n, "wall_s": x}`.
- **R15.** `[PR1]` While a job runs, every other `POST` gets HTTP 503 with `{"status": "busy"}`.
- **R16.** `[PR1]` Every candidate compile and check runs under `bwrap --unshare-all --new-session --die-with-parent --tmpfs /tmp --tmpfs /run --proc /proc --dev /dev`, with the toolchain and the worker checkout bound read-only and only the job directory bound writable.
- **R17.** `[PR1]` A candidate's compile and checks together are killed after `compile_timeout_s` from `worker/settings.json` (value 300), and the candidate is `refused` with step `timeout`.
- **R18.** `[PR1]` The job directory is deleted after every candidate, whatever its outcome.
- **R19.** `[PR1]` The worker reads its bind address from `LEAN_WORKER_BIND` (default `127.0.0.1:8082`) and the model base URL from `LEAN_WORKER_MODEL_URL` (default `http://127.0.0.1:8081`). No tracked file under `worker/`, `scripts/` or `tests/` contains the string `workstation`.
- **R20.** `[PR1]` `scripts/worker_client.py` reads `MATH_PROOFS_WORKER_URL`. When it is unset or empty, it exits 2 printing `MATH_PROOFS_WORKER_URL is not set: point it at a deployed lean worker (worker/DEPLOY.md)`. Before `check` or `prove`, when `/health`'s `mathlib_rev` differs from the local manifest's, it exits 1 printing `worker Mathlib <worker rev> != local <local rev>; bump the worker's pinned math-proofs SHA`.
- **R21.** `[PR1]` `tests/test_worker.py` runs the real pipeline against a fake model server, on a core-only fixture project `tests/fixtures/worker-probes/` (no Mathlib, so CI's `scripts` job fetches no Mathlib cache) whose `forbidden.json` lists `Nat.add_comm`. A known-good proof of the fixture's headline gives `closed`. A candidate citing `Nat.add_comm` gives `refused:forbidden`. A `sorry` candidate is refused. Unparseable output gives `no_proof`. A candidate that does not finish within a lowered timeout gives `refused:timeout`. Each containment probe from ai-config's spec 2026-12-05 (an `eval%` term running `IO.FS.writeFile`, `by_elab`, `run_conv`, `decide +native`) is refused by `/check` and leaves no file outside the job directory. Every thread pool it creates is sized by `lean_pool.workers`.
- **R22.** `[PR1]` No workflow under `.github/workflows/` references `MATH_PROOFS_WORKER_URL`, `lean_worker` or port `8082`.
- **R23.** `[PR1]` `worker/lean_worker.py` and `scripts/worker_client.py` import only the Python standard library, and `requirements-dev.txt` is unchanged.
- **R24.** `[PR1]` ADR-0006 records the worker's architecture (a checking service, source in math-proofs, deployed by ansible from a pinned SHA, off the merge path) and the citation ban. `docs/adr/README.md` indexes it.
- **R25.** `[PR1]` `CLAUDE.md` documents `worker/`, `forbidden.json`, the `forbidden` mode and `MATH_PROOFS_WORKER_URL`, and stays under its 30,000-byte ceiling.
- **R26.** `[PR1]` `worker/DEPLOY.md` states the contract of Design §4: a dedicated role (placeholder `lean_worker`) targeting the llama-server role's host group, the two facts it depends on (llama-server at `127.0.0.1:8081` serving `qwen4:35b-a3b`, on the same host), the pinned math-proofs SHA and elan sha256, the dedicated user, `lake exe cache get`, the unit settings `NoNewPrivileges=yes`, `ProtectSystem=strict`, `PrivateTmp=yes`, `MemoryMax`, `CPUQuota`, the environment of R19, the firewall rule, the molecule guard, and the bump procedure.
- **V1.** `make test` passes with euclid present. Paste the `Ran N tests ... OK` line, `make fidelity`, `make build` and `make check-proofs` output for `LIB=Euclid`, and the peak MemAvailable drop and wall time of `make check-proofs LIB=Euclid` on `claude`.
- **V2.** After the ansible role deploys PR1's merge SHA, `worker_client.py health` from `claude` shows that SHA, `Lean (version 4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and `model_reachable: true`.
- **V3.** Live containment: every R21 probe sent to the deployed `/check` is `refused`, and a canary path outside the worker's job directory on the host is unchanged afterwards (checked over ssh, before and after).
- **V4.** Live citation ban: a candidate `exact Nat.exists_infinite_primes n` for `Euclid.exists_prime_gt` sent to the deployed `/check` is `refused` with step `forbidden`.
- **V5.** Every theorem in `euclid/Euclid/Basic.lean`, posed with its proof replaced by `sorry`, is sent to the deployed `/prove`. The PR2 body records each one's status, attempts, completion tokens and wall time, and every `closed` proof passes `make fidelity` and `make check-proofs` locally.
- **V6.** The operator signs off the three R2 statements in the PR1 review.
- **N1.** CI never calls the worker, and no merge depends on it.
- **N2.** Neither the worker nor the client writes a challenge file, `comparator.json` or `forbidden.json`. The worker returns proof text, and edits stay with the session and operator.
- **N3.** math-proofs adds no Ansible role, systemd unit file or firewall rule. `worker/DEPLOY.md` describes them, and the deployment lives in terraform_ansible.
- **N4.** No new Python dependency.
- **N5.** The worker does not hold or read any credential.
