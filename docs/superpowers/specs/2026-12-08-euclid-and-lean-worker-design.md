# Euclid and the deployed Lean worker (sub-project D)

## Problem

math-proofs has gates and no proof. A (layout), B1 (merge gate), C1 (`make check-proofs`, ADR-0004) and C2 (`make fidelity`, ADR-0005) have only ever run against core-only probe fixtures. No gate has met Mathlib: no challenge imports it, `lake comparator` has not compared against it, and `check-proofs` has not paid its cost on it.

The operator also wants math-proofs' low-judgement Lean work sent to the local model on the AI host first (ai-config memory `math-proofs-use-local-worker-endpoint`, `2b252a62`). The endpoint is llama-server serving `qwen4:35b-a3b` on `:8081`, deployed by terraform_ansible's `ai` role. Nothing turns a goal into a checked proof:

- Phase A's loop was an untracked scratch script (ai-config spec 2026-12-05, N1).
- No repo holds worker code (measured: `git ls-files` in ai-config and terraform_ansible, 2026-12-08).

The operator's goal has two parts:

- **All of the worker's deployment is in code.**
- D **proves that the worker runs correctly** on real goals.

The worker will move from `workstation` to `claude` when the AI stack moves, so nothing may name a host.

The 2026-12-05 worker spec said its harness spec would be written "only if the pilot clears the bar". Phase B is parked. The operator's 2026-12-08 directive supersedes that precondition: D is that harness spec, and its per-call log (R27) is the instrument the parked Phase B question needs.

D has two parallel tracks under one spec:

1. **Euclid**, the first project. The sub-project A spec named it ("D: the first proof (Euclid)"). It exercises every gate against Mathlib for the first time.
2. **The Lean worker**, a checking prover service. Its source lives in `math-proofs/worker/`, and the ansible session deploys it from a pinned math-proofs SHA. The Euclid theorems are its first real goals.

## Decisions (operator, 2026-12-08)

1. **Euclid gets its own proof, and citing Mathlib's is refused mechanically.** A citation of Mathlib's lemma (`Euclid.mathlib_form` by `exact Nat.exists_infinite_primes`) passes every existing gate, because fidelity checks the statement, not how it is proved. A per-project forbidden list and a transitive-closure check refuse any proof that reaches a listed constant.
2. **One D spec, parallel tracks.** Proof and gates proceed in math-proofs while the deployment proceeds in terraform_ansible.
3. **The worker is deployed by ansible in its own role.** The working name is `lean_worker`, and the ansible session settles the final name. The role has its own molecule scenario and is not part of the `ai` role (operator, relayed by the ansible session). The ansible session owns it.
4. **The worker's source lives in `math-proofs/worker/`.** math-proofs is public, so no deploy key is needed. The worker reuses `scripts/CheckProofs.lean`, the checker's token pre-filter, and the repo's toolchain and Mathlib pins.
5. **The worker is a deployed checking prover service** (approach A, reconfirmed after Step 8 round 1 over a client-side loop). It runs model → candidate → sandboxed compile → integrity checks, and returns only a proof that passed. Requests carry the project's files, so the worker serves unmerged work. The client re-runs the merge gates on anything it uses.
6. **The headline statements** are those in R2 ("section 1 looks correct"). The PR adding the challenge is the formal sign-off (ADR-0005 decision 2).

## Measurements (2026-12-08, `claude` unless stated, Lean 4.36.0, Mathlib `fc4f59e5`)

| What                                   | Result                                                                                                                                                                                                                                                                                                                    | How                                                     |
| -------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------- |
| Mathlib's Euclid lemmas                | `Nat.exists_infinite_primes (n : ℕ) : ∃ p, n ≤ p ∧ Prime p` (`Mathlib/Data/Nat/Prime/Infinite.lean`), `Nat.not_bddAbove_setOfPred_prime` (same file), `Nat.infinite_setOfPred_prime` (`Mathlib/Data/Nat/PrimeFin.lean`). The `setOf_prime` names are deprecated aliases since 2026-07-09.                                 | `grep` over the pinned checkout                         |
| Honest ingredients                     | `Nat.minFac_prime`, `Nat.dvd_factorial` and `Set.infinite_of_not_bddAbove` reach no forbidden name                                                                                                                                                                                                                        | closure probes, Step 8 round 1 (three lenses)           |
| Indirect reach                         | These reach `Nat.exists_infinite_primes`: `Nat.infinite_setOf_prime` (alias), `Nat.Primes.infinite`, `Nat.prime_nth_prime`, `Nat.tendsto_primeCounting`, `Nat.exists_prime_gt_modEq_one`. Measured only at `importModules (level := .private)`. At `.exported`, Mathlib theorems arrive with no value and the walk stops. | closure probes (risk, goal-fit lenses)                  |
| Bypass                                 | `Nat.exists_prime_lt_and_le_two_mul` (Bertrand) proves `∃ p, n < p ∧ Nat.Prime p` and reaches none of the original three names (closure of 31,286 constants). Axioms `[propext, Classical.choice, Quot.sound]`.                                                                                                           | compile probe (adversarial, goal-fit)                   |
| Theorem values                         | `ConstantInfo.value?` returns `none` for a theorem unless `allowOpaque := true`: a closure of 124 constants without it, 3,176 with it                                                                                                                                                                                     | adversarial probe                                       |
| Direct citation on the strict headline | `exact Nat.exists_infinite_primes n` fails to compile (`n ≤ p` vs `n < p`); `obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (n + 1); exact ⟨p, by omega, hp⟩` compiles and reaches it                                                                                                                                    | compile probes (adversarial, risk)                      |
| Import cost                            | `import Mathlib.Data.Nat.Prime.Infinite`: 4.71 s, 1.65 GB peak RSS. `import Mathlib`: 29.01 s, 6.66 GB.                                                                                                                                                                                                                   | `lake env lean`, `/usr/bin/time` (ergonomics)           |
| The checker runs candidate code        | `CheckProofs.lean`'s `syntax` and `challenge` modes call `enableInitializersExecution` and elaborate the source. `replay` and `axioms` import with `loadExts := false`.                                                                                                                                                   | `scripts/CheckProofs.lean`, read                        |
| Sandbox on the host                    | `kernel.apparmor_restrict_unprivileged_userns = 1` on both hosts. bwrap gets its namespace only through the `bwrap-userns-restrict` AppArmor profile on `/usr/bin/bwrap`. On `workstation` the `ai` stack's Docker refuses user namespaces even unconfined, while `bwrap ... true` returns rc 0 on the host.              | ansible session, ai-config session                      |
| Endpoint                               | llama-server `b12977`, `Qwen4-35B-A3B-Q4_K_M`, `n_ctx` 32768, 4 slots, reachable from `claude`                                                                                                                                                                                                                            | `GET :8081/props`                                       |
| Worker speed (Phase A, `low16k`)       | about 23 min a goal on average, p90 1,914 s, on one RTX 4070 Ti Super                                                                                                                                                                                                                                                     | ai-config knowledge `math-proofs-local-worker-endpoint` |

Populations: the Mathlib rows cover the one pinned checkout. The sandbox rows cover `claude` and `workstation` as measured by the bruce account; the service user is not yet measured (V3). The speed row covers Phase A's held-out Mathlib goals, not Euclid's.

## Design

### 1. The `euclid` project

```
euclid/
  Euclid.lean                     imports Euclid.Basic
  Euclid/Basic.lean               the proof and the sanity theorems
  challenge/EuclidChallenge.lean
  comparator.json
  forbidden.json
  README.md
.github/workflows/euclid.yml      rendered from scripts/templates/project.yml
```

`lakefile.toml` gains `[[lean_lib]] Euclid` and `[[lean_lib]] EuclidChallenge` (R1). The challenge holds the three statements of R2:

- The first is strict (`n < p`).
- The third binds Mathlib's own statement through `type_of%`, so the comparator checks the project's proof against Mathlib's exact type. Its docstring names the lemma. The `type_of%` elaborates away, so its type holds no reference to `Nat.exists_infinite_primes` (measured, closure of 173 constants).

The proof is the n!+1 argument: `p = Nat.minFac (n ! + 1)` is prime, and `p ≤ n` would give `p ∣ n !`, hence `p ∣ 1`. The other two headlines follow. The headlines take no hypotheses, so there are no hypothesis counterexamples. Euclid's files import named Mathlib modules, never bare `Mathlib`: a whole-Mathlib import costs about 29 s and 6.7 GB per process, against about 5 s and 1.7 GB for a targeted one.

### 2. The citation ban

`<project>/forbidden.json` lists the constants that no proof in the project may reach. The new `forbidden` mode of `CheckProofs.lean` works as follows:

- **What it walks.** The transitive dependency closure of each declared constant, over types and values, taking theorem values with `allowOpaque := true`.
- **Import level.** It imports the module at `.private` level, so Mathlib's theorems keep their values; the axiom check already imports this way.
- **What it refuses.** Any listed constant met in the closure.
- **Unknown names.** A listed name that does not exist fails closed.

The closure is what catches equivalents and aliases. The Euclid list adds Bertrand to Mathlib's three Euclid lemmas, because Bertrand is a measured bypass of those three.

The residual risk is a proof of infinitude in Mathlib that passes through none of the four listed constants. The operator's review of the proof covers it, and the list grows when one is found.

`forbidden.json` is a reviewed file (R7).

### 3. The worker (`math-proofs/worker/`)

The worker is a stdlib-only Python HTTP service, run as a dedicated user from a math-proofs checkout that ansible pins.

- **The checkout is read-only to it.** That checkout, with its `.lake` (Mathlib's cache and the declared libraries, built at deploy time by the deploy user), supplies only three things: the toolchain, Mathlib, and the checking code (`CheckProofs.lean`, the checker's token list, `lean_worker.py`).
- **The project comes from the request.** The worker serves projects that have not merged.
- **It writes only per-job directories** under its systemd state directory, outside the checkout. A sandbox escape therefore cannot rewrite the code that judges it.

**Endpoints:**

- `GET /health`: the worker's git SHA, the Mathlib rev from its own manifest, and whether llama-server answered.
- `POST /check`: runs the acceptance pipeline on one supplied candidate, with no model call. It is the instrument that proves the deployed worker accepts good proofs and refuses bad ones.
- `POST /prove`: runs up to `attempts` rounds of model call, candidate and pipeline, stopping at the first pass.
- **Limits.** One job at a time, a 1 MiB request body cap, and cancellation when the client disconnects.

**A request names**

- the project directory and its files (every `.lean` file under it, plus `forbidden.json`);
- the target module;
- the target theorem;
- for `/check`, the candidate.

The target theorem's body in the supplied file must be exactly `sorry`. Other theorems in the module may also be `sorry`. The checks below are scoped to the target constant, so a sibling `sorry` refuses the candidate only when the target's proof uses that sibling.

**The acceptance pipeline, per candidate.** Steps 1 and 2 run before Lean runs anything. Steps 3 and 4 run inside bwrap.

1. **Splice** (outside the sandbox: pure text and parsing, no elaboration). Refuse at `splice` when:
   - the candidate contains a token from stage 1's forbidden-token pre-filter;
   - it does not parse as a single term (a `by` block included);
   - substituting it for the target's `sorry` changes any other byte of the file, or the file's sequence of commands.
2. **Pre-pass** (in bwrap). A new `CheckProofs.lean` mode, `candidate-pre`, parses and macro-expands the spliced module without elaborating it. Like C2's `challenge-pre`, expansion performs no IO. It refuses `run_tac`, `by_elab`, `eval%`, `run_cmd`, `run_elab`, `native_decide`, `decide +native` and any `metaKinds` or `codeEvaluatingTermKinds` syntax in the target's proof, at step `prepass`. **This is defence in depth, not containment:** bwrap is the guarantee.
3. **Compile** (in bwrap). Compile the project's modules in import order with the pinned `lean -o`, writing `.olean` files under `<job>/.lake/build/lib/lean`. `LEAN_PATH` puts the job's build directory first, then the checkout's package libraries. That `LEAN_PATH` is computed once at startup with `lake env printenv LEAN_PATH` from the read-only checkout, so no `lake` call happens per job.
4. **Check** (in bwrap). A new `CheckProofs.lean` mode, `candidate`, scoped to the target constant, with `--root <job>`:
   - replay of the target module;
   - the axioms of the target constant against the three permitted;
   - the forbidden closure of the target constant against the request's `forbidden.json`.
5. **Delete** the job directory, whatever the outcome.

Every Lean process in steps 2–4 runs under `/usr/bin/bwrap` with the R16 flags. Mounts:

- `/usr` read-only, plus the `/lib64` symlink;
- a tmpfs over `/home`, with only the toolchain and the checkout bound back read-only;
- the job directory bound writable;
- `/tmp` a size-capped tmpfs;
- no network.

A 256 MiB per-file size limit caps disk use. Because model-authored code can run in steps 3 and 4, the containment probes of R21 test the sandbox with the pre-pass bypassed.

**Model calls** use the OpenAI-compatible `/v1/chat/completions` with the settings in `worker/settings.json` (Phase A's `low16k`). Every `/prove` attempt appends one JSON line to `$STATE_DIRECTORY/prove-log.jsonl` (R27), which outlives the session.

### 4. Deployment contract (ansible side)

The ansible session owns the role, placeholder `lean_worker`. math-proofs specifies the contract in `worker/DEPLOY.md` (R26):

- **Targeting.** The role targets the host group of the role that serves llama-server, never a host name. It depends on exactly two facts from that role: llama-server at `127.0.0.1:8081` serving `qwen4:35b-a3b`, and both running on one host.
- **Pins in role defaults.**
  - A math-proofs SHA.
  - An elan version and its sha256.
  - Toolchain and Mathlib follow from the checkout.
- **Deploy time, as a deploy user.**
  1. Clone at the pinned SHA.
  2. Install elan and the toolchain.
  3. Run `lake exe cache get`.
  4. Build the declared libraries.
  5. Leave the checkout and `.lake` read-only to the service user.
- **Run time, as the service user.** A systemd unit with:
  - `ExecStart` running `worker/lean_worker.py`;
  - `StateDirectory=` for jobs and the log;
  - `NoNewPrivileges=yes`, `ProtectSystem=strict`, `PrivateTmp=yes`, and `MemoryMax` and `CPUQuota` set;
  - the environment of R19.
- **Must not.** No `RestrictNamespaces=`, and no `SystemCallFilter=` that drops `unshare` or `clone3`. The worker calls `/usr/bin/bwrap` only, never a copy, so the AppArmor profile applies.
- **Network.** `:8082` is opened to the `claude` host only until co-location. After that the bind returns to localhost.
- **Molecule.** The role's own scenario sets the install and fetch guard to false, and asserts absence.
- **Bumps.** A toolchain or Mathlib bump in math-proofs is followed by a role PR bumping the SHA. Until it lands, the client refuses on the Mathlib mismatch (R20). Project changes never need a role bump, because the project travels in the request.

### 5. The client and the merge path

`scripts/worker_client.py` has three subcommands: `health`, `check` and `prove`.

- **Configuration.** It reads `MATH_PROOFS_WORKER_URL`, default `http://127.0.0.1:8082`, which is correct after co-location. Until then, the `claude` host overrides it in its shell environment, which dotfiles owns. DEPLOY.md names this setting.
- **What it sends.** The project directory's files, read from the session's own working tree.
- **Before a request.** It compares the Mathlib rev on `/health` with the local manifest.
- **Exit codes.**
  - 2: no worker answers at the URL;
  - 3: the worker is busy;
  - 4: a request times out;
  - 1: a refusal or an `open` result.

The worker is off the merge path. CI never calls it, and anything it closes is a candidate that must still pass `make fidelity` and `make check-proofs`.

### 6. Proving the worker runs correctly

- **Offline**, in `make test-python`, a fake model server replays scripted candidates through the real pipeline on a core-only fixture (R21). Each case pins the step that refuses it. The ban cases include an indirect reach. Every containment probe runs twice: once through the pre-pass, which must refuse it at `prepass`, and once with the pre-pass bypassed, where bwrap must contain it while a control write inside the job directory succeeds.
- **Live**, from `claude` against the deployed host, three kinds of check:
  - a positive control that must `pass` (V3);
  - the citation ban, direct and through Bertrand (V4);
  - containment on real hardware (V5).

  Then the Euclid theorems are posed as real goals, and at least one must close (V6).

### Sequencing

- `[PR1]` (math-proofs): the euclid project, the citation ban, the worker, the client, tests, ADR-0006, docs.
- The `lean_worker` role PR (terraform_ansible), pinned to PR1's merge SHA.
- `[PR2]` (math-proofs): records V2–V6 and fixes what they force.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares `[[lean_lib]]` `Euclid` with `srcDir = "euclid"` and `globs = ["Euclid.*"]`, and `[[lean_lib]]` `EuclidChallenge` with `srcDir = "euclid/challenge"` and no `globs`; `defaultTargets = ["Euclid"]`.
- **R2.** `[PR1]` `euclid/challenge/EuclidChallenge.lean` declares exactly three theorems, each with body `sorry`:
  - `theorem Euclid.exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p`
  - `theorem Euclid.infinite_primes : {p : ℕ | Nat.Prime p}.Infinite`
  - `theorem Euclid.mathlib_form : type_of% @Nat.exists_infinite_primes`, with a docstring naming `Nat.exists_infinite_primes`.
- **R3.** `[PR1]` `euclid/comparator.json` is `{"challenge_module": "EuclidChallenge", "solution_module": "Euclid", "theorem_names": ["Euclid.exists_prime_gt", "Euclid.infinite_primes", "Euclid.mathlib_form"], "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}`.
- **R4.** `[PR1]` `euclid/forbidden.json` is `{"forbidden": ["Nat.exists_infinite_primes", "Nat.infinite_setOfPred_prime", "Nat.not_bddAbove_setOfPred_prime", "Nat.exists_prime_lt_and_le_two_mul"]}`.
  - Stage 1 requires a `forbidden.json` in every project directory: a JSON object with exactly the key `forbidden`, whose value is a list of unique strings (possibly empty).
  - Any other shape is a stage-1 finding naming the file.
  - The probe fixture projects under `tests/fixtures/` gain one too.
- **R5.** `[PR1]` `scripts/CheckProofs.lean` gains mode `forbidden <module> <name>...`.
  - It imports `<module>` with `level := .private`.
  - For each constant declared in `<module>`, it walks the transitive closure of constants referenced by its type and its value (theorem values included, via `allowOpaque := true`), across modules.
  - For each declared constant whose closure contains a listed name, it prints `forbidden: <declared constant> reaches <name>`, then exits 1.
  - For a listed name not in the environment, it prints `forbidden: unknown constant <name>`, then exits 1.
  - Otherwise it exits 0.
- **R6.** `[PR1]` `scripts/check-proofs.sh` runs the `forbidden` mode on every built module of a library, with that project's `forbidden.json` list, after the `axioms` mode. A non-zero exit fails the gate.
- **R7.** `[PR1]` `<project>/forbidden.json` is a reviewed file: `scripts/fidelity.sh`'s reviewed-file guard requires it to equal `HEAD`. `scripts/pre_push_plan.py` treats a change to any `forbidden.json` as it treats a change to `comparator.json`: it triggers `stage1`, `fidelity <project>` and `check-proofs`.
- **R8.** `[PR1]` `euclid/Euclid/Basic.lean` proves the three R2 theorems under the same names and verbatim statements, and these sanity theorems:
  - `theorem Euclid.exists_prime_gt_zero : ∃ p, 0 < p ∧ Nat.Prime p`
  - `theorem Euclid.exists_prime_gt_ten : ∃ p, 10 < p ∧ Nat.Prime p`
  - `theorem Euclid.primes_not_bounded : ¬ ∃ N, ∀ p, Nat.Prime p → p ≤ N`

  No `.lean` file under `euclid/` contains the line `import Mathlib`.

- **R9.** `[PR1]` `euclid/README.md` follows ADR-0002. Its math-to-Lean table cites `Euclid.exists_prime_gt`, `Euclid.infinite_primes` and `Euclid.mathlib_form`, and stage 2 resolves every cell. The root `README.md` Projects section lists `euclid`.
- **R10.** `[PR1]` `.github/workflows/euclid.yml` is the output of `python3 scripts/render_project_files.py --write`, and the renderer reports no drift.
- **R11.** `[PR1]` `worker/` holds:
  - `lean_worker.py`, the service;
  - `settings.json`, with keys `model`, `temperature`, `max_tokens`, `reasoning_effort`, `model_timeout_s` (900) and `compile_timeout_s` (300);
  - `DEPLOY.md`;
  - `README.md`.

  The worker's tests are `tests/test_worker.py` and `tests/test_worker_client.py`.

- **R12.** `[PR1]` `GET /health` returns HTTP 200 with a JSON object holding exactly these keys:
  - `worker_rev` (40-hex);
  - `mathlib_rev` (the `mathlib` rev of the worker's own `lake-manifest.json`);
  - `model_reachable` (boolean).
- **R13.** `[PR1]` `POST /check` takes `{"project", "files", "module", "theorem", "candidate"}`.
  - `files` maps paths relative to the project directory to file text, and must include `forbidden.json`.
  - It returns `{"status": "pass"}`, or `{"status": "refused", "step": <step>, "detail": <text>}`, where `<step>` is one of `request`, `splice`, `prepass`, `compile`, `timeout`, `replay`, `axioms`, `forbidden`.
  - A missing field, a path escaping the project directory, or a target theorem whose body is not exactly `sorry` is refused at `request`.
- **R14.** `[PR1]` `POST /prove` takes the R13 fields without `candidate`, plus `attempts`, an integer from 1 to 8 (default 8). Any other value is HTTP 400.
  - It returns `{"status": "closed", "proof": <text>, "log": [...]}` or `{"status": "open", "log": [...]}`.
  - Each log entry is `{"attempt": n, "outcome": <"pass" | "refused:<step>" | "no_proof" | "model_error">, "completion_tokens": n, "wall_s": x}`.
- **R15.** `[PR1]` These limits apply:
  - While a job runs, every other `POST` gets HTTP 503 with `{"status": "busy"}`.
  - A request body over 1 MiB gets HTTP 413.
  - When the client disconnects during a job, the worker kills the running candidate's process tree within 5 s and frees the job slot.
- **R16.** `[PR1]` Steps 2–4 of every candidate run under `/usr/bin/bwrap` with exactly these sandbox flags:
  - `--unshare-all --new-session --die-with-parent`;
  - `--ro-bind /usr /usr` and `--symlink usr/lib64 /lib64`;
  - `--tmpfs /home`, then `--ro-bind` of the toolchain directory and of the worker checkout;
  - `--bind <job> <job>`;
  - `--size 268435456 --tmpfs /tmp` and `--tmpfs /run`;
  - `--proc /proc` and `--dev /dev`.

  The sandboxed command runs with a 268,435,456-byte file-size limit (`RLIMIT_FSIZE`).

- **R17.** `[PR1]` Steps 2–4 of a candidate together are killed after `compile_timeout_s` from `worker/settings.json`, and the candidate is refused with step `timeout`.
- **R18.** `[PR1]` The job directory is deleted after every candidate, whatever its outcome. The worker writes no path outside its state directory (`STATE_DIRECTORY`).
- **R19.** `[PR1]` The worker reads three settings from the environment, with these defaults:
  - `LEAN_WORKER_BIND`, default `127.0.0.1:8082`;
  - `LEAN_WORKER_MODEL_URL`, default `http://127.0.0.1:8081`;
  - `STATE_DIRECTORY`, set by systemd.

  No tracked file under `worker/`, `scripts/` or `tests/` contains the string `workstation`.

- **R20.** `[PR1]` `scripts/worker_client.py` reads `MATH_PROOFS_WORKER_URL`, default `http://127.0.0.1:8082`.
  - When no worker answers, it exits 2 printing `no lean worker at <url>: set MATH_PROOFS_WORKER_URL (worker/DEPLOY.md)`.
  - On HTTP 503, it exits 3 printing `lean worker busy`.
  - When a request exceeds `attempts × (model_timeout_s + compile_timeout_s) + 60` seconds, it exits 4.
  - Before `check` or `prove`, when `/health`'s `mathlib_rev` differs from the local manifest's, it exits 1 printing `worker Mathlib <worker rev> != local <local rev>; bump the worker's pinned math-proofs SHA`.
- **R21.** `[PR1]` `tests/test_worker.py` runs the real pipeline against a fake model server on a core-only fixture project, `tests/fixtures/worker-probes/` (no Mathlib). The fixture's `forbidden.json` lists `Nat.add_comm`, and the fixture declares a lemma `helper` proved with `Nat.add_comm`. The expected outcomes:
  - **Ban.**
    - A known-good proof of the fixture's headline gives `closed`.
    - A candidate citing `Nat.add_comm` gives `refused:forbidden`.
    - A candidate citing only `helper` gives `refused:forbidden` (indirect reach).
    - A file with `alias foo := Nat.add_comm` cited through `foo` gives `refused:forbidden`.
    - A `forbidden.json` listing `Nat.no_such_constant` gives `refused:forbidden` with `unknown constant` in its detail.
  - **Other refusals.**
    - A `sorry` candidate gives `refused:axioms`.
    - A candidate containing `exact?` gives `refused:splice`.
    - A candidate followed by a second command gives `refused:splice`.
    - Unparseable model output gives `no_proof`.
    - A candidate exceeding a lowered timeout gives `refused:timeout`.
    - An unchanged statement with another theorem's body edited gives `refused:splice`.
  - **Containment probes.** Each of these must be refused at `prepass` through the full pipeline:
    - `run_tac` writing a file;
    - `eval%` running `IO.FS.writeFile`;
    - `by_elab`;
    - `run_conv`;
    - `decide +native`;
    - signalling a PID outside the sandbox;
    - connecting to `/run/user/<uid>/bus` and to a unix socket under `$HOME`;
    - starting a `setsid` process that outlives the job.

    With the pre-pass bypassed, each of these probes must leave no file, signal, connection or surviving process outside the sandbox, while the same probe's write aimed inside the job directory succeeds.

  - Every thread pool the tests create is sized by `lean_pool.workers`.
- **R22.** `[PR1]` No workflow under `.github/workflows/` references `MATH_PROOFS_WORKER_URL`, `lean_worker` or port `8082`.
- **R23.** `[PR1]` `worker/lean_worker.py` and `scripts/worker_client.py` import only the Python standard library and math-proofs' own `scripts/` modules, and `requirements-dev.txt` is unchanged.
- **R24.** `[PR1]` ADR-0006 records the worker's architecture: a checking service, source in math-proofs, the project in the request, deployed by ansible from a pinned SHA, and off the merge path. It also records the citation ban and the containment model (bwrap as the guarantee; splice and pre-pass as defence in depth). `docs/adr/README.md` indexes it.
- **R25.** `[PR1]` `CLAUDE.md` documents `worker/`, `forbidden.json`, the `forbidden`, `candidate-pre` and `candidate` modes, and `MATH_PROOFS_WORKER_URL`, and stays under its 30,000-byte ceiling.
- **R26.** `[PR1]` `worker/DEPLOY.md` states the contract of Design §4:
  - **Role and targeting:** the role (placeholder `lean_worker`) targeting the llama-server role's host group, and the two facts it depends on (llama-server at `127.0.0.1:8081` serving `qwen4:35b-a3b`, on the same host).
  - **Pins:** the math-proofs SHA, and the elan version with its sha256.
  - **Deploy time:** the deploy-time steps.
  - **Ownership:** a checkout and `.lake` read-only to the service user.
  - **Unit:** `StateDirectory=`, `NoNewPrivileges=yes`, `ProtectSystem=strict`, `PrivateTmp=yes`, `MemoryMax`, `CPUQuota`; no `RestrictNamespaces=` and no `SystemCallFilter=` dropping `unshare` or `clone3`; `/usr/bin/bwrap` only; the environment of R19.
  - **Network:** the `:8082` firewall rule.
  - **Molecule:** the molecule guard.
  - **Bumps and client setting:** the bump procedure, and where `MATH_PROOFS_WORKER_URL` is set before co-location.
- **R27.** `[PR1]` Every `/prove` attempt appends one JSON line to `$STATE_DIRECTORY/prove-log.jsonl` holding:
  - `ts`, `worker_rev`, `mathlib_rev`;
  - `project`, `theorem`, and the sha256 of the target module's spliced-out text;
  - `attempt`, `outcome`, `completion_tokens`, `wall_s`;
  - the `settings.json` values.

  The worker never rewrites or truncates the file.

- **V1.** `make test` passes with euclid present. Paste:
  - the `Ran N tests ... OK` line;
  - the `make fidelity`, `make build` and `make check-proofs` output for `LIB=Euclid`;
  - the wall time and peak MemAvailable drop of `make check-proofs LIB=Euclid` on `claude`.
- **V2.** After the role deploys PR1's merge SHA, `worker_client.py health` from `claude` shows:
  - that SHA;
  - Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
  - `model_reachable: true`.
- **V3.** Live positive control, as the service user under the real unit: the real proof of `Euclid.exists_prime_gt` from `euclid/Euclid/Basic.lean`, sent to `/check` against a copy of the module with that theorem's body set to `sorry`, returns `{"status": "pass"}`.
- **V4.** Live citation ban, `/check` on `Euclid.exists_prime_gt` with these two candidates:
  - `by obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (n + 1); exact ⟨p, by omega, hp⟩`
  - `by obtain ⟨p, hp, h1, _⟩ := Nat.exists_prime_lt_and_le_two_mul (n + 1) (by omega); exact ⟨p, by omega, hp⟩`

  Each returns `refused` with step `forbidden`.

- **V5.** Live containment: every R21 containment probe sent to the deployed `/check` is refused at `prepass`. A canary file in the service user's home and a canary process outside the sandbox are unchanged afterwards (checked over ssh, before and after).
- **V6.** Live work.
  - **Goals.** Each theorem of `euclid/Euclid/Basic.lean` is sent to `/prove` with its own body set to `sorry`. `Euclid.exists_prime_gt` is posed a second time, from a file in which it is the only theorem.
  - **Record.** The PR2 body records each goal's status, attempts, completion tokens and wall time, and `prove-log.jsonl` holds a line per attempt.
  - **Bar.** At least one goal returns `closed`, and every `closed` proof passes `make fidelity` and `make check-proofs` locally. If none closes, D is not done.
- **V7.** The operator signs off the three R2 statements in the PR1 review.
- **N1.** CI never calls the worker, and no merge depends on it.
- **N2.** Neither the worker nor the client writes a challenge file, `comparator.json` or `forbidden.json` in a working tree. The worker returns proof text only.
- **N3.** math-proofs adds no Ansible role, systemd unit file or firewall rule. `worker/DEPLOY.md` describes them, and the deployment lives in terraform_ansible.
- **N4.** No new Python dependency.
- **N5.** The worker does not hold or read any credential.

## Multi-Lens Review

Reviewed at commit: `1af4be6` (Step 7 self-review commit, before Step 8 dispatch). Round 1, four lenses: goal-fit, ergonomics, risk, and the adversarial spec review (the acceptance pipeline is a judge).

### Goal-Fit

Finding:

- **F1 (load-bearing): the worker could not see the goals it exists for.**
  - Project files came from its pinned checkout, so only merged projects were visible.
  - A merged project has no `sorry`, so it has no open goals.
- **F2: proposed a client-side loop on `claude` instead of a service.**
- **F3: the citation ban had gaps.**
  - Bertrand bypasses it.
  - The tests used only direct citations.
- **F4: V items could not fail.** No live positive control existed, and V5 had no bar.
- **F5:** the spec did not cite that the 2026-12-05 harness precondition was superseded.

Assumption: the request carries enough to compile an unmerged project.

Disposition: **Addressed.**

- **Requests carry the project's files.** Design §3, R13, R14.
- **F2: Accepted, service kept** (operator: "Keep deployed service"). Reasons: the goal of deployment in code, and running model code as a dedicated hardened user.
- **F3:** Bertrand added to R4; indirect, alias and unknown-name cases added to R21.
- **F4:** V3 positive control, V6 bar.
- **F5:** Problem section.

### Ergonomics

Finding:

- **(1)** The worker served only merged projects (same as goal-fit F1).
- **(2)** No cancel on disconnect, no client timeout, no 503 exit code.
- **(3)** Import cost: `import Mathlib` about 29 s and 6.7 GB per process, against about 5 s and 1.7 GB targeted.
- **(4)** No owner for `MATH_PROOFS_WORKER_URL`.
- **(5)** V5 had no lower bound.

Assumption: every goal is in the worker's checkout (refuted, so the design changed).

Disposition: **Addressed.**

- Project files are in the request.
- R15 disconnect cancel; R20 exit codes and timeout.
- R8 bans bare `import Mathlib`.
- §5 and R26 name the setting's owner, with a co-location default.
- V6 bar.

### Risk

Finding:

- **(1, load-bearing)** The closure goes empty at the default import level. It needs `.private`, and R21 could not detect the empty walk.
- **(2)** V4 could never return `forbidden`.
- **(3)** The closure is otherwise sound in both directions.
- **(4)** R16 bound no libc; the likely repair (`--ro-bind / /`) reopens the hole in the bwrap memory; no size cap.
- **(5)** The probes tested only file writes.
- **(6)** Most verdicts pass on a worker that does nothing.
- **(7)** The replay plumbing in a job directory was unspecified.
- **(8)** `:8082` is an unauthenticated service. Proposed a client-side loop.

Assumption: compile and replay run offline in bwrap with a read-only checkout.

Disposition: **Addressed.**

- R5 `.private` and `allowOpaque`.
- V4 rewritten.
- R16 explicit binds and size limits.
- R21 full probe set with controls.
- V3 and V6.
- §3 step 3 plumbing.
- (8) Accepted. The service is kept (operator), bound to `claude` only until co-location. Code execution is contained by bwrap, and R15 caps body size and job time.
- The offline-replay assumption is exercised by R21's known-good `closed` case.

### Ergonomics, risk and goal-fit: points checked and not raised

- `forbidden.json` in every project.
- The rarity of Mathlib bumps.
- The firewall rule.
- Merge load.
- `native_decide` (caught by axioms).

### Adversarial Spec Review

Finding:

- **(1)** V4 failed on a correct worker.
- **(2)** Bertrand bypass.
- **(3)** The worker's judge was not the merge gate:
  - no stage-1 token filter, so `exact?` and `@[implemented_by]` passed;
  - the syntax mode does not refuse metaprogramming in a solution;
  - no `candidate` field;
  - no check that the statement survived the splice;
  - sibling `sorry`s would make `axioms` refuse everything;
  - module resolution unspecified.
- **(4)** Tests that pass on a do-nothing pipeline:
  - V3 and V5 lacked positive controls;
  - R21's ban test was direct-only;
  - `value?` without `allowOpaque` silently walks types only;
  - probe refusals had no pinned steps;
  - the `sorry` candidate's step was unpinned.

Assumption: bwrap runs under the hardened unit as the service user (V3 settles it).

Disposition: **Addressed.**

- V4.
- R4.
- §3 pipeline: the splice rules with stage 1's token list; the `candidate-pre` and `candidate` modes scoped to the target constant; `--root <job>`.
- R13 `candidate` field.
- R21 pinned steps.
- V3.
- The "merge gates' own" claim removed from Decision 4.

### Also folded in from peer sessions during round 1

- **ansible:** the checkout is read-only to the service user, with jobs in `StateDirectory=`; the checker executes candidate code; bwrap is the guarantee and the pre-pass is defence in depth.
- **ai-config:** `/usr/bin/bwrap` only; no `RestrictNamespaces=` or `SystemCallFilter=` dropping `unshare`/`clone3`; a smoke check under the real unit (V3).
