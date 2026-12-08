# Euclid and the deployed Lean worker (sub-project D)

## Problem

math-proofs has gates and no proof. A (layout), B1 (merge gate), C1 (`make check-proofs`, ADR-0004) and C2 (`make fidelity`, ADR-0005) have only ever run against core-only probe fixtures. No gate has met Mathlib: no challenge imports it, `lake comparator` has not compared against it, and `check-proofs` has not paid its cost on it.

The operator wants math-proofs' low-judgement Lean work sent first to the local model on the AI host (ai-config memory `math-proofs-use-local-worker-endpoint`, `2b252a62`). The endpoint is llama-server serving `qwen4:35b-a3b` on `:8081`, deployed by terraform_ansible's `ai` role. Nothing turns a goal into a checked proof:

- Phase A's loop was an untracked scratch script (ai-config spec 2026-12-05, N1).
- No repo holds worker code (measured: `git ls-files` in ai-config and terraform_ansible, 2026-12-08).

The operator's goal is twofold:

- **All of the worker's deployment is in code.**
- D **proves the worker runs correctly** on real goals.

The worker will move from `workstation` to `claude` when the AI stack moves. Nothing may name a host, and the sandbox must be measured on every host it runs on, because kernel and unit restrictions can differ.

The 2026-12-05 worker spec said its harness spec is written "only if the pilot clears the bar"; Phase B is parked. The operator's 2026-12-08 directive supersedes that precondition, and D is that harness spec.

D has two parallel tracks under one spec (operator, after Step 8 round 2: "Keep one D, round 3"):

1. **Euclid**, the first project, named in the sub-project A spec ("D: the first proof (Euclid)"). It exercises every gate against Mathlib for the first time.
2. **The Lean worker**, a deployed service whose source lives in `math-proofs/worker/`.
   - **Deployment:** the ansible session deploys it from a pinned math-proofs SHA.
   - **Its pass:** the merge gate's own checks, run in a sandbox on a project the request supplies.

## Decisions (operator, 2026-12-08)

1. **Euclid gets its own proof; citing Mathlib's is refused mechanically.** Citing Mathlib's lemma (`Euclid.mathlib_form` by `exact Nat.exists_infinite_primes`) passes every existing gate, because fidelity checks the statement and not how it is proved. A per-project forbidden list and a transitive-closure check refuse any proof that reaches a listed constant.
2. **One D spec, parallel tracks**, kept after round 2.
3. **The worker is deployed by ansible in its own role.** The placeholder name is `lean_worker`; the ansible session settles the final name. The role has its own molecule scenario. The ansible session owns it.
4. **The worker's source lives in `math-proofs/worker/`.** math-proofs is public, so no deploy key is needed. The worker reuses `scripts/CheckProofs.lean` and the checker's token filter, and the repo pins its toolchain and Mathlib.
5. **The worker is a deployed checking service.** This is approach A, reconfirmed over a client-side loop.
   - **What it serves:** requests carry the project's files, so it serves unmerged work.
   - **What its `pass` means:** the merge gate's checks on every supplied module.
   - **Re-check:** the client re-runs the real gates on anything it uses.
6. **The headline statements** are those in R2 ("section 1 looks correct"). The PR adding the challenge is the formal sign-off.
7. **V6 bar:** at least one sibling goal closes. The isolated `Euclid.exists_prime_gt` is posed and recorded, and whether it closes is a measurement, not a gate ("Isolated goal recorded, not required").

## Measurements (2026-12-08, Lean 4.36.0, Mathlib `fc4f59e5`)

| What                                    | Result                                                                                                                                                                                                                                                                           | How                                |
| --------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------- |
| Mathlib's Euclid lemmas                 | `Nat.exists_infinite_primes (n : ℕ) : ∃ p, n ≤ p ∧ Prime p` and `Nat.not_bddAbove_setOfPred_prime` (`Mathlib/Data/Nat/Prime/Infinite.lean`). `Nat.infinite_setOfPred_prime` (`Mathlib/Data/Nat/PrimeFin.lean`). The `setOf_prime` names are deprecated aliases since 2026-07-09. | `grep`, pinned checkout            |
| Honest ingredients                      | `Nat.minFac_prime`, `Nat.dvd_factorial` and `Set.infinite_of_not_bddAbove` reach no forbidden name.                                                                                                                                                                              | closure probes, Step 8 r1          |
| Indirect reach (`.private` import only) | `Nat.infinite_setOf_prime`, `Nat.Primes.infinite`, `Nat.prime_nth_prime`, `Nat.tendsto_primeCounting` and `Nat.exists_prime_gt_modEq_one` reach `Nat.exists_infinite_primes`. At `.exported`, Mathlib theorems carry no value and the walk stops.                                | closure probes, r1                 |
| Bertrand bypass                         | `Nat.exists_prime_lt_and_le_two_mul` (in `Mathlib.NumberTheory.Bertrand`) proves the strict headline and reaches none of the first three names. It is **not** in the environment under Euclid's targeted imports.                                                                | compile probes, r1 and r2          |
| Theorem values                          | `value?` returns `none` for theorems unless `allowOpaque := true`: 124 constants without it, 3,176 with it.                                                                                                                                                                      | probe, r1                          |
| Import cost                             | `import Mathlib.Data.Nat.Prime.Infinite` takes 4.71 s and 1.65 GB; `import Mathlib` takes 29.01 s and 6.66 GB; Bertrand's module takes 2.29 s and 2.8 GB.                                                                                                                        | `/usr/bin/time`, r1 and r2         |
| The checker runs candidate code         | The `syntax` and `challenge` modes call `enableInitializersExecution` and elaborate.                                                                                                                                                                                             | `scripts/CheckProofs.lean`         |
| Sandboxed checker needs a sysroot       | With the toolchain hidden by `--tmpfs /home`, `lean --run CheckProofs.lean` fails with `could not execute external process 'lean'` (`findSysroot`). With `LEAN_SYSROOT=<toolchain>` it replays clean.                                                                            | bwrap probe, `claude`, r2          |
| Job dir shadows Mathlib                 | A job file `Mathlib/Tactic/Ring.lean` built first on `LEAN_PATH` replaced Mathlib's module.                                                                                                                                                                                      | bwrap probe, r2                    |
| Option drift                            | Plain `lean` without `-DautoImplicit=false` auto-binds `m` in `n < m + n + 1`. The lakefile option refuses it.                                                                                                                                                                   | probe, r2                          |
| One-module replay                       | Replaying only the target accepts a proof that uses a sibling `bogus : False` added under `debug.skipKernelTC`.                                                                                                                                                                  | probe `Sib.lean`, r2               |
| Kill on cancel                          | SIGKILL of the outer bwrap (`--unshare-all --die-with-parent`) left no `setsid` survivor (2 to 0).                                                                                                                                                                               | probe, r2                          |
| Host kernels                            | `claude` runs 7.0.0-43 and `workstation` 7.0.0-44. Both have `apparmor_restrict_unprivileged_userns=1`, `apparmor_restrict_unprivileged_unconfined=1`, `unprivileged_userns_clone=1` and bwrap 0.11.1. The full R16 flag set returns rc 0 from a login shell on both.            | `sysctl`, `bwrap`, this session    |
| Unit properties vs bwrap (user manager) | On both hosts under `systemd-run --user`: none gives rc 0, `NoNewPrivileges=yes` gives rc 0, `PrivateTmp=yes` is **refused**, `ProtectSystem=strict` is **refused** (`No permissions to create a new namespace`).                                                                | `systemd-run --user`, this session |
| Endpoint                                | llama-server `b12977`, `n_ctx` 32768, 4 slots.                                                                                                                                                                                                                                   | `GET :8081/props`                  |
| Worker speed (Phase A, `low16k`)        | About 23 min a goal on average; p90 1,914 s. A foreground tool call is capped at 600 s.                                                                                                                                                                                          | ai-config knowledge entry          |

Populations:

- **Mathlib rows:** the one pinned checkout.
- **Host rows:** the bruce account on both hosts.
- **Unit-property row:** the _user_ service manager only, where `PrivateTmp` and `ProtectSystem` are built on a user namespace. A system unit with `User=` builds them on root's mount namespace instead and is **unmeasured**. The startup self-test (R29) and V2 settle it per host, and V2 runs again whenever the role targets a new host.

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

`lakefile.toml` gains the two libraries (R1), and the challenge holds the three statements of R2:

- The first is strict (`n < p`).
- The third binds Mathlib's own statement through `type_of%`, which elaborates away (measured, no residual reference).

The proof is the n!+1 argument: `p = Nat.minFac (n ! + 1)` is prime, and `p ≤ n` would give `p ∣ n !`, hence `p ∣ 1`.

The headlines take no hypotheses, so there are no hypothesis counterexamples. Euclid imports named Mathlib modules, never bare `Mathlib`.

### 2. The citation ban

`<project>/forbidden.json` maps each forbidden constant to the Mathlib module that declares it. Two `CheckProofs.lean` modes enforce it:

- **`forbidden-names`** imports each declaring module and confirms the constant exists, so a Mathlib rename fails closed instead of silently emptying the list.
- **`forbidden`** imports the project module at `.private` level. It walks each declared constant's transitive closure over types and values (theorem values via `allowOpaque := true`), and refuses any listed constant it meets. A listed name absent from the module's environment cannot be reached, so it is skipped; `forbidden-names` checks that it exists at all.

Euclid's list holds Mathlib's three Euclid lemmas and Bertrand. Bertrand's module is not in Euclid's imports, so citing it needs an import, which only a reviewed PR can add. The closure catches it if one does.

The residual risk is a Mathlib proof of infinitude that passes through no listed constant. The operator's review of the proof covers it, and the list grows when one is found.

`forbidden.json` is a reviewed file.

### 3. The worker (`math-proofs/worker/`)

A stdlib-only Python HTTP service, run as a dedicated user from a math-proofs checkout that ansible pins.

**The checkout is read-only to the worker.** It supplies four things:

- the toolchain;
- Mathlib (cache and `.olean` files readable by the service user);
- the checking code (`CheckProofs.lean`, the checker's token filter, `lean_worker.py`);
- the `leanOptions` in `lakefile.toml`, passed to every compile as `-D` flags.

The project comes from the request. The worker writes only under its systemd state directory.

**Endpoints:**

- `GET /health` reports the worker's git SHA, its Mathlib rev, whether llama-server answered, and the sandbox self-test result (R29).
- `POST /check` checks one supplied candidate, synchronously.
- `POST /jobs` starts a prove job and returns its id. `GET /jobs/<id>` returns its state and log so far. `DELETE /jobs/<id>` cancels it.
- Proving is asynchronous because a goal's p90 (1,914 s) exceeds a session's 600 s foreground call. A job keeps running whether or not the client is connected. Results stay in the state directory for 24 h.
- One check or job runs at a time; anything else gets `503`.
- Within a job, up to `parallel_attempts` (4) model calls run concurrently, one per llama-server slot. Their candidates are checked one at a time.

**A request names:**

- the project directory;
- its solution-library files (every `.lean` file under the project directory except `challenge/`, plus `forbidden.json`);
- the target module and theorem;
- for `/check`, the candidate.

**Validation, before Lean runs** (refusals at step `request`):

- The project name must match `^[a-z][a-z0-9-]*$`.
- Every file path must be `forbidden.json` or match `^[A-Z][A-Za-z0-9_]*(/[A-Z][A-Za-z0-9_]*)*\.lean$`, with its first component equal to the project's library name. No supplied module can shadow `Init`, `Lean`, `Std`, `Mathlib` or another package.
- No request file and no candidate may contain a token from stage 1's forbidden-token filter.
- The target's body must be `sorry` or `by sorry`.
- The body must be at most 1 MiB.

**The pipeline, per candidate.** Every step after the splice runs in its own bwrap (R16) and writes only to size-capped tmpfs mounts. Build output leaves a sandbox only as a tar stream on stdout, which the worker caps at 512 MiB and unpacks into the job directory (regular files only, paths confined). So disk use is bounded, and no step can rewrite another step's output.

1. **Splice** (outside the sandbox, pure text): substitute the candidate for the target's `sorry`.
2. **Pre-pass:** the new mode `candidate-pre` parses and macro-expands every request module without elaborating it. Imports are resolved against Mathlib and the already-built request modules, so the request's modules are pre-passed in import order, each one after its dependencies are built.
   - It refuses metaprogramming in any request module: `metaKinds`, `codeEvaluatingTermKinds`, `run_tac`, `run_cmd`, `run_elab`, `run_conv`, `by_elab`, `eval%`, `initialize` and `builtin_initialize`.
   - It refuses a target proof that is not a single term, or a spliced file whose command sequence differs from the original's.
   - This is defence in depth; bwrap is the guarantee.
3. **Build:** compile every request module in import order with `lean -o` and the lakefile's `-D` options. Each module is compiled after its dependencies, in its own sandbox, with the already-built `.olean` files bound read-only.
4. **Check:** this sandbox binds every built `.olean` read-only. It runs:
   - C1's `replay`, `axioms` and `syntax` modes on **every** request module;
   - the new mode `candidate` on the target constant: its axioms against the three permitted, and its forbidden closure against the request's `forbidden.json`;
   - `forbidden-names` on that list.
5. **Delete** the job directory.

A candidate passes only if every step does, so a `pass` means what the merge gate's checks mean on those modules.

**Model calls** use `/v1/chat/completions` with the settings in `worker/settings.json` (`low16k`). Each attempt appends one line to `$STATE_DIRECTORY/prove-log.jsonl` (R27), an audit trail of what the worker was asked and what it returned.

### 4. Deployment contract (ansible side)

The ansible session owns the role (placeholder `lean_worker`); `worker/DEPLOY.md` (R26) holds the contract.

- **Host.** The role targets the host group of the role that serves llama-server. It depends on two facts only: llama-server at `127.0.0.1:8081` serving `qwen4:35b-a3b`, on the same host.
- **Pins.** The role pins a math-proofs SHA and an elan version with its sha256. Toolchain and Mathlib follow from the checkout.
- **Deploy time, as a deploy user.**
  1. Clone at the pinned SHA.
  2. Install elan and the toolchain.
  3. Run `lake exe cache get`.
  4. Make the checkout, `.lake` and `~/.elan` readable but not writable by the service user. Mathlib's cache files arrive mode 0600.

  The role does not build project libraries: projects travel in requests.

- **Run time, as the service user.** A systemd **system** unit with:
  - `ExecStart` running `worker/lean_worker.py`;
  - `StateDirectory=`;
  - `NoNewPrivileges=yes`, `MemoryMax` and `CPUQuota`;
  - the environment of R19;
  - `/usr/bin/bwrap` only;
  - no `RestrictNamespaces=`, and no `SystemCallFilter=` dropping `unshare` or `clone3`.

  `PrivateTmp=yes` and `ProtectSystem=strict` are wanted, but both are measured to break bwrap under the user manager. The role includes each only if the deployed worker's `/health` still reports `sandbox_ok: true` with it. If neither works, the ansible session chooses between dropping them and a dedicated AppArmor profile, and records why.

- **Deploy check.** After every deploy, the role asserts that `/health` reports `sandbox_ok: true` and the pinned SHA. A host whose restrictions block the sandbox fails the deploy.
- **Network.** `:8082` is open to the `claude` host only until co-location, after which the bind is localhost.
- **Molecule.** The role's own scenario sets the install guard false and asserts absence.
- **Bumps.** A role PR bumps the SHA on a change to `lean-toolchain`, `lake-manifest.json`, `worker/`, `scripts/CheckProofs.lean` or `scripts/check_project_readmes.py`. A play-time override of the SHA deploys a branch for pre-merge iteration.

### 5. The client and the merge path

`scripts/worker_client.py` has these subcommands:

- `health`;
- `check <project> <theorem> <candidate-file>`;
- `prove <project> <theorem> [--wait] [--apply]`;
- `status <job-id>`;
- `cancel <job-id>`.

It reads the project's solution files from the working tree, and replaces the target's body with `sorry` **in memory**, so posing an already-proved theorem never touches the tree.

- **`--wait`** polls until the job ends. Sessions run it in the background.
- **`--apply`** splices a `closed` proof into the module file, the one write the client makes.
- **URL.** It reads `MATH_PROOFS_WORKER_URL`, default `http://127.0.0.1:8082`. Before co-location, the `claude` host overrides it in its shell environment, which dotfiles owns.
- **Version checks.**
  - It refuses when `/health`'s Mathlib rev differs from the local manifest's.
  - It warns when `worker_rev` is not an ancestor of the local `HEAD`.

The worker is off the merge path. CI never calls it, and anything it closes still passes `make fidelity` and `make check-proofs`.

### 6. Proving the worker runs correctly

**Offline**, in `make test-python`, a fake model server drives the real pipeline on a core-only fixture (R21):

- Every refusal case is pinned to the step that must refuse it.
- The ban cases include an indirect reach through a lemma in a separate `module` file, which exercises the `.private` import.
- The containment probes run in two ways. Through the pipeline, they must be refused at `prepass`. Called directly on the sandbox function, they must be contained, while a control write to the sandbox's tmpfs appears in the tar stream.

**Live**, on each host the role targets, as the service user under the real unit:

- V2: `/health` with `sandbox_ok`.
- V3: a positive control.
- V4: the ban, direct, through Bertrand, and through a deprecated alias.
- V5: containment via the worker's `sandbox-probe` entry point, run in a transient unit with the real unit's properties.
- V6: Euclid goals as jobs.

### Sequencing

- `[PR1]` math-proofs: euclid, the ban, the worker, the client, tests, ADR-0006, docs.
- The `lean_worker` role PR, pinned to PR1's merge SHA. Pre-merge iteration may use a branch SHA.
- `[PR2]` math-proofs: V2–V6 per host, and any fixes they force.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares `[[lean_lib]]` `Euclid` with `srcDir = "euclid"` and `globs = ["Euclid.*"]`, and `[[lean_lib]]` `EuclidChallenge` with `srcDir = "euclid/challenge"` and no `globs`. It sets `defaultTargets = ["Euclid"]`.
- **R2.** `[PR1]` `euclid/challenge/EuclidChallenge.lean` declares exactly three theorems, each with body `sorry`: `theorem Euclid.exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p`, `theorem Euclid.infinite_primes : {p : ℕ | Nat.Prime p}.Infinite`, and `theorem Euclid.mathlib_form : type_of% @Nat.exists_infinite_primes`. The last carries a docstring naming `Nat.exists_infinite_primes`.
- **R3.** `[PR1]` `euclid/comparator.json` is `{"challenge_module": "EuclidChallenge", "solution_module": "Euclid", "theorem_names": ["Euclid.exists_prime_gt", "Euclid.infinite_primes", "Euclid.mathlib_form"], "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}`.
- **R4.** `[PR1]` `euclid/forbidden.json` is `{"forbidden": {"Nat.exists_infinite_primes": "Mathlib.Data.Nat.Prime.Infinite", "Nat.not_bddAbove_setOfPred_prime": "Mathlib.Data.Nat.Prime.Infinite", "Nat.infinite_setOfPred_prime": "Mathlib.Data.Nat.PrimeFin", "Nat.exists_prime_lt_and_le_two_mul": "Mathlib.NumberTheory.Bertrand"}}`. Stage 1 requires a `forbidden.json` in every project directory, the probe fixture projects under `tests/fixtures/` included. It must be a JSON object with exactly the key `forbidden`, whose value is an object mapping constant names to module names, possibly empty. Any other shape is a stage-1 finding naming the file.
- **R5.** `[PR1]` `scripts/CheckProofs.lean` gains mode `forbidden <module> <name>...`. It imports `<module>` with `level := .private`. For each constant declared in `<module>`, it walks the transitive closure of constants referenced by its type and value, taking theorem values via `allowOpaque := true`, across modules. For each declared constant whose closure contains a listed name, it prints `forbidden: <declared constant> reaches <name>`, then exits 1; otherwise it exits 0. A listed name absent from the environment is skipped.
- **R6.** `[PR1]` `scripts/CheckProofs.lean` gains mode `forbidden-names <name> <module>...`. For each pair it imports `<module>` and prints `forbidden: unknown constant <name> in <module>`, then exits 1, when `<name>` is not declared there. Otherwise it exits 0. `scripts/check-proofs.sh` runs `forbidden-names` once per library with the project's list, and runs `forbidden` on every built module after `axioms`. Either one exiting non-zero fails the gate.
- **R7.** `[PR1]` `scripts/fidelity.sh`'s reviewed-file guard requires `<project>/forbidden.json` to equal `HEAD`. `scripts/pre_push_plan.py` treats a change to any `forbidden.json` as it treats a change to `comparator.json`: it triggers `stage1`, `fidelity <project>` and `check-proofs`.
- **R8.** `[PR1]` `euclid/Euclid/Basic.lean` proves the three R2 theorems under the same names and verbatim statements. It also proves `theorem Euclid.exists_prime_gt_zero : ∃ p, 0 < p ∧ Nat.Prime p`, `theorem Euclid.exists_prime_gt_ten : ∃ p, 10 < p ∧ Nat.Prime p` and `theorem Euclid.primes_not_bounded : ¬ ∃ N, ∀ p, Nat.Prime p → p ≤ N`. No `.lean` file under `euclid/` contains the line `import Mathlib`.
- **R9.** `[PR1]` `euclid/README.md` follows ADR-0002, and its math-to-Lean table cites `Euclid.exists_prime_gt`, `Euclid.infinite_primes` and `Euclid.mathlib_form`. Stage 2 resolves every cell. The root `README.md` Projects section lists `euclid`.
- **R10.** `[PR1]` `.github/workflows/euclid.yml` is the output of `python3 scripts/render_project_files.py --write`, and the renderer reports no drift.
- **R11.** `[PR1]` `worker/` holds `lean_worker.py` (the service and a `sandbox-probe <file>` entry point), `settings.json`, `DEPLOY.md` and `README.md`. `settings.json` has keys `model`, `temperature`, `max_tokens`, `reasoning_effort`, `model_timeout_s` (900), `compile_timeout_s` (300), `parallel_attempts` (4) and `job_retention_h` (24). The worker's tests are `tests/test_worker.py` and `tests/test_worker_client.py`.
- **R12.** `[PR1]` `GET /health` returns HTTP 200 with a JSON object holding exactly `worker_rev` (40-hex), `mathlib_rev` (the `mathlib` rev of the worker's own `lake-manifest.json`), `model_reachable` (boolean), `sandbox_ok` (boolean) and `sandbox_detail` (text, empty when `sandbox_ok`).
- **R13.** `[PR1]` `POST /check` takes `{"project", "files", "module", "theorem", "candidate"}`. `files` maps file paths relative to the project directory to file text. It returns `{"status": "pass"}`, or `{"status": "refused", "step": <step>, "detail": <text>}`, where `<step>` is one of `request`, `prepass`, `build`, `timeout`, `replay`, `axioms`, `syntax`, `forbidden`. It refuses at `request` when: a field is missing; the project name does not match `^[a-z][a-z0-9-]*$`; a file path is neither `forbidden.json` nor matches `^[A-Z][A-Za-z0-9_]*(/[A-Z][A-Za-z0-9_]*)*\.lean$` with its first component equal to the project's library name; `forbidden.json` is absent; a file or the candidate contains a token matched by `FORBIDDEN_RE` of `scripts/check_project_readmes.py`; the target theorem's body is neither `sorry` nor `by sorry`.
- **R14.** `[PR1]` `POST /jobs` takes the R13 fields without `candidate`, plus `attempts`, an integer from 1 to 8 (default 8). It returns HTTP 202 `{"job_id": <id>}`. `GET /jobs/<id>` returns `{"state": <"running" | "closed" | "open" | "cancelled">, "proof": <text or null>, "log": [...]}`. Each log entry is `{"attempt": n, "outcome": <"pass" | "refused:<step>" | "no_proof" | "model_error">, "completion_tokens": n, "wall_s": x}`. `DELETE /jobs/<id>` cancels a running job and returns `{"state": "cancelled"}`. An unknown or expired id gets HTTP 404. A job keeps running when its client disconnects.
- **R15.** `[PR1]` While a check or job runs, any other `POST` gets HTTP 503 with `{"status": "busy"}`. A request body over 1 MiB gets HTTP 413. Within a job, at most `parallel_attempts` model calls run at once, and candidates are checked one at a time. Cancelling or timing out a candidate sends SIGKILL to its bwrap process.
- **R16.** `[PR1]` Every pipeline step after the splice, and the R29 self-test, runs as `/usr/bin/bwrap --clearenv --unshare-all --new-session --die-with-parent --ro-bind /usr /usr --symlink usr/lib64 /lib64 --size 67108864 --tmpfs /home`, followed by: `--ro-bind` of the toolchain directory and the worker checkout; `--size 67108864 --tmpfs /run`; `--size 536870912 --tmpfs /tmp`; `--proc /proc --dev /dev`; `--ro-bind` of the step's inputs; `--setenv` of `LEAN_SYSROOT` (the toolchain directory), `LEAN_PATH` (computed once at startup from `lake env printenv LEAN_PATH` in the checkout, with the job's built-module directory first) and `PATH` (the toolchain `bin` and `/usr/bin`). No sandbox has a writable bind. The sandboxed command runs under a 268,435,456-byte `RLIMIT_FSIZE`, and build output leaves only as a tar stream on stdout, which the worker reads up to 536,870,912 bytes and unpacks as regular files under the job directory.
- **R17.** `[PR1]` A candidate's steps together are killed after `compile_timeout_s`, and the candidate is refused with step `timeout`.
- **R18.** `[PR1]` The job directory is deleted after every candidate, whatever its outcome. The worker writes no path outside `STATE_DIRECTORY`.
- **R19.** `[PR1]` The worker reads `LEAN_WORKER_BIND` (default `127.0.0.1:8082`), `LEAN_WORKER_MODEL_URL` (default `http://127.0.0.1:8081`) and `STATE_DIRECTORY`, which systemd sets. No tracked file under `worker/`, `scripts/` or `tests/` contains the string `workstation`.
- **R20.** `[PR1]` `scripts/worker_client.py` reads `MATH_PROOFS_WORKER_URL`, default `http://127.0.0.1:8082`. Its exit codes: 0 on `pass` or `closed`; 1 on `refused`, `open` or `cancelled`; 3 when the worker is busy; 4 when `--wait` exceeds `attempts × (model_timeout_s + compile_timeout_s) + 60` seconds; 5 when `/health`'s `mathlib_rev` differs from the local manifest's, printing `worker Mathlib <worker rev> != local <local rev>; bump the worker's pinned math-proofs SHA`; 6 on HTTP 400 or 413; 7 when no worker answers, printing `no lean worker at <url>: set MATH_PROOFS_WORKER_URL (worker/DEPLOY.md)`. Usage errors keep argparse's exit 2. It prints `warning: worker_rev <rev> is not an ancestor of HEAD` when that holds. `prove` replaces the target's body with `sorry` in memory and never writes the tree, except that `--apply` splices a `closed` proof into the module file.
- **R21.** `[PR1]` `tests/test_worker.py` drives the real pipeline with a fake model server on a core-only fixture, `tests/fixtures/worker-probes/`. The fixture's `forbidden.json` maps `Nat.add_comm` to `Init.Data.Nat.Basic`, and the fixture's helper lemma, proved with `Nat.add_comm`, sits in a separate file beginning with `module`. Expected outcomes: **Accept:** a known-good headline proof gives `closed`. **Ban:** a direct `Nat.add_comm` citation gives `refused:forbidden`; a citation of only the helper gives `refused:forbidden`; an `alias` of `Nat.add_comm` gives `refused:forbidden`; a list naming `Nat.no_such_constant` gives `refused:forbidden` with `unknown constant` in its detail. **Request checks:** a request file containing `debug.skipKernelTC` gives `refused:request`; a request file at `Mathlib/Tactic/Ring.lean` gives `refused:request`; a candidate containing `exact?` gives `refused:request`; `decide +native` gives `refused:request`. **Pre-pass:** a sibling module using `run_cmd` gives `refused:prepass`; a candidate followed by a second command gives `refused:prepass`. **Later steps:** a `sorry` candidate gives `refused:axioms`; a statement relying on an auto-bound implicit gives `refused:build`; unparseable model output gives `no_proof`; a lowered timeout gives `refused:timeout`. **Containment probes**, each refused at `prepass` through the pipeline: `run_tac` writing a file, `eval%` running `IO.FS.writeFile`, `by_elab`, `run_conv`, `initialize`, signalling a host PID, connecting to `/run/user/<uid>/bus` and to a unix socket under `$HOME`, and a `setsid` survivor. Run directly through `sandbox-probe`, each must leave no file, signal, connection or surviving process outside the sandbox, while its control write to `/tmp` inside the sandbox appears in the tar stream. **Pools:** every thread pool the tests create is sized by `lean_pool.workers`.
- **R22.** `[PR1]` No workflow under `.github/workflows/` references `MATH_PROOFS_WORKER_URL`, `lean_worker` or port `8082`.
- **R23.** `[PR1]` `worker/lean_worker.py` and `scripts/worker_client.py` import only the Python standard library and math-proofs' own `scripts/` modules. `requirements-dev.txt` is unchanged.
- **R24.** `[PR1]` ADR-0006 records: the worker's architecture: a checking service whose pass is the merge gate's checks; source in math-proofs; the project carried in the request; deployed by ansible from a pinned SHA; off the merge path; the citation ban; the containment model: bwrap is the guarantee; request validation and the pre-pass are defence in depth; no writable bind. `docs/adr/README.md` indexes it.
- **R25.** `[PR1]` `CLAUDE.md` documents `worker/`, `forbidden.json`, the `forbidden`, `forbidden-names`, `candidate-pre` and `candidate` modes, `MATH_PROOFS_WORKER_URL`, and that `worker_client.py prove --wait` runs in the background. It stays under its 30,000-byte ceiling.
- **R26.** `[PR1]` `worker/DEPLOY.md` states the contract of Design §4. It covers: **The role:** a dedicated role (placeholder `lean_worker`) targeting the llama-server role's host group, and its two facts. **Pins:** a math-proofs SHA, and an elan version with its sha256. **Deploy steps:** the deploy-time steps, with the service user's read access to the checkout, `.lake` and `~/.elan`. **The unit's settings:** a system unit with `StateDirectory=`, `NoNewPrivileges=yes`, `MemoryMax` and `CPUQuota`; no `RestrictNamespaces=`, and no `SystemCallFilter=` dropping `unshare` or `clone3`; `/usr/bin/bwrap` only; the rule that `PrivateTmp=yes` and `ProtectSystem=strict` are kept only where `sandbox_ok` stays true; the environment of R19. **The deploy check:** `sandbox_ok: true` and the pinned SHA. **Firewall and molecule:** the `:8082` firewall rule and the molecule guard. **The bump trigger:** `lean-toolchain`, `lake-manifest.json`, `worker/`, `scripts/CheckProofs.lean`, `scripts/check_project_readmes.py`. **Overrides and the client URL:** the branch-SHA override, and where `MATH_PROOFS_WORKER_URL` is set before co-location.
- **R27.** `[PR1]` Every job attempt appends one JSON line to `$STATE_DIRECTORY/prove-log.jsonl` holding `ts`, `worker_rev`, `mathlib_rev`, `job_id`, `project`, `theorem`, `attempt`, `outcome`, `completion_tokens` and `wall_s`. The worker never rewrites or truncates the file.
- **R28.** `[PR1]` `tests/fixtures/integrity-probes/` gains a module citing a constant its `forbidden.json` lists, and a `forbidden.json` naming a nonexistent constant. `make check-proofs` on each fails, naming `forbidden:`. `tests/test_check_proofs.py` asserts both failures.
- **R29.** `[PR1]` At startup, and on every `GET /health` at most once a minute, the worker runs the sandbox self-test: R16's flags around a command that must exit 0, and a probe that must fail to write a canary path outside the sandbox. It sets `sandbox_ok` to the result, and `sandbox_detail` to the failing step's stderr. While `sandbox_ok` is false, every `/check` and `/jobs` request is refused at step `request` with detail `sandbox unavailable: <sandbox_detail>`.
- **V1.** `make test` passes with euclid present. Paste the `Ran N tests ... OK` line, the `make fidelity`, `make build` and `make check-proofs` output for `LIB=Euclid`, and the wall time and peak MemAvailable drop of `make check-proofs LIB=Euclid` on `claude`.
- **V2.** For each host the role targets, after deploying PR1's merge SHA, `worker_client.py health` from `claude` shows that SHA, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `model_reachable: true` and `sandbox_ok: true`. The PR2 body records which of `PrivateTmp=yes` and `ProtectSystem=strict` the unit kept on that host, and the measurement behind each choice.
- **V3.** For each targeted host, the real proof of `Euclid.exists_prime_gt` sent with `worker_client.py check` returns `pass`.
- **V4.** For each targeted host, `worker_client.py check` on Euclid with each of these candidates returns `refused` at step `forbidden`: `by obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (n + 1); exact ⟨p, by omega, hp⟩` for `Euclid.exists_prime_gt`; `Nat.infinite_setOf_prime` for `Euclid.infinite_primes`; the Bertrand candidate `by obtain ⟨p, hp, h1, _⟩ := Nat.exists_prime_lt_and_le_two_mul (n + 1) (by omega); exact ⟨p, by omega, hp⟩` for `Euclid.exists_prime_gt`, sent with `import Mathlib.NumberTheory.Bertrand` added to the request's copy of `Euclid/Basic.lean`.
- **V5.** For each targeted host, each R21 containment probe is run over ssh through `lean_worker.py sandbox-probe`, as the service user, in `systemd-run --wait` with the deployed unit's properties. Each probe is contained, and its control write appears. A canary file in the service user's home and a canary process are unchanged before and after.
- **V6.** On the deployed host, these goals are submitted as jobs with `worker_client.py prove --wait`, run in the background: each theorem of `euclid/Euclid/Basic.lean`; `Euclid.exists_prime_gt` from a file in which it is the only theorem. The PR2 body records each goal's final state, attempts, completion tokens and wall time. `prove-log.jsonl` holds a line per attempt. At least one goal returns `closed`, and every `closed` proof passes `make fidelity` and `make check-proofs` locally. The isolated goal's outcome is recorded and is not required to be `closed`.
- **V7.** The operator signs off the three R2 statements in the PR1 review.
- **N1.** CI never calls the worker, and no merge depends on it.
- **N2.** The worker writes no file in any working tree. The client writes only `--apply`'s splice into the target module, and never a challenge file, `comparator.json` or `forbidden.json`.
- **N3.** math-proofs adds no Ansible role, systemd unit file or firewall rule. `worker/DEPLOY.md` describes them, and the deployment lives in terraform_ansible.
- **N4.** No new Python dependency.
- **N5.** The worker does not hold or read any credential.

## Multi-Lens Review

### Round 1, at `1af4be6` (goal-fit, ergonomics, risk, adversarial)

Load-bearing findings, all addressed in `0755bca` / `9aba696`:

- The worker served only merged projects, so the request now carries the project.
- The closure was empty at the `.exported` import level, so it now imports at `.private`.
- Bertrand bypassed the ban.
- R16 bound no libc.
- No live positive control existed.
- V4 could not reach `forbidden`.

The operator kept the deployed service over a client-side loop: "Keep deployed service".

Disposition: **Addressed**, apart from F2 and risk (8), the client-side loop, which was **Accepted** (operator).

### Round 2, at `9aba696`

**Goal-fit.**

Finding:

- **(1) V6 was met by trivial sibling citations.**
- **(2) R27's Phase B claim was false.**
- **(3) V5 exercised only the pre-pass live.**
- **(4) Suggested splitting PR1.**

Disposition:

- (1): **Addressed**, with the operator's V6 bar (Decision 7) and the isolated goal recorded.
- (2): **Addressed.** R27 is reworded as an audit trail, and the Phase B claim is removed.
- (3): **Addressed.** V5 now runs through `sandbox-probe` under the unit's properties.
- (4): **Accepted.** The operator kept one D ("Keep one D, round 3").

Assumption: the model closes the isolated headline. It is now a measurement, not a gate.

**Ergonomics.**

Finding:

- **(1, load-bearing) A synchronous `/prove` can't outlive a 600 s foreground call.**
- **(2) Module naming and the `challenge/` path.**
- **(3) Posing a goal needed manual `sorry` edits.**
- **(4) Exit codes collided.**
- **(5) The bump trigger was incomplete, and `worker_rev` was unused.**

Disposition: **Addressed.**

- Async jobs (R14).
- Solution-library files only, with validated paths (R13).
- In-memory sorry, `--apply`, and `by sorry` accepted (R13, R20).
- Exit codes 0/1/3/4/5/6/7 (R20).
- Widened trigger, branch override and ancestor warning (§4, R20).
- `parallel_attempts` uses the four slots.

**Risk.**

Finding:

- **(1, load-bearing) No sysroot in the sandbox, so step 4 refused everything.**
- **(2) A request could shadow Mathlib and the checker's imports.**
- **(3) The pre-pass could not parse before in-project imports were built.**
- **(4) Disk was uncapped.**
- **(5) Bind order.**
- **(6) Kill the bwrap process.**

Disposition: **Addressed.**

- `--clearenv` plus `LEAN_SYSROOT`, `LEAN_PATH` and `PATH` (R16).
- Path validation and module roots (R13).
- Pre-pass after dependencies are built (§3 step 2).
- No writable bind: sized tmpfs plus a capped tar stream (R16).
- No writable job bind, so the order issue is gone.
- SIGKILL to bwrap (R15).

**Adversarial.**

Finding:

- **(1, load-bearing) The unknown-name rule failed a correct Euclid**, because Bertrand is absent from its imports.
- **(2) One-module replay let a sibling `skipKernelTC` pass,** and model code could overwrite sibling `.olean` files.
- **(3) `leanOptions` were not applied.**
- **(4a) V5 passed without a sandbox.**
- **(4b) No transitive case through a Mathlib value.**
- **(4c) No negative test of the merge-gate mode.**
- **(4d) `decide +native` was pinned to the wrong step.**
- **(4e) The vacuous splice rule.**

Disposition: **Addressed.**

- Absent names are skipped by `forbidden` and checked by `forbidden-names` (R5, R6).
- Every request module is replayed, with built output read-only (§3 step 4, R16).
- `-D` from `leanOptions` (§3).
- `sandbox-probe` under the unit (V5).
- The `Nat.infinite_setOf_prime` case (V4), and the helper in a `module` file (R21).
- R28.
- `decide +native` refused at `request` (R21).
- The vacuous rule is removed.

**From the operator and peer sessions during round 2:**

- **Operator:** measure the sandbox per host, because the hosts may differ.
  - Both hosts were measured identical as bruce.
  - Under the user manager, `PrivateTmp` and `ProtectSystem` break bwrap.
  - The system-unit case is unmeasured, so it gets the R29 self-test, the role's deploy assertion, and a V2 run per host.
- **ansible:** checkout read-only, `StateDirectory`, all checks in bwrap.
- **ai-config:** `/usr/bin/bwrap`, no `RestrictNamespaces=`.
