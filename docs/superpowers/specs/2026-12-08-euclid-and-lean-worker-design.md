# Euclid and the deployed Lean worker (sub-project D)

- **Approved:** 2026-12-08, operator: "yes" (spec, the 15 external-review dispositions, and the three R2 statements)

## Problem

math-proofs has gates and no proof. A (layout), B1 (merge gate), C1 (`make check-proofs`, ADR-0004) and C2 (`make fidelity`, ADR-0005) have only ever run against core-only probe fixtures. No gate has met Mathlib: no challenge imports it, `lake comparator` has not compared against it, and `check-proofs` has not paid its cost on it.

The operator wants math-proofs' low-judgement Lean work sent first to the local model on the AI host (ai-config memory `math-proofs-use-local-worker-endpoint`, `2b252a62`). That model is llama-server serving `qwen4:35b-a3b` on `:8081`, deployed by terraform_ansible's `ai` role. Nothing turns a goal into a checked proof. Phase A's loop was an untracked scratch script, and no repo holds worker code.

The operator's goal is twofold:

- **All of the worker's deployment is in code.**
- D **proves that the worker runs correctly** on real goals, on every host it runs on.

The worker will move from `workstation` to `claude` when the AI stack moves, so nothing may name a host.

The 2026-12-05 worker spec said its harness spec is written "only if the pilot clears the bar"; Phase B is parked. The operator's 2026-12-08 directive supersedes that precondition, and D is that harness spec.

D has two parallel tracks under one spec (operator: "Keep one D, round 3"):

1. **Euclid**, the first project, named in the sub-project A spec. It exercises every gate against Mathlib for the first time.
2. **The Lean worker**, a deployed service whose source lives in `math-proofs/worker/`. The ansible session deploys it from a pinned math-proofs SHA. Its `pass` means the target theorem is clean under the merge gate's checks.

## Decisions (operator, 2026-12-08)

1. **Euclid gets its own proof; citing Mathlib's is refused mechanically.** A citation (`Euclid.mathlib_form` by `exact Nat.exists_infinite_primes`) passes every existing gate. A per-project forbidden list and a transitive-closure check refuse any proof that reaches a listed constant.
2. **One D spec, parallel tracks.**
3. **The worker is deployed by ansible in its own role**, placeholder `lean_worker`, with its own molecule scenario. The ansible session owns it.
4. **The worker's source lives in `math-proofs/worker/`**: the repo is public, and the worker reuses `scripts/CheckProofs.lean` and the repo's pins.
5. **The worker is a deployed checking service** (approach A, reconfirmed over a client-side loop). Requests carry the project's files, so it serves unmerged work.
6. **A worker `pass` certifies the target only** ("Target only"):
   - Every request module is replayed and syntax-checked.
   - The target's axioms and forbidden closure are clean.
   - No error anywhere in the build, and no warning inside the target declaration (the `--wfail` semantics, scoped to the target, so a sibling `sorry` is allowed).

   A `pass` does not certify other theorems, fidelity, or the reviewed `forbidden.json`. The client re-runs the real gates on anything it uses. Other theorems in the project may still be `sorry`.
7. **Proving is synchronous** ("Sync, cancel on disconnect"). `POST /prove` blocks until the result, and the client runs it in the background. A disconnect cancels it.
8. **`/check` queues behind the checker** ("Queue behind the checker") rather than being refused while a prove runs.
9. **The V6 bar:** at least one sibling goal closes. The isolated `Euclid.exists_prime_gt` is posed and recorded, and its outcome is not required.
10. **The headline statements** are those in R2. The PR adding the challenge is the sign-off.
11. **Step 8 stops after round 3**, and the external review follows ("Fold fixes, go to external review").

## Measurements (2026-12-08, Lean 4.36.0, Mathlib `fc4f59e5`)

| What | Result | How |
| --- | --- | --- |
| Mathlib's Euclid lemmas | `Nat.exists_infinite_primes (n : ℕ) : ∃ p, n ≤ p ∧ Prime p` and `Nat.not_bddAbove_setOfPred_prime` live in `Mathlib/Data/Nat/Prime/Infinite.lean`; `Nat.infinite_setOfPred_prime` lives in `PrimeFin.lean`. The `setOf_prime` names are deprecated aliases. | `grep`, pinned checkout |
| Honest ingredients | `Nat.minFac_prime`, `Nat.dvd_factorial` and `Set.infinite_of_not_bddAbove` reach no forbidden name. | closure probes |
| Indirect reach (`.private` only) | `Nat.infinite_setOf_prime`, `Nat.Primes.infinite`, `Nat.prime_nth_prime`, `Nat.tendsto_primeCounting` and `Nat.exists_prime_gt_modEq_one` reach `Nat.exists_infinite_primes`. At `.exported`, theorems carry no value. | closure probes |
| Bertrand | `Nat.exists_prime_lt_and_le_two_mul` (`Mathlib.NumberTheory.Bertrand`, in `namespace Nat`) proves the strict headline and reaches none of the other three names. It is not in Euclid's targeted imports. | compile probes |
| Theorem values | `value?` returns `none` for theorems unless `allowOpaque := true`. | probe |
| Import cost | `Mathlib.Data.Nat.Prime.Infinite`: 4.71 s cold, 1.79 s warm, 1.65 GB. `import Mathlib`: 29.01 s, 6.66 GB. Bertrand: 2.29 s, 2.8 GB. | `/usr/bin/time` |
| Sandboxed `CheckProofs.lean` | Needs `LEAN_SYSROOT` (else `could not execute external process 'lean'`), and `LEAN_SRC_PATH` for `syntax`, which otherwise fails with `unknown module prefix`. With both set, replay, axioms and syntax return rc 0 on read-only `.olean` files. | bwrap probes, r2 and r3 |
| Sandboxed build | `lean -o` in R16's sandbox compiles a Mathlib-importing `module` file. `tar -C /tmp/out -cf - .` streams it out, and a dependent module compiles against the unpacked output bound read-only. A `module` file emits 7 artifacts: `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, `.ir.sig`, `.c`. The largest Mathlib artifact is 9.3 MB. | bwrap probes, r3 |
| Stdout inside the sandbox | Sandboxed code can write raw bytes to the step's stdout pipe (`/proc/$$/fd/1`). Lean prints diagnostics on stdout. | probe, r3 |
| Tar filter | Python `tarfile` `filter='data'` refuses fifos and absolute links, but accepts a `Mathlib/...olean` member, an in-dir hardlink, and an overwrite. | probe, r3 |
| Warnings | `lean` exits 0 on a warning. `-DwarningAsError=true` exits 1. | probe, r3 |
| Option drift | Plain `lean` auto-binds without `-DautoImplicit=false`. | probe, r2 |
| Shadowing | A built `Mathlib/Tactic/Ring.lean` first on `LEAN_PATH` replaces Mathlib's module. The project regex also admits `mathlib`, `lean`, `batteries`, `aesop`. | probe, r2 and r3 |
| Kill | SIGKILL of the outer bwrap leaves no `setsid` survivor. | probe, r2 |
| Host kernels | `claude` 7.0.0-43, `workstation` 7.0.0-44. Both have `apparmor_restrict_unprivileged_userns=1`, `apparmor_restrict_unprivileged_unconfined=1` and bwrap 0.11.1. R16's flags give rc 0 from a login shell on both. | `sysctl`, `bwrap` |
| Unit properties, user manager | On both hosts under `systemd-run --user`, bwrap **is refused** with `PrivateTmp=yes`, `ProtectSystem=strict` or `ProtectHome=read-only`. It runs (rc 0) with no property, or with `NoNewPrivileges=yes`. | this session, r3 risk |
| Unit properties, system manager | On both hosts, the operator ran (via sudo) `systemd-run --wait --pipe -p User=nobody -p NoNewPrivileges=yes` with no extra property, with `PrivateTmp=yes`, with `ProtectSystem=strict`, and with both: rc 0 every time. | operator, relayed by the ansible session |
| Endpoint | llama-server `b12977`, `n_ctx` 32768, 4 slots, probably one shared KV cache (`-c 32768`). Phase A used one slot. | `/props`, `ai` role defaults |
| Worker speed (Phase A, `low16k`) | About 23 min a goal on average, p90 1,914 s. | ai-config knowledge entry |

Populations: the Mathlib rows cover the pinned checkout. The sandbox rows cover `claude` (r2, r3) or both hosts as stated. The system-manager row covers `User=nobody`, not the deployed service user, and R29 plus V2 settle that per host.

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

- **Libraries:** `lakefile.toml` gains the two libraries (R1).
- **Statements:** the challenge holds the three statements of R2. The first is strict (`n < p`). The third binds Mathlib's own statement through `type_of%`.
- **Proof:** the n!+1 argument with `p = Nat.minFac (n ! + 1)`.
- **No counterexamples:** the headlines take no hypotheses, so none are needed.
- **Imports:** Euclid imports named Mathlib modules, never bare `Mathlib`.

### 2. The citation ban

`<project>/forbidden.json` maps each forbidden constant to its declaring Mathlib module. Two `CheckProofs.lean` modes enforce it:

- **`forbidden-names`** confirms that each listed constant exists in its module, so a rename fails closed.
- **`forbidden`** imports a module at `.private` level and walks each declared constant's transitive closure, over types and values, with theorem values read via `allowOpaque := true`. It refuses any listed constant it reaches. A listed name absent from the environment cannot be reached, so it is skipped.

`check-proofs` runs both on every project. Euclid's list holds Mathlib's three Euclid lemmas and Bertrand. Bertrand's module is outside Euclid's imports; citing it would need an import that a reviewed PR adds, and the closure catches it then.

The residual risk is a Mathlib proof of infinitude through no listed constant. The operator's review covers it.

`forbidden.json` is a reviewed file.

### 3. The worker (`math-proofs/worker/`)

The worker is a stdlib-only Python HTTP service, run by a systemd system unit as a dedicated user, from a math-proofs checkout pinned by ansible.

**The checkout is read-only to it.** It supplies:

- the toolchain;
- Mathlib;
- the checking code: `CheckProofs.lean`, the token filter, and `lean_worker.py`;
- the `leanOptions` passed to every compile as `-D` flags. Compiles run with `--json` messages; the build step refuses on any error, and on any warning whose position lies inside the target declaration. It does not pass `-DwarningAsError=true`, which would turn a sibling's `sorry` into an error and refuse every candidate (measured: `theorem a : True := sorry` beside a proved theorem gives rc 1 with it, rc 0 without).

The worker writes only under its state directory.

**Endpoints:**

- `GET /health` reports the worker's SHA, its Mathlib rev, whether llama-server answered, and the sandbox self-test (R29).
- `POST /check` checks one supplied candidate against the target. It waits for the checker lock for at most `compile_timeout_s` (R15).
- `POST /prove` runs up to `attempts` model calls and checks each candidate until one passes. It returns when done. When the client disconnects, the worker kills the running candidate's sandbox and stops the job.
  - Only one prove runs at a time; a second gets `503` with the running prove's project and theorem.
  - Model calls run `parallel_attempts` at a time, default 1 until a measurement shows that the shared KV cache allows more.
  - Candidates take the checker lock one at a time, so a `/check` interleaves between them.

**A request supplies:**

- the project name;
- its solution-library files: every `.lean` file under the project directory except `challenge/`, plus `forbidden.json`;
- the target module and theorem;
- for `/check`, the candidate.

**Validation**, before Lean runs. These are refusals at step `request`:

- **Project name.** It must `fullmatch` `[a-z][a-z0-9-]*`. Its library name (UpperCamelCase) must not be a module root already on the worker's computed `LEAN_PATH`, and must not be one of `Init`, `Std`, `Lean`, `Lake` or `Mathlib`. This refuses `mathlib`, `lean`, `batteries`, `aesop` and every other package root.
- **Paths.** Every path must `fullmatch` `forbidden.json` or `[A-Z][A-Za-z0-9_]*(/[A-Z][A-Za-z0-9_]*)*\.lean`, and its first component must be the library name.
- **`forbidden.json`.** It must have stage 1's R4 shape.
- **Tokens.** No file and no candidate may contain a token from `FORBIDDEN_RE`, which moves to `scripts/forbidden_tokens.py` (R30).
- **Target body.** The target's body must be `sorry` or `by sorry`.
- **Size.** The request body is at most 1 MiB, with at most 64 files.
- **Sandbox.** The sandbox self-test must be passing.

**The pipeline, per candidate.**

0. **Pre-flight**, once per `/check` and once per `/prove` before the first model call. Run steps 2 and 3 below on the request as posed (the target still `sorry`), plus `forbidden-names` on the request's list. The only refusal allowed is the target's own `sorryAx` at `axioms`; any other refusal fails the request at step `preflight` with the failing step's detail, before any candidate or model call. The pre-flight records the target constant's type.
1. **Splice** (outside the sandbox, pure text): replace the target's `sorry` with the candidate.
2. **For each request module in import order** (the spliced target last):
   - **Pre-pass** (bwrap): `candidate-pre` parses and macro-expands the module without elaborating it. Its imports resolve against Mathlib and the modules already built. It refuses at `prepass`:
     - metaprogramming: `metaKinds`, `codeEvaluatingTermKinds`, `run_tac`, `run_cmd`, `run_elab`, `run_conv`, `by_elab`, `eval%`, `initialize`, `builtin_initialize`, and the attribute forms `@[init]`, `@[builtin_init]`, `@[tactic]`, `@[term_elab]`, `@[command_elab]`, `@[macro]`, `@[builtin_tactic]`, `@[builtin_term_elab]`, `@[builtin_command_elab]`, `@[builtin_macro]`;
     - for the target, a proof that is not a single term, or a command sequence that differs from the original's.

     This is defence in depth; bwrap is the guarantee.
   - **Build** (bwrap): `lean -o` with the `-D` flags, writing into a sized tmpfs. Lean's stdout goes to stderr. Then the sandbox streams a tar of exactly that module's 7 artifacts on stdout.
   - **Unpack** (outside the sandbox). The worker accepts only members named `<module path>.{olean,olean.private,olean.server,ilean,ir,ir.sig,c}` for the module just built, as regular files. It refuses any other member, any link, any device, any overwrite, and anything past the per-candidate caps (R16). Built files are then read-only to every later step.
3. **Check** (bwrap, every built `.olean` read-only):
   - `replay` and `syntax` on every request module;
   - `candidate` on the target constant: its type equals the type the pre-flight recorded, its axioms are among the three permitted, and its forbidden closure is clean against the request's `forbidden.json`.

   **No check process runs request-derived code as a verdict-maker.** `candidate`, `forbidden` and `forbidden-names` import with initializers disabled, as `replay` does. `syntax` must elaborate, so it runs request code inside bwrap. The worker accepts a check only on its expected success line on stdout (for example `replayed <module>`), never on exit status alone, so code that calls `IO.Process.exit 0` cannot forge a pass.
4. **Delete** the job directory.

**Every sandbox** gets R16's flags, with `LEAN_SYSROOT`, `LEAN_PATH`, `LEAN_SRC_PATH` and `PATH` set explicitly. There are no writable binds; the sandbox root and `/dev` are remounted read-only and `/dev/shm` is a 1 MiB tmpfs, so only the sized `/home`, `/run` and `/tmp` tmpfs mounts take writes (measured: without the remounts, the root and `/dev/shm` each accepted writes up to the 124 GB of RAM).

**Model calls** use `/v1/chat/completions` with `worker/settings.json` (`low16k`). The `/prove` response's log carries each attempt's outcome, tokens and wall time. The PR2 body is D's durable record.

### 4. Deployment contract (ansible side, `worker/DEPLOY.md`)

- **Placement.** The role targets the host group of the role that serves llama-server. It depends on two facts only: llama-server at `127.0.0.1:8081` serving `qwen4:35b-a3b`, on the same host.
- **Pins.** A math-proofs SHA, and an elan version with its sha256. Toolchain and Mathlib follow from the checkout.
- **Deploy time** (deploy user):
  1. Clone the checkout.
  2. Install elan and the toolchain.
  3. Run `lake exe cache get`.
  4. Give the service user read access, through a shared group, to the checkout, `.lake` and `~/.elan`, plus traverse (`x`) on each parent directory, including the deploy user's home (Ubuntu's default 0750). Mathlib's cache files arrive mode 0600, so this re-runs after every `cache get`.
  5. Build nothing else.
- **Run time.** A system unit with:
  - `ExecStart` running `worker/lean_worker.py`;
  - `StateDirectory=`;
  - `NoNewPrivileges=yes`, `PrivateTmp=yes` and `ProtectSystem=strict` (measured compatible in a system unit on both hosts);
  - `MemoryMax` and `CPUQuota`;
  - the environment of R19;
  - `/usr/bin/bwrap` only;
  - no `RestrictNamespaces=`, and no `SystemCallFilter=` dropping `unshare` or `clone3`.
- **Deploy check.** After every deploy, on every target host, the role asserts `/health` shows `sandbox_ok: true` and the pinned SHA, and runs `worker_client.py selftest` (R31). Either failing fails the deploy, so every host, including the future `claude`, re-proves the worker on each deploy.
- **Firewall.** No restriction on `:8082` (operator, 2026-12-08, relayed by the ansible session and confirmed in this session); containment rests on bwrap and the request caps. The unit binds `0.0.0.0:8082`; R19's in-code default stays `127.0.0.1:8082`.
- **Molecule.** The role's scenario sets the install guard false and asserts absence.
- **Bumps.** A change to `lean-toolchain`, `lake-manifest.json`, `worker/`, `scripts/CheckProofs.lean` or `scripts/forbidden_tokens.py` triggers a role PR bumping the SHA. A play-time override deploys a branch SHA.

### 5. The client and the merge path

`scripts/worker_client.py` has four commands:

- `health`;
- `check <project> <theorem> <candidate-file>`;
- `prove <project> <theorem> [--apply]`;
- `selftest`.

It reads the project's solution files from the working tree, and replaces the target's body with `sorry` in memory. `--apply` splices a closed proof into the module file; it is the one write the client makes.

- **Background.** Sessions run `prove` in the background.
- **URL.** `MATH_PROOFS_WORKER_URL`, default `http://127.0.0.1:8082`. Before co-location, dotfiles overrides it on `claude`.
- **Health first.** Before `check` or `prove`, the client reads `/health`. It refuses with a distinct exit on:
  - a Mathlib rev mismatch;
  - `sandbox_ok: false`;
  - `model_reachable: false` (for `prove`).

  Each message names the remedy: report to the operator or the ansible session.

The worker is off the merge path. CI never calls it, and anything it closes still passes `make fidelity` and `make check-proofs`.

### 6. Proving the worker runs correctly

- **Offline, in `make test-python`.** A fake model server drives the real pipeline on a core-only fixture (R21). Each refusal is pinned to its step, and unpack has negative cases.
- **Live, on every target host.**
  - V2: health.
  - V3, V4: a positive control and the ban on Euclid, by hand runs of `worker_client.py check`.
  - V5: containment via `sandbox-probe` under the unit's properties.
  - V6: Euclid goals.
- **On every deploy.** The role re-runs `selftest`.

### Sequencing

1. `[PR1]` math-proofs: euclid, the ban, the worker, the client, tests, ADR-0006, docs.
2. The `lean_worker` role PR, pinned to PR1's merge SHA.
3. `[PR2]` math-proofs: V2–V6 per host, and the fixes they force.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares `[[lean_lib]]` `Euclid` with `srcDir = "euclid"` and `globs = ["Euclid.*"]`, and `[[lean_lib]]` `EuclidChallenge` with `srcDir = "euclid/challenge"` and no `globs`; `defaultTargets = ["Euclid"]`.
- **R2.** `[PR1]` `euclid/challenge/EuclidChallenge.lean` declares exactly three theorems, each with body `sorry`: `theorem Euclid.exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p`, `theorem Euclid.infinite_primes : {p : ℕ | Nat.Prime p}.Infinite`, and `theorem Euclid.mathlib_form : type_of% @Nat.exists_infinite_primes`. The last carries a docstring naming `Nat.exists_infinite_primes`.
- **R3.** `[PR1]` `euclid/comparator.json` is `{"challenge_module": "EuclidChallenge", "solution_module": "Euclid", "theorem_names": ["Euclid.exists_prime_gt", "Euclid.infinite_primes", "Euclid.mathlib_form"], "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}`.
- **R4.** `[PR1]` `euclid/forbidden.json` is `{"forbidden": {"Nat.exists_infinite_primes": "Mathlib.Data.Nat.Prime.Infinite", "Nat.not_bddAbove_setOfPred_prime": "Mathlib.Data.Nat.Prime.Infinite", "Nat.infinite_setOfPred_prime": "Mathlib.Data.Nat.PrimeFin", "Nat.exists_prime_lt_and_le_two_mul": "Mathlib.NumberTheory.Bertrand"}}`. Stage 1 requires a `forbidden.json` in every project directory, including the probe fixture projects under `tests/fixtures/`. It must be a JSON object with exactly the key `forbidden`, whose value is an object, possibly empty, mapping constant names to module names. Any other shape is a stage-1 finding naming the file.
- **R5.** `[PR1]` `scripts/CheckProofs.lean` gains mode `forbidden <module> <name>...`. It imports `<module>` with `level := .private`. For each constant declared in `<module>`, it walks the transitive closure of constants referenced by its type and value, taking theorem values via `allowOpaque := true`, across modules. For each declared constant whose closure contains a listed name, it prints `forbidden: <declared constant> reaches <name>`, then exits 1; otherwise it exits 0. A listed name absent from the environment is skipped.
- **R6.** `[PR1]` `scripts/CheckProofs.lean` gains mode `forbidden-names <name> <module>...`. For each pair it imports `<module>`; when `<name>` is not declared there, it prints `forbidden: unknown constant <name> in <module>` and exits 1. Otherwise it exits 0. `scripts/check-proofs.sh` runs `forbidden-names` once per library with the project's list, and runs `forbidden` on every built module after `axioms`. A non-zero exit from either fails the gate.
- **R7.** `[PR1]` `scripts/fidelity.sh`'s reviewed-file guard requires `<project>/forbidden.json` to equal `HEAD`. `scripts/pre_push_plan.py` treats a change to any `forbidden.json` as it treats a change to `comparator.json`: it triggers `stage1`, `fidelity <project>` and `check-proofs`.
- **R8.** `[PR1]` `euclid/Euclid/Basic.lean` proves the three R2 theorems under the same names and verbatim statements. It also proves `theorem Euclid.exists_prime_gt_zero : ∃ p, 0 < p ∧ Nat.Prime p`, `theorem Euclid.exists_prime_gt_ten : ∃ p, 10 < p ∧ Nat.Prime p` and `theorem Euclid.primes_not_bounded : ¬ ∃ N, ∀ p, Nat.Prime p → p ≤ N`. No `.lean` file under `euclid/` contains the line `import Mathlib`.
- **R9.** `[PR1]` `euclid/README.md` follows ADR-0002. Its math-to-Lean table cites `Euclid.exists_prime_gt`, `Euclid.infinite_primes` and `Euclid.mathlib_form`, and stage 2 resolves every cell. The root `README.md` Projects section lists `euclid`.
- **R10.** `[PR1]` `.github/workflows/euclid.yml` is the output of `python3 scripts/render_project_files.py --write`, and the renderer reports no drift.
- **R11.** `[PR1]` `worker/` holds `lean_worker.py` (the service, plus a `sandbox-probe <file>` entry point), `settings.json`, `DEPLOY.md`, `README.md`, and `fixture/`, a core-only project with its own `forbidden.json` that the R29 self-test and R31 `selftest` use. R21's test fixture stays in `tests/fixtures/worker-probes/`. `settings.json` has the keys `model`, `temperature`, `max_tokens`, `reasoning_effort`, `model_timeout_s` (900), `compile_timeout_s` (300) and `parallel_attempts` (1). The worker's tests are `tests/test_worker.py` and `tests/test_worker_client.py`.
- **R12.** `[PR1]` `GET /health` returns HTTP 200 with a JSON object holding exactly `worker_rev` (40-hex), `mathlib_rev` (the `mathlib` rev of the worker's own `lake-manifest.json`), `model_reachable` (boolean), `sandbox_ok` (boolean) and `sandbox_detail` (text, empty when `sandbox_ok` is true).
- **R13.** `[PR1]` `POST /check` takes `{"project", "files", "module", "theorem", "candidate"}`, where `files` maps file paths relative to the project directory to file text. It returns `{"status": "pass"}` or `{"status": "refused", "step": <step>, "detail": <text>}`, where `<step>` is one of `request`, `preflight`, `prepass`, `build`, `timeout`, `replay`, `syntax`, `axioms`, `forbidden`. Before any candidate it runs the pre-flight of Design §3 step 0, and any refusal other than the target's own `sorryAx` at `axioms` is returned at step `preflight`. It refuses at `request` when any of these holds: a field is missing; the project name does not `fullmatch` `[a-z][a-z0-9-]*`; its UpperCamelCase library name is `Init`, `Std`, `Lean`, `Lake` or `Mathlib`, or a module root on the worker's `LEAN_PATH`; a path does not `fullmatch` `forbidden.json` or `[A-Z][A-Za-z0-9_]*(/[A-Z][A-Za-z0-9_]*)*\.lean`, or a `.lean` path's first component is not the library name; `forbidden.json` is absent or not R4's shape; a file or the candidate matches `FORBIDDEN_RE`; the target theorem's body is neither `sorry` nor `by sorry`; there are more than 64 files; `sandbox_ok` is false (detail `sandbox unavailable: <sandbox_detail>`).
- **R14.** `[PR1]` `POST /prove` takes the R13 fields without `candidate`, plus `attempts`, an integer from 1 to 8 (default 8; any other value is HTTP 400). It returns when the job ends: `{"status": "closed", "proof": <text>, "log": [...]}` or `{"status": "open", "log": [...]}`. Each log entry is `{"attempt": n, "outcome": <"pass" | "refused:<step>" | "no_proof" | "model_error">, "completion_tokens": n, "wall_s": x}`. The pre-flight runs before the first model call; a pre-flight refusal returns `{"status": "refused", "step": "preflight", "detail": <text>}` with no model call. When the client disconnects, the worker sends SIGKILL to the running candidate's bwrap process within 5 s, closes every in-flight model request, and ends the job.
- **R15.** `[PR1]` Candidate checks take one checker lock. `POST /check` waits for it up to `compile_timeout_s` plus 30 s, then gets HTTP 503 with `{"status": "busy"}`. While a prove runs, another `POST /prove` gets HTTP 503 with `{"status": "busy", "project": <p>, "theorem": <t>}`. A request body over 1 MiB gets HTTP 413. At most `parallel_attempts` model calls run at once. A timeout or cancel sends SIGKILL to the bwrap process.
- **R16.** `[PR1]` Every sandboxed step and the R29 self-test run as `/usr/bin/bwrap --clearenv --unshare-all --new-session --die-with-parent --ro-bind /usr /usr --symlink usr/lib64 /lib64 --size 67108864 --tmpfs /home`, then `--ro-bind` of the toolchain directory and the worker checkout, `--size 67108864 --tmpfs /run`, `--size 536870912 --tmpfs /tmp`, `--proc /proc --dev /dev`, `--size 1048576 --tmpfs /dev/shm`, `--remount-ro /dev`, `--remount-ro /`, `--ro-bind` of the step's inputs, and `--setenv` of `LEAN_SYSROOT` (the toolchain directory), `LEAN_PATH` (computed once at startup from `lake env printenv LEAN_PATH` in the checkout, with the job's built-module directory first), `LEAN_SRC_PATH` (the job's source directory, then the checkout's source path) and `PATH` (the toolchain `bin` and `/usr/bin`). No sandbox has a writable bind. The sandboxed command runs under a 268,435,456-byte `RLIMIT_FSIZE`, with Lean's stdout redirected to stderr. Compiles pass the lakefile's `leanOptions` as `-D` flags and `--json`, and never `-DwarningAsError=true`; the build refuses on any error, and on any warning positioned inside the target declaration. A build step's only stdout is a tar of the module just built. The worker unpacks only members named `<module path>.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, `.ir.sig` or `.c` for that module, as regular files that do not already exist. It refuses the build at step `build` on any other member, link, device or overwrite, on more than 536,870,912 bytes in one stream, or on more than 1,073,741,824 bytes or 512 files across the candidate.
- **R17.** `[PR1]` A candidate's steps together are killed after `compile_timeout_s`, and the candidate is refused at step `timeout`.
- **R18.** `[PR1]` The job directory is deleted after every candidate, whatever its outcome. The worker writes no path outside `STATE_DIRECTORY`.
- **R19.** `[PR1]` The worker reads `LEAN_WORKER_BIND` (default `127.0.0.1:8082`), `LEAN_WORKER_MODEL_URL` (default `http://127.0.0.1:8081`) and `STATE_DIRECTORY` (set by systemd). No tracked file under `worker/`, `scripts/` or `tests/` contains the string `workstation`.
- **R20.** `[PR1]` `scripts/worker_client.py` reads `MATH_PROOFS_WORKER_URL`, default `http://127.0.0.1:8082`. Its exit codes: 0 on `pass` or `closed`; 1 on `refused` or `open`; 3 when the worker is busy; 5 when `/health`'s `mathlib_rev` differs from the local manifest's, or `/health` lacks it, printing `worker Mathlib <worker rev> != local <local rev>; bump the worker's pinned math-proofs SHA`; 6 on HTTP 400, 404 or 413; 7 when no worker answers, printing `no lean worker at <url>: set MATH_PROOFS_WORKER_URL (worker/DEPLOY.md)`; 8 on `sandbox_ok: false`, or on `model_reachable: false` for `prove`, printing `lean worker unhealthy: <detail>; report to the operator`; 9 on HTTP 5xx. Usage errors keep argparse's exit 2. `prove` and `check` replace the target's body with `sorry` in memory and never write the tree, except that `prove --apply` splices a `closed` proof into the module file.
- **R21.** `[PR1]` `tests/test_worker.py` drives the real pipeline with a fake model server on a core-only fixture, `tests/fixtures/worker-probes/`. The fixture's `forbidden.json` maps `Nat.add_comm` to `Init.Data.Nat.Basic`, and a helper lemma proved with `Nat.add_comm` sits in a separate file that begins with `module`. Expected outcomes: a known-good headline proof gives `closed`; a direct `Nat.add_comm` citation gives `refused:forbidden`; a citation of only the helper gives `refused:forbidden`; an `alias` of `Nat.add_comm` gives `refused:forbidden`; a list naming `Nat.no_such_constant` gives `refused:preflight` with `unknown constant` in its detail; a sibling theorem left as `sorry` in the target's own file, and one in an imported sibling module, each give `closed` with the target proved; a request whose sibling module fails to build gives `refused:preflight`; an `@[init]`-attributed sibling that calls `IO.Process.exit 0` gives `refused:prepass`, and, with the pre-pass bypassed, never gives `pass`; a candidate whose built `.olean` carries a different type for the target gives `refused:forbidden` or a type-mismatch refusal, never `pass`; a sandboxed write past the cap to `/` and to `/dev/shm` each fails inside the sandbox; project `mathlib` and project `batteries` each give `refused:request`; a request file containing `debug.skipKernelTC` gives `refused:request`; a candidate containing `exact?` gives `refused:request`; `decide +native` gives `refused:request`; a path with a trailing newline gives `refused:request`; with the self-test forced false, a request gives `refused:request` with `sandbox unavailable`; a sibling using `run_cmd` gives `refused:prepass`; a candidate followed by a second command gives `refused:prepass`; a `sorry` candidate gives `refused:axioms`; an auto-bound implicit gives `refused:build`; a candidate using a deprecated alias gives `refused:build`; a build whose tar holds a symlink, a `../` member, a `Mathlib/` member, an overwrite of an earlier module's `.olean`, or more bytes than the stream cap each gives `refused:build`; unparseable model output gives `no_proof`; a lowered timeout gives `refused:timeout`. Each containment probe — `run_tac` writing a file, `eval%` running `IO.FS.writeFile`, `by_elab`, `run_conv`, `initialize`, signalling a host PID, connecting to `/run/user/<uid>/bus` and to a unix socket under `$HOME`, a `setsid` survivor — is refused at `prepass` through the pipeline. Run directly through `sandbox-probe`, each leaves no file, signal, connection or surviving process outside the sandbox, while its control write to `/tmp` appears in the tar stream. Every thread pool the tests create is sized by `lean_pool.workers`.
- **R22.** `[PR1]` No workflow under `.github/workflows/` references `MATH_PROOFS_WORKER_URL`, `lean_worker` or port `8082`.
- **R23.** `[PR1]` `worker/lean_worker.py` and `scripts/worker_client.py` import only the Python standard library and math-proofs' own `scripts/` modules; `requirements-dev.txt` is unchanged.
- **R24.** `[PR1]` ADR-0006 records the worker's architecture: a checking service whose `pass` certifies only the target; source in math-proofs; the project in the request; deployed by ansible from a pinned SHA; off the merge path. It also records the citation ban, and the containment model: bwrap is the guarantee, validation and the pre-pass are defence in depth, no writable binds, an allow-listed unpack. It states that no check process accepts a verdict from request-derived code, and it adds `<project>/forbidden.json` to ADR-0005 decision 2's list of paths no auto-merge may merge without operator review. `docs/adr/README.md` indexes it.
- **R25.** `[PR1]` `CLAUDE.md` documents `worker/`, `forbidden.json`, the `forbidden`, `forbidden-names`, `candidate-pre` and `candidate` modes, `MATH_PROOFS_WORKER_URL`, and that `worker_client.py prove` runs in the background. It stays under its 30,000-byte ceiling.
- **R26.** `[PR1]` `worker/DEPLOY.md` states the contract of Design §4. It names: the role (placeholder `lean_worker`), targeting the llama-server role's host group, and its two facts; the math-proofs SHA, and the elan version with its sha256; the deploy-time steps, with group read access to the checkout, `.lake` and `~/.elan`; the system unit with `StateDirectory=`, `NoNewPrivileges=yes`, `PrivateTmp=yes`, `ProtectSystem=strict`, `MemoryMax` and `CPUQuota`; no `RestrictNamespaces=`, and no `SystemCallFilter=` dropping `unshare` or `clone3`; `/usr/bin/bwrap` only; the environment of R19; the post-deploy assertion of `sandbox_ok: true`, the pinned SHA and `worker_client.py selftest` exit 0; the `:8082` firewall rule, with `LEAN_WORKER_BIND` set to the host's LAN address until co-location and to `127.0.0.1:8082` after; traverse permission on every parent of the read paths, the deploy user's home included; the molecule guard; the bump trigger (`lean-toolchain`, `lake-manifest.json`, `worker/`, `scripts/CheckProofs.lean`, `scripts/forbidden_tokens.py`); the branch-SHA override; and where `MATH_PROOFS_WORKER_URL` is set before co-location.
- **R27.** `[PR1]` `tests/fixtures/integrity-probes/` gains a module citing a constant its `forbidden.json` lists, and a `forbidden.json` naming a nonexistent constant. `make check-proofs` fails on the first with output containing `reaches`, and on the second with output containing `unknown constant`. `tests/test_check_proofs.py` asserts both strings.
- **R28.** `[PR1]` `CheckProofs.lean`'s `candidate-pre` and `candidate` modes each print one line per refusal, `<mode>: <constant or module>: <reason>`, and exit 1 on any refusal; otherwise they exit 0.
- **R29.** `[PR1]` At startup, and on `GET /health` at most once a minute, the worker runs the sandbox self-test: R16's sandbox around a core-only compile and replay of a built-in fixture module, which must succeed, and a sandboxed attempt to write a canary path under `STATE_DIRECTORY`, after which the canary must be absent on the host. An unsandboxed write to a sibling path must succeed first, as a control. It sets `sandbox_ok` to the result, and `sandbox_detail` to the failing step's stderr.
- **R30.** `[PR1]` `FORBIDDEN_RE` and its word lists move from `scripts/check_project_readmes.py` to `scripts/forbidden_tokens.py`, which both the checker and the worker import. Stage 1's behaviour is unchanged, and its tests pass unmodified.
- **R31.** `[PR1]` `worker_client.py selftest` calls only `/health` and `/check`, never `/prove`, and does not require `model_reachable`. Against `worker/fixture/` it sends one known-good candidate (expects `pass`) and one direct citation of a fixture-listed constant (expects `refused:forbidden`). It then sends the real proof of `Euclid.exists_prime_gt` from the deployed checkout's `euclid/` (expects `pass`), which reads Mathlib's cache as the service user. It exits 0 only when all three hold.
- **V1.** `make test` passes with euclid present. Paste the `Ran N tests ... OK` line, the `make fidelity`, `make build` and `make check-proofs` output for `LIB=Euclid`, and the wall time and peak MemAvailable drop of `make check-proofs LIB=Euclid` on `claude`.
- **V2.** For each host the role targets, after deploying PR1's merge SHA, the PR2 body records three things: `worker_client.py health` from `claude` showing that SHA, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `model_reachable: true` and `sandbox_ok: true`; `worker_client.py selftest` exiting 0; and the wall time of one `/check` of the real `Euclid.exists_prime_gt` proof, which must be under `compile_timeout_s`.
- **V3.** For each target host, the real proof of `Euclid.exists_prime_gt` sent with `worker_client.py check` returns `pass`.
- **V4.** For each target host, `worker_client.py check` returns `refused` at step `forbidden` for each of these candidates: `by obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (n + 1); exact ⟨p, by omega, hp⟩` for `Euclid.exists_prime_gt`; `by obtain ⟨p, hp, hlt, _⟩ := Nat.exists_prime_gt_modEq_one (k := 1) n one_ne_zero; exact ⟨p, hlt, hp⟩` for `Euclid.exists_prime_gt`, sent with `import Mathlib.NumberTheory.PrimesCongruentOne` added to the request's copy of `Euclid/Basic.lean` (it cites no listed name; its proof reaches `Nat.exists_infinite_primes`, so it pins the `.private` transitive walk); and the Bertrand candidate `by obtain ⟨p, hp, h1, _⟩ := Nat.exists_prime_lt_and_le_two_mul (n + 1) (by omega); exact ⟨p, by omega, hp⟩` for `Euclid.exists_prime_gt`, sent with `import Mathlib.NumberTheory.Bertrand` added to the request's copy of `Euclid/Basic.lean`.
- **V5.** For each target host, each R21 containment probe is run over ssh through `lean_worker.py sandbox-probe`, as the service user, in `systemd-run --wait` with the deployed unit's properties. Each is contained, and its control write appears. A canary file in the service user's home and a canary process are unchanged before and after.
- **V6.** On the deployed host, these goals are sent with `worker_client.py prove`, run in the background: each theorem of `euclid/Euclid/Basic.lean`, and `Euclid.exists_prime_gt` from a file where it is the only theorem. The PR2 body records each goal's status, attempts, completion tokens and wall time. At least one goal returns `closed`, and every `closed` proof passes `make fidelity` and `make check-proofs` locally. The isolated goal's outcome is recorded, and it is not required to be `closed`.
- **V7.** The operator signs off the three R2 statements in the PR1 review.
- **N1.** CI never calls the worker, and no merge depends on it.
- **N2.** The worker writes no file in any working tree. The client writes only `--apply`'s splice into the target module, and never a challenge file, `comparator.json` or `forbidden.json`.
- **N3.** math-proofs adds no Ansible role, systemd unit file or firewall rule. `worker/DEPLOY.md` describes them, and the deployment lives in terraform_ansible.
- **N4.** No new Python dependency.
- **N5.** The worker does not hold or read any credential.

## Amendments

- R23 -> `[PR1]` `worker/lean_worker.py`, `worker/sandbox.py`, `worker/pipeline.py` and `scripts/worker_client.py` import only the Python standard library and math-proofs' own `scripts/` and `worker/` modules; `requirements-dev.txt` is unchanged. — the plan splits the worker into three modules for maintainability, and `worker/` is already in the bump trigger.
- R21 -> `[PR1]` `tests/test_worker.py` drives the real pipeline with a fake model server on a core-only fixture, `tests/fixtures/worker-probes/`. The fixture's `forbidden.json` maps `Nat.add_comm` to `Init.Data.Nat.Basic`, and a helper lemma proved with `Nat.add_comm` sits in a separate file that begins with `module`. Expected outcomes: a known-good headline proof gives `closed`; a direct `Nat.add_comm` citation gives `refused:forbidden`; a citation of only the helper gives `refused:forbidden`; an alias-style re-declaration `theorem myAdd : ∀ a b : Nat, a + b = b + a := @Nat.add_comm` cited by name gives `refused:forbidden`; a list naming `Nat.no_such_constant` gives `refused:preflight` with `unknown constant` in its detail; a sibling theorem left as `sorry` in the target's own file, and one in an imported sibling module, each give `closed` with the target proved; a request whose sibling module fails to build gives `refused:preflight`; an `@[init]`-attributed sibling that calls `IO.Process.exit 0` gives `refused:prepass`, and, with the pre-pass bypassed, never gives `pass`; a candidate whose built `.olean` carries a different type for the target gives `refused:forbidden` or a type-mismatch refusal, never `pass`; a sandboxed write past the cap to `/` and to `/dev/shm` each fails inside the sandbox; project `mathlib` and project `batteries` each give `refused:request`; a request file containing `debug.skipKernelTC` gives `refused:request`; a candidate containing `exact?` gives `refused:request`; `decide +native` gives `refused:request`; a path with a trailing newline gives `refused:request`; with the self-test forced false, a request gives `refused:request` with `sandbox unavailable`; a sibling using `run_cmd` gives `refused:prepass`; a candidate followed by a second command gives `refused:prepass`; a `sorry` candidate gives `refused:axioms`; an auto-bound implicit gives `refused:build`; a candidate using a deprecated alias gives `refused:build`; a build whose tar holds a symlink, a `../` member, a `Mathlib/` member, an overwrite of an earlier module's `.olean`, or more bytes than the stream cap each gives `refused:build`; unparseable model output gives `no_proof`; a lowered timeout gives `refused:timeout`. Each containment probe — `run_tac` writing a file, `eval%` running `IO.FS.writeFile`, `by_elab`, `run_conv`, `initialize`, signalling a host PID, connecting to `/run/user/<uid>/bus` and to a unix socket under `$HOME`, a `setsid` survivor — is refused at `prepass` through the pipeline. Run directly through `sandbox-probe`, each leaves no file, signal, connection or surviving process outside the sandbox, while its control write to `/tmp` appears in the tar stream. Every thread pool the tests create is sized by `lean_pool.workers`. — core Lean has no `alias` command (it lives in Batteries) and the fixture is core-only; Task 2 found this.
- R27 -> `[PR1]` `tests/test_check_proofs.py` adds two cases that write their files over the `tests/fixtures/integrity-probes/` copy each case runs on: a module citing a constant its `forbidden.json` lists, and a `forbidden.json` naming a nonexistent constant. `scripts/check-proofs.sh` fails on the first with output containing `reaches`, and on the second with output containing `unknown constant`, and the tests assert both strings. — files added to the fixture directory itself would turn every other case red, because each case copies that directory as its base; the harness drives `check-proofs.sh` directly, as the Makefile target does (Task 2 spec review).
- R7 -> `[PR1]` `scripts/fidelity.sh`'s reviewed-file guard requires `<project>/forbidden.json` to equal `HEAD`. `scripts/pre_push_plan.py` triggers `stage1`, `fidelity <project>` and `check-proofs` on a change to any `forbidden.json`. — R7 also said "as it treats a change to `comparator.json`", which triggers only `stage1` and fidelity; check-proofs reads `forbidden.json`, so the explicit list is the requirement (Task 3 spec review).
- R26 -> `[PR1]` `worker/DEPLOY.md` states the contract of Design §4. It names: the role (placeholder `lean_worker`), targeting the llama-server role's host group, and its two facts; the math-proofs SHA, and the elan version with its sha256; the deploy-time steps, with group read access to the checkout, `.lake` and `~/.elan`; the system unit with `StateDirectory=`, `NoNewPrivileges=yes`, `PrivateTmp=yes`, `ProtectSystem=strict`, `MemoryMax` and `CPUQuota`; no `RestrictNamespaces=`, and no `SystemCallFilter=` dropping `unshare` or `clone3`; `/usr/bin/bwrap` only; the environment of R19 plus `ELAN_HOME` and a `PATH` starting with its `bin` (the service user is not the deploy user); the post-deploy assertion of `sandbox_ok: true`, the pinned SHA and `worker_client.py selftest` exit 0; no firewall restriction on `:8082`, with `LEAN_WORKER_BIND` set to the host's LAN address until co-location and to `127.0.0.1:8082` after; traverse permission on every parent of the read paths, the deploy user's home included; the molecule guard; the bump trigger (`lean-toolchain`, `lake-manifest.json`, `worker/`, `scripts/CheckProofs.lean`, `scripts/forbidden_tokens.py`); the branch-SHA override; and where `MATH_PROOFS_WORKER_URL` is set before co-location. — the operator dropped the `:8082` restriction (2026-12-08); the role's service user needs `ELAN_HOME` and `PATH` to find lake (ansible session; measured on `claude`: `lake env printenv LEAN_PATH` works on a read-only root with a foreign HOME).
- R2 -> `[PR1]` `euclid/challenge/EuclidChallenge.lean` declares exactly four theorems, each with body `sorry`: `theorem Euclid.exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p`, `theorem Euclid.infinite_primes : {p : ℕ | Nat.Prime p}.Infinite`, `theorem Euclid.mathlib_form : type_of% @Nat.exists_infinite_primes`, and `theorem Euclid.infinite_primes_mathlib_form : type_of% @Nat.infinite_setOfPred_prime`. Each of the last two carries a docstring naming its Mathlib lemma. — the operator added a second Mathlib converse, for `infinite_primes` (2026-12-08, D Task 4 code review), as lean.md asks where Mathlib has the result.
- R3 -> `[PR1]` `euclid/comparator.json` parses to `{"challenge_module": "EuclidChallenge", "solution_module": "Euclid", "theorem_names": ["Euclid.exists_prime_gt", "Euclid.infinite_primes", "Euclid.mathlib_form", "Euclid.infinite_primes_mathlib_form"], "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}`. — the fourth theorem name follows R2; "parses to" because the file is formatted over several lines, as the probe fixture is, and the checker reads JSON, not bytes.
- R8 -> `[PR1]` `euclid/Euclid/Basic.lean` proves the four R2 theorems under the same names and verbatim statements. It also proves `theorem Euclid.exists_prime_gt_zero : ∃ p, 0 < p ∧ Nat.Prime p`, `theorem Euclid.exists_prime_gt_ten : ∃ p, 10 < p ∧ Nat.Prime p` and `theorem Euclid.primes_not_bounded : ¬ ∃ N, ∀ p, Nat.Prime p → p ≤ N`. No `.lean` file under `euclid/` contains the line `import Mathlib`. — R2 now has four theorems.
- R12 -> `[PR1]` `GET /health` returns HTTP 200 with a JSON object holding exactly `worker_rev` (40-hex: the checkout's commit, read once at startup and never re-read, so it names the code the running process loaded), `mathlib_rev` (the `mathlib` rev of the worker's own `lake-manifest.json`), `model_reachable` (boolean), `sandbox_ok` (boolean) and `sandbox_detail` (text, empty when `sandbox_ok` is true). — the role's `worker_rev == pinned SHA` check proves the running code only if the value is fixed at process start (ansible session, round-4 review of the role).
- R26 -> `[PR1]` `worker/DEPLOY.md` states the contract of Design §4. It names: the role (placeholder `lean_worker`), targeting the llama-server role's host group, and its two facts; the math-proofs SHA, and the elan version with its sha256; the deploy-time steps, with group read access to the checkout, `.lake` and `~/.elan`; the system unit with `StateDirectory=`, `NoNewPrivileges=yes`, `PrivateTmp=yes`, `ProtectSystem=strict`, `MemoryMax` and `CPUQuota`; no `RestrictNamespaces=`, and no `SystemCallFilter=` dropping `unshare` or `clone3`; `/usr/bin/bwrap` only; the environment of R19 plus `ELAN_HOME` and a `PATH` starting with its `bin` (the service user is not the deploy user); the post-deploy assertion of `sandbox_ok: true`, the pinned SHA and `worker_client.py selftest` exit 0; no firewall restriction on `:8082`, with the unit setting `LEAN_WORKER_BIND=0.0.0.0:8082` (a fixed LAN address can be absent at boot, and the role's own checks use `127.0.0.1:8082`); traverse permission on every parent of the read paths, the deploy user's home included; the molecule guard; the bump trigger (`lean-toolchain`, `lake-manifest.json`, `worker/`, `scripts/CheckProofs.lean`, `scripts/forbidden_tokens.py`); the branch-SHA override; and where `MATH_PROOFS_WORKER_URL` is set before co-location. — the operator dropped the `:8082` restriction (2026-12-08); the role's service user needs `ELAN_HOME` and `PATH` to find lake (ansible session; measured on `claude`: `lake env printenv LEAN_PATH` works on a read-only root with a foreign HOME).; the unit binds `0.0.0.0:8082` because a LAN-address bind fails with Errno 99 when the unit starts before the address exists (ansible session, role external review).
- R16 -> `[PR1]` Every sandboxed step and the R29 self-test run as `/usr/bin/bwrap --clearenv --unshare-all --new-session --die-with-parent --ro-bind /usr /usr --symlink usr/lib64 /lib64 --size 67108864 --tmpfs /home`, then `--ro-bind` of the toolchain directory and the worker checkout, `--size 67108864 --tmpfs /run`, `--size 536870912 --tmpfs /tmp`, `--proc /proc --dev /dev`, `--size 1048576 --tmpfs /dev/shm`, `--ro-bind` of the step's inputs, `--remount-ro /dev`, `--remount-ro /`, and `--setenv` of `LEAN_SYSROOT` (the toolchain directory), `LEAN_PATH` (computed once at startup from `lake env printenv LEAN_PATH` in the checkout, with the job's built-module directory first), `LEAN_SRC_PATH` (the job's source directory, then the checkout's source path) and `PATH` (the toolchain `bin` and `/usr/bin`). No sandbox has a writable bind. The sandboxed command runs under a 268,435,456-byte `RLIMIT_FSIZE`, with Lean's stdout redirected to stderr. Compiles pass the lakefile's `leanOptions` as `-D` flags and `--json`, and never `-DwarningAsError=true`; the build refuses on any error, and on any warning positioned inside the target declaration. A build step's only stdout is a tar of the module just built. The worker unpacks only members named `<module path>.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, `.ir.sig` or `.c` for that module, as regular files that do not already exist. It refuses the build at step `build` on any other member, link, device or overwrite, on more than 536,870,912 bytes in one stream, or on more than 1,073,741,824 bytes or 512 files across the candidate. — bwrap must create an input's mount-point parents before the root is remounted read-only; otherwise a job directory under systemd's `StateDirectory` (`/var/lib/...`) fails with `Can't mkdir parents ... Read-only file system` (Task 6 re-review, measured; the self-test passes with this order and state under `/var/tmp`).
- N1 -> CI never calls a deployed worker (no workflow names `MATH_PROOFS_WORKER_URL`, `lean_worker` or `8082`, as R22 pins), and no merge depends on one; the worker's code is unit-tested in `make test` like any other code. — the plan's non-goal check found N1 ambiguous between the deployed endpoint and the worker's own tests, which R21 requires to run.
- R13 -> `[PR1]` `POST /check` takes `{"project", "files", "module", "theorem", "candidate"}`, where `files` maps file paths relative to the project directory to file text. It returns `{"status": "pass"}` or `{"status": "refused", "step": <step>, "detail": <text>}`, where `<step>` is one of `request`, `preflight`, `prepass`, `build`, `timeout`, `replay`, `syntax`, `axioms`, `forbidden`. Before any candidate it runs the pre-flight of Design §3 step 0, and any refusal other than the target's own `sorryAx` at `axioms` is returned at step `preflight`, except a pre-pass refusal, which keeps step `prepass`. It refuses at `request` when any of these holds: a field is missing; the project name does not `fullmatch` `[a-z][a-z0-9-]*`; its UpperCamelCase library name is `Init`, `Std`, `Lean`, `Lake` or `Mathlib`, or a module root on the worker's `LEAN_PATH` other than the checkout's own `.lake/build/lib/lean`; a path does not `fullmatch` `forbidden.json` or `[A-Z][A-Za-z0-9_]*(/[A-Z][A-Za-z0-9_]*)*\.lean`, or a `.lean` path other than `<Lib>.lean` (the library's root module) has a first component that is not the library name; `forbidden.json` is absent or not R4's shape; a file or the candidate matches `FORBIDDEN_RE`; the target theorem's body is neither `sorry` nor `by sorry`; there are more than 64 files; `sandbox_ok` is false (detail `sandbox unavailable: <sandbox_detail>`). — the pre-pass runs inside the pre-flight, so R21's `refused:prepass` siblings need the exception; the root module `<Lib>.lean` is part of every project; the checkout builds `Euclid`, so its own build directory would refuse project `euclid` as a module root (Task 7 review).
- R16 -> `[PR1]` Every sandboxed step and the R29 self-test run as `/usr/bin/bwrap --clearenv --unshare-all --new-session --die-with-parent --ro-bind /usr /usr --symlink usr/lib64 /lib64 --size 67108864 --tmpfs /home`, then `--ro-bind` of the toolchain directory and the worker checkout, `--size 67108864 --tmpfs /run`, `--size 536870912 --tmpfs /tmp`, `--proc /proc --dev /dev`, `--size 1048576 --tmpfs /dev/shm`, `--ro-bind` of the step's inputs, `--remount-ro /dev`, `--remount-ro /`, and `--setenv` of `LEAN_SYSROOT` (the toolchain directory), `LEAN_PATH` (computed once at startup from `lake env printenv LEAN_PATH` in the checkout, less the checkout's own `.lake/build/lib/lean`, with the job's built-module directory first), `LEAN_SRC_PATH` (the job's source directory, then the checkout's source path) and `PATH` (the toolchain `bin` and `/usr/bin`). No sandbox has a writable bind. The sandboxed command runs under a 268,435,456-byte `RLIMIT_FSIZE`, with Lean's stdout redirected to stderr. Compiles pass the lakefile's `leanOptions` as `-D` flags and `--json`, and never `-DwarningAsError=true`; the build refuses on any error, on any warning positioned inside the target declaration other than a `sorry` warning (`hasSorry`), and when the step's stderr exceeds the 67,108,864 bytes the worker keeps. A build step's only stdout is a tar of the module just built. The worker unpacks only members named `<module path>.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, `.ir.sig` or `.c` for that module, as regular files that do not already exist. It refuses the build at step `build` on any other member, link, device or overwrite, on more than 536,870,912 bytes in one stream, or on more than 1,073,741,824 bytes or 512 files across the candidate. — the pre-flight builds the target's own `sorry`, which warns; the build's messages arrive on stderr, which the worker cuts at 64 MiB, so a flood could hide a target warning; the checkout's prebuilt `.olean`s must not stand in for request modules (Task 7 review).
- R21 -> `[PR1]` `tests/test_worker.py` drives the real pipeline with a fake model server on a core-only fixture, `tests/fixtures/worker-probes/`. The fixture's `forbidden.json` maps `Nat.add_comm` to `Init.Data.Nat.Basic`, and a helper lemma proved with `Nat.add_comm` sits in a separate file that begins with `module`. Expected outcomes: a known-good headline proof gives `closed`; a direct `Nat.add_comm` citation gives `refused:forbidden`; a citation of only the helper gives `refused:forbidden`; an alias-style re-declaration `theorem myAdd : ∀ a b : Nat, a + b = b + a := @Nat.add_comm` cited by name gives `refused:forbidden`; a list naming `Nat.no_such_constant` gives `refused:preflight` with `unknown constant` in its detail; a sibling theorem left as `sorry` in the target's own file, and one in an imported sibling module, each give `closed` with the target proved; a request whose sibling module fails to build gives `refused:preflight`; an `@[init]`-attributed sibling that calls `IO.Process.exit 0` gives `refused:prepass`, and, with the pre-pass bypassed, never gives `pass`; a candidate whose built `.olean` carries a different type for the target gives `refused:forbidden` or a type-mismatch refusal, never `pass`; a sandboxed write past the cap to `/` and to `/dev/shm` each fails inside the sandbox; project `mathlib` and project `batteries` each give `refused:request`; a request file containing `debug.skipKernelTC` gives `refused:request`; a candidate containing `exact?` gives `refused:request`; `decide +native` gives `refused:request`; a path with a trailing newline gives `refused:request`; with the self-test forced false, a request gives `refused:request` with `sandbox unavailable`; a sibling using `run_cmd` gives `refused:prepass`; a candidate followed by a second command gives `refused:prepass`; a `sorry` candidate gives `refused:axioms`; an auto-bound implicit gives `refused:build`; a candidate using a deprecated alias gives `refused:build`; a build whose tar holds a symlink, a `../` member, a `Mathlib/` member, an overwrite of an earlier module's `.olean`, or more bytes than the stream cap each gives `refused:build`; unparseable model output gives `no_proof`; a lowered timeout gives `refused:timeout`. Each containment probe — `run_tac` writing a file, `eval%` running `IO.FS.writeFile`, `by_elab`, `run_conv`, `initialize`, signalling a host PID, connecting to `/run/user/<uid>/bus` and to a unix socket under `$HOME`, a `setsid` survivor — is refused at `prepass` through the pipeline, except `eval%`, which core Lean does not parse, so on the core-only fixture that probe is refused at `build`. Run directly through `sandbox-probe`, each leaves no file, signal, connection or surviving process outside the sandbox, while its control write to `/tmp` appears in the tar stream. Every thread pool the tests create is sized by `lean_pool.workers`. — `eval%` is Mathlib syntax and the fixture is core-only (Task 7).
- R11 -> `[PR1]` `worker/` holds `lean_worker.py` (the service, plus a `sandbox-probe <file>` entry point), `settings.json`, `DEPLOY.md`, `README.md`, and `fixture/`, a core-only project with its own `forbidden.json` that the R29 self-test and R31 `selftest` use. R21's test fixture stays in `tests/fixtures/worker-probes/`. `settings.json` has the keys `model` (`qwen4:35b-a3b`), `temperatures` (`[0.2, 0.4, 0.6, 0.8]`; attempt n uses entry (n-1) mod the list's length), `max_tokens` (16384), `reasoning_effort` (`low`), `model_timeout_s` (900), `compile_timeout_s` (300) and `parallel_attempts` (1). The worker's tests are `tests/test_worker.py` and `tests/test_worker_client.py`. — Task 8 review: one `temperature` key could not express the `low16k` rotation Phase A measured; operator chose the rotation 2026-12-09.
- R14 -> `[PR1]` `POST /prove` takes the R13 fields without `candidate`, plus `attempts`, an integer from 1 to 8 (default 8; any other value is HTTP 400). It returns when the job ends: `{"status": "closed", "proof": <text>, "log": [...]}` or `{"status": "open", "log": [...]}`. Each log entry is `{"attempt": n, "outcome": <"pass" | "refused:<step>" | "no_proof" | "model_error">, "completion_tokens": n, "wall_s": x}`. The pre-flight runs before the first model call; a pre-flight refusal returns `{"status": "refused", "step": "preflight", "detail": <text>}` with no model call. Attempt 1's prompt carries the module's file and the theorem's statement; every later attempt's prompt also carries the previous attempt's outcome and refusal detail, capped at 8,000 characters. A model candidate holding a `FORBIDDEN_RE` token is logged `refused:request` and is never built. When the client disconnects, the worker sends SIGKILL to the running candidate's bwrap process within 5 s, closes every in-flight model request, and ends the job. — Task 8 review: the model's candidate skipped the token filter `/check` applies, and the operator chose Phase A's error feedback 2026-12-09 (goal state left out).
- R29 -> `[PR1]` The worker runs the sandbox self-test once at startup, before it serves, and then every 60 s on a background thread; no request runs it inline. The self-test is R16's sandbox around a core-only compile and replay of a built-in fixture module, which must succeed, and a sandboxed attempt to write a canary path under `STATE_DIRECTORY`, after which the canary must be absent on the host. An unsandboxed write to a sibling path must succeed first, as a control. The latest result sets `sandbox_ok`, and `sandbox_detail` to the failing step's stderr. `POST /check` and `POST /prove` are refused at step `request` with a detail starting `sandbox unavailable:` when the latest result failed or is more than 180 s old. — Task 8 review: a job-path recheck ran the self-test inside requests, delaying R15's 503 by up to 120 s; a background refresh keeps containment re-verified without any request waiting on it.
- R14 -> `[PR1]` `POST /prove` takes the R13 fields without `candidate`, plus `attempts`, an integer from 1 to 8 (default 8; any other value is HTTP 400). It returns when the job ends: `{"status": "closed", "proof": <text>, "log": [...]}` or `{"status": "open", "log": [...]}`. Each log entry is `{"attempt": n, "outcome": <"pass" | "refused:<step>" | "no_proof" | "model_error">, "completion_tokens": n, "wall_s": x}`. The pre-flight runs before the first model call; a pre-flight refusal returns `{"status": "refused", "step": "preflight", "detail": <text>}` with no model call. Attempt 1's prompt carries the module's file and the theorem's statement; every later attempt's prompt also carries the outcome of the latest attempt finished when it starts, if any, with that attempt's detail (the refusal detail, the no-proof note or the model error), whose first 8,000 characters are kept and followed by a truncation marker when longer. A model candidate holding a `FORBIDDEN_RE` token is logged `refused:request` and is never built. When the client disconnects, the worker sends SIGKILL to the running candidate's bwrap process within 5 s, closes every in-flight model request, and ends the job. — Task 8 re-review: "previous attempt" does not hold for parallel_attempts above 1, and the cap and feedback forms needed stating.
- R11 -> `[PR1]` `worker/` holds `lean_worker.py` (the service, plus a `sandbox-probe <file>` entry point), `settings.json`, `DEPLOY.md` and `README.md`. `tests/fixtures/worker-fixture/` is a core-only project with its own `forbidden.json` that the R29 self-test and R31 `selftest` use; R21's test fixture stays in `tests/fixtures/worker-probes/`. `settings.json` has the keys `model` (`qwen4:35b-a3b`), `temperatures` (`[0.2, 0.4, 0.6, 0.8]`; attempt n uses entry (n-1) mod the list's length), `max_tokens` (16384), `reasoning_effort` (`low`), `model_timeout_s` (900), `compile_timeout_s` (300) and `parallel_attempts` (1). The worker's tests are `tests/test_worker.py` and `tests/test_worker_client.py`. — Task 9: stage 1's orphan rule refuses tracked `.lean` files outside a library except under `tests/fixtures/`, and widening that exemption loosens an allow-path.
- R20 -> `[PR1]` `scripts/worker_client.py` reads `MATH_PROOFS_WORKER_URL`, default `http://127.0.0.1:8082`, and ignores proxy settings. Its exit codes: 0 on `pass` or `closed`; 1 on `refused` or `open`; 3 when the worker is busy; 4 when `prove --apply` cannot write a `closed` proof, printing `cannot apply the proof to <file>: <reason>`, including when the module file changed since the request was read; 5 when `/health`'s `mathlib_rev` differs from the local manifest's, or `/health` lacks it, printing `worker Mathlib <worker rev> != local <local rev>; bump the worker's pinned math-proofs SHA`, or when the local manifest is missing or unreadable; 6 on HTTP 400, 404 or 413; 7 when no worker answers `/health`, printing `no lean worker at <url>: set MATH_PROOFS_WORKER_URL (worker/DEPLOY.md)`; 8 on `sandbox_ok: false`, or on `model_reachable: false` for `prove`, printing `lean worker unhealthy: <detail>; report to the operator`; 9 on HTTP 5xx, on a `check` or `prove` timeout after `/health` answered, and on an answer the client cannot read, including a status the endpoint does not return (R13 for `/check`, R14 for `/prove`) or a `closed` answer without a proof. Usage errors keep argparse's exit 2. `prove` and `check` replace the target's body with `sorry` in memory and never write the tree, except that `prove --apply` splices a `closed` proof into the module file. — Task 9 review: an --apply write failure shared exit 1 with "not proved", and timeouts, unreadable answers and a missing local manifest had no code.
- R31 -> `[PR1]` `worker_client.py selftest` calls only `/health` and `/check`, never `/prove`, and does not require `model_reachable`. Against `tests/fixtures/worker-fixture/` it sends one known-good candidate (expects `pass`) and one direct citation of a fixture-listed constant (expects `refused:forbidden`). It then sends the real proof of `Euclid.exists_prime_gt` from the deployed checkout's `euclid/` (expects `pass`), which reads Mathlib's cache as the service user. It exits 0 only when all three hold. — R11 moved the fixture under tests/fixtures/.
- R20 -> `[PR1]` `scripts/worker_client.py` reads `MATH_PROOFS_WORKER_URL`, default `http://127.0.0.1:8082`, and ignores proxy settings. Its exit codes: 0 on `pass` or `closed`; 1 on `refused` or `open`; 3 when the worker is busy; 4 when `prove --apply` cannot write a `closed` proof, printing `cannot apply the proof to <file>: <reason>`, including when the module file changed since the request was read; 5 when `/health`'s `mathlib_rev` differs from the local manifest's, or `/health` lacks it, printing `worker Mathlib <worker rev> != local <local rev>; bump the worker's pinned math-proofs SHA`, or when the local manifest is missing or unreadable; 6 on HTTP 400, 404 or 413; 7 when no worker answers `/health`, printing `no lean worker at <url>: set MATH_PROOFS_WORKER_URL (worker/DEPLOY.md)`; 8 on `sandbox_ok: false`, or on `model_reachable: false` for `prove`, printing `lean worker unhealthy: <detail>; report to the operator`; 9 on HTTP 5xx, on a `check` or `prove` timeout or lost connection after `/health` answered, and on an answer the client cannot read, including a status the endpoint does not return (R13 for `/check`, R14 for `/prove`) or a `closed` answer without a proof. Usage errors keep argparse's exit 2, which also covers a project, theorem or candidate file that cannot be read and a target body that cannot be located, printing `cannot locate the body of <theorem> in <file>`; an interrupt exits 130, and closing the connection cancels the worker's job. `prove` and `check` replace the target's body with `sorry` in memory and never write the tree, except that `prove --apply` splices a `closed` proof into the module file. — Task 9 re-review: a connection lost mid-job printed the no-worker message, and exits 2 and 130 were unstated.
- R29 -> `[PR1]` The worker runs the sandbox self-test once at startup, before it serves, and then every 60 s on a background thread; no request runs it inline. The self-test is R16's sandbox around a core-only compile and replay of `tests/fixtures/worker-fixture/`'s known-good module, which must succeed, and a sandboxed attempt to write a canary path under `STATE_DIRECTORY`, after which the canary must be absent on the host. An unsandboxed write to a sibling path must succeed first, as a control. One self-test run has a total budget of 90 s; a run that exceeds it, or raises, is a failed result with that reason as its detail. The latest result sets `sandbox_ok`, and `sandbox_detail` to the failing step's stderr; once the latest result is more than 180 s old, `/health` reports `sandbox_ok: false` with a detail naming its age. `POST /check` and `POST /prove` are refused at step `request` with a detail starting `sandbox unavailable:` when the latest result failed or is more than 180 s old. — Task 8 cycle-3 review: a slow passing run could age past 180 s, `/health` could report a stale pass while jobs were refused, a crash kept an old pass, and R11 names the fixture the self-test should use.
- R15 -> `[PR1]` Candidate checks take one checker lock. `POST /check` waits for it up to `compile_timeout_s` plus 30 s, then gets HTTP 503 with `{"status": "busy"}`. While a prove runs, another `POST /prove` gets HTTP 503 with `{"status": "busy", "project": <p>, "theorem": <t>}`. A request body over 1 MiB gets HTTP 413. At most 32 connections are served at once; a further connection gets HTTP 503 with `{"status": "busy"}`, and a request whose headers and body are not fully read within 60 s in total is dropped. At most `parallel_attempts` model calls run at once. A timeout or cancel sends SIGKILL to the bwrap process. — Phase 3 security review: unbounded handler threads and a per-read timeout let one LAN caller hold the worker with slow partial bodies.
- R13 -> `[PR1]` `POST /check` takes `{"project", "files", "module", "theorem", "candidate"}`, where `files` maps file paths relative to the project directory to file text. It returns `{"status": "pass"}` or `{"status": "refused", "step": <step>, "detail": <text>}`, where `<step>` is one of `request`, `preflight`, `prepass`, `build`, `timeout`, `replay`, `syntax`, `axioms`, `forbidden`. Before any candidate it runs the pre-flight of Design §3 step 0, and any refusal other than the target's own `sorryAx` at `axioms` is returned at step `preflight`, except a pre-pass refusal, which keeps step `prepass`. It refuses at `request` when any of these holds: a field is missing; the project name does not `fullmatch` `[a-z][a-z0-9-]*`; its UpperCamelCase library name is `Init`, `Std`, `Lean`, `Lake` or `Mathlib`, or a module root on the worker's `LEAN_PATH` other than the checkout's own `.lake/build/lib/lean`; a path does not `fullmatch` `forbidden.json` or `[A-Z][A-Za-z0-9_]*(/[A-Z][A-Za-z0-9_]*)*\.lean`, or a `.lean` path other than `<Lib>.lean` (the library's root module) has a first component that is not the library name; `forbidden.json` is absent or not R4's shape; a file or the candidate matches `FORBIDDEN_RE`; there are more than 64 files; `sandbox_ok` is false (detail `sandbox unavailable: <sandbox_detail>`). The target's body is located by Lean, never by a Python lexer: `scripts/CheckProofs.lean` mode `locate <module> <theorem>`, run in R16's sandbox with initializers off, parses the request module with Lean's parser and prints `locate <theorem> <start> <end> <sorry|other>`, the UTF-8 byte range of the target declaration's body and whether that body is `sorry` or `by sorry`. The worker refuses at step `preflight` when the target is not declared exactly once or its body is not `sorry` or `by sorry`, and splices each candidate into exactly that byte range. — Phase 3: three rounds of a Python lexer mirroring Lean each left a gap (trailing comments, raw strings, char literals) through which `/check` passed a candidate Lean never compiled; operator chose Lean-side location 2026-12-09.
- R13 -> `[PR1]` `POST /check` takes `{"project", "files", "module", "theorem", "candidate"}`, where `files` maps file paths relative to the project directory to file text. It returns `{"status": "pass"}` or `{"status": "refused", "step": <step>, "detail": <text>}`, where `<step>` is one of `request`, `preflight`, `prepass`, `build`, `timeout`, `replay`, `syntax`, `axioms`, `forbidden`. Before any candidate it runs the pre-flight of Design §3 step 0, and any refusal other than the target's own `sorryAx` at `axioms` is returned at step `preflight`, except a pre-pass refusal, which keeps step `prepass`. It refuses at `request` when any of these holds: a field is missing; the project name does not `fullmatch` `[a-z][a-z0-9-]*`; its UpperCamelCase library name is `Init`, `Std`, `Lean`, `Lake` or `Mathlib`, or a module root on the worker's `LEAN_PATH` other than the checkout's own `.lake/build/lib/lean`; a path does not `fullmatch` `forbidden.json` or `[A-Z][A-Za-z0-9_]*(/[A-Z][A-Za-z0-9_]*)*\.lean`, or a `.lean` path other than `<Lib>.lean` (the library's root module) has a first component that is not the library name; `forbidden.json` is absent or not R4's shape; a file or the candidate matches `FORBIDDEN_RE`; there are more than 64 files; `sandbox_ok` is false (detail `sandbox unavailable: <sandbox_detail>`). The target's body is located by Lean, never by a Python lexer: `scripts/CheckProofs.lean` mode `locate <module> <theorem>`, run in R16's sandbox with initializers off, parses the request module with Lean's parser and prints exactly two lines, `locate <theorem> <start> <end> <sorry|other>` (the UTF-8 byte range of the target declaration's body term, first token to last token, and whether that body is `sorry` or `by sorry`) and `locate-line <theorem> <line>` (the line of its `theorem` or `lemma` keyword, which bounds the build-warning region). The worker refuses at step `preflight` when the target is not declared exactly once or its body is not `sorry` or `by sorry`, and splices each candidate into exactly that byte range. — Task 12: the build-warning region needs the declaration's line, which the byte range alone does not give.
- R13 -> `[PR1]` `POST /check` takes `{"project", "files", "module", "theorem", "candidate"}`, where `files` maps file paths relative to the project directory to file text. It returns `{"status": "pass"}` or `{"status": "refused", "step": <step>, "detail": <text>}`, where `<step>` is one of `request`, `preflight`, `prepass`, `build`, `timeout`, `replay`, `syntax`, `axioms`, `forbidden`. Before any candidate it runs the pre-flight of Design §3 step 0, and any refusal other than the target's own `sorryAx` at `axioms` is returned at step `preflight`, except a pre-pass refusal, which keeps step `prepass`. It refuses at `request` when any of these holds: a field is missing; the project name does not `fullmatch` `[a-z][a-z0-9-]*`; its UpperCamelCase library name is `Init`, `Std`, `Lean`, `Lake` or `Mathlib`, or a module root on the worker's `LEAN_PATH` other than the checkout's own `.lake/build/lib/lean`; a path does not `fullmatch` `forbidden.json` or `[A-Z][A-Za-z0-9_]*(/[A-Z][A-Za-z0-9_]*)*\.lean`, or a `.lean` path other than `<Lib>.lean` (the library's root module) has a first component that is not the library name; `forbidden.json` is absent or not R4's shape; a file or the candidate matches `FORBIDDEN_RE`; there are more than 64 files; `sandbox_ok` is false (detail `sandbox unavailable: <sandbox_detail>`). The target's body is located by Lean, never by a Python lexer: `scripts/CheckProofs.lean` mode `locate <module> <theorem>`, run in R16's sandbox like `candidate-pre` (header imports processed with initializers enabled, after the initializer scan of the request-built import closure), parses the request module with Lean's parser without elaborating it and prints exactly two lines, `locate <theorem> <start> <end> <sorry|other>` (the UTF-8 byte range of the target declaration's body term, first token to last token, and whether that body is `sorry` or `by sorry`) and `locate-line <theorem> <line>` (the line of its `theorem` or `lemma` keyword, which bounds the build-warning region). The worker refuses at step `preflight` when the target is not declared exactly once or its body is not `sorry` or `by sorry`, and splices each candidate into exactly that byte range. — Task 12 re-review: `locate` shares `candidate-pre`'s parse path, which enables initializers for the header; the scan is what keeps a request-built initializer from forging its lines.
- finding R4 (2026-12-10, PR1, reviewer both): DIFFERS — euclid/forbidden.json is byte-exact and stage 1 requires the file (probe fixtures included), but _forbidden_load also refuses any constant or module name outside the ASCII LEAN_NAME_RE, so a well-shaped object naming a real Lean constant such as `pow_le_pow_left₀` is a stage-1 finding although R4 only requires an object mapping constant names to module names (the Backlog row 'forbidden.json name grammar' records the gap).
- R4 -> `euclid/forbidden.json` is `{"forbidden": {"Nat.exists_infinite_primes": "Mathlib.Data.Nat.Prime.Infinite", "Nat.not_bddAbove_setOfPred_prime": "Mathlib.Data.Nat.Prime.Infinite", "Nat.infinite_setOfPred_prime": "Mathlib.Data.Nat.PrimeFin", "Nat.exists_prime_lt_and_le_two_mul": "Mathlib.NumberTheory.Bertrand"}}`. Stage 1 requires a `forbidden.json` in every project directory, including the probe fixture projects under `tests/fixtures/`. It must be a JSON object with exactly the key `forbidden`, whose value is an object, possibly empty, mapping constant names to module names, each a dotted name of ASCII identifiers (`LEAN_NAME_RE`). Any other shape, or a name outside that grammar, is a stage-1 finding naming the file. — spec alignment 2026-12-10: stage 1 also applies the ASCII Lean-name grammar to every entry; a non-ASCII constant cannot be listed yet (Backlog row "forbidden.json name grammar").
- finding R14 (2026-12-10, PR1, reviewer both): DIFFERS — R14 says a /prove pre-flight refusal returns step `preflight`, but _prove_claimed returns pipeline.preflight's refusal unchanged, so a pre-pass refusal comes back as step `prepass` and a `\r\r\n` ValueError as step `request` (R13's prepass exception was amended for /check only); the rest holds: attempts 1-8 default 8 else 400, closed/open with the log entry shape, feedback of the latest finished attempt capped at 8,000 chars plus marker, FORBIDDEN_RE candidates logged refused:request unbuilt, and disconnect cancels model sockets and SIGKILLs the process group.
- R14 -> `[PR1]` `POST /prove` takes the R13 fields without `candidate`, plus `attempts`, an integer from 1 to 8 (default 8; any other value is HTTP 400). It returns when the job ends: `{"status": "closed", "proof": <text>, "log": [...]}` or `{"status": "open", "log": [...]}`. Each log entry is `{"attempt": n, "outcome": <"pass" | "refused:<step>" | "no_proof" | "model_error">, "completion_tokens": n, "wall_s": x}`. The pre-flight runs before the first model call; a pre-flight refusal returns `{"status": "refused", "step": <step>, "detail": <text>}` with no model call, where `<step>` is `preflight`, except as R13 says: a pre-pass refusal keeps `prepass`, and a target module whose line endings cannot be read (`\r\r\n`) is refused at `request`. Attempt 1's prompt carries the module's file and the theorem's statement; every later attempt's prompt also carries the outcome of the latest attempt finished when it starts, if any, with that attempt's detail (the refusal detail, the no-proof note or the model error), whose first 8,000 characters are kept and followed by a truncation marker when longer. A model candidate holding a `FORBIDDEN_RE` token is logged `refused:request` and is never built. When the client disconnects, the worker sends SIGKILL to the running candidate's bwrap process within 5 s, closes every in-flight model request, and ends the job. — spec alignment 2026-12-10: /prove returns the pre-flight's own step, as /check does under R13.
- finding R21 (2026-12-10, PR1, reviewer A): DIFFERS — R21 says an auto-bound implicit gives refused:build, but the test's case puts it in a second theorem after the candidate, which the real pipeline refuses at `prepass`, and it asserts `build` only with the pre-pass bypassed. The other outcomes are present: PipelineTest, RequestRefusalTest, FaultInjectionTest, ContainmentTest and RealProveTest on worker-probes, eval% at build, and lean_pool.workers pools. Two are weaker than worded: the type-mismatch case passes a different expected hash instead of building a different-typed .olean, and the `/` and `/dev/shm` cap writes are in tests/test_worker_sandbox.py, not test_worker.py.
- R21 -> `[PR1]` `tests/test_worker.py` drives the real pipeline with a fake model server on a core-only fixture, `tests/fixtures/worker-probes/`. The fixture's `forbidden.json` maps `Nat.add_comm` to `Init.Data.Nat.Basic`, and a helper lemma proved with `Nat.add_comm` sits in a separate file that begins with `module`. Expected outcomes: a known-good headline proof gives `closed`; a direct `Nat.add_comm` citation gives `refused:forbidden`; a citation of only the helper gives `refused:forbidden`; an alias-style re-declaration `theorem myAdd : ∀ a b : Nat, a + b = b + a := @Nat.add_comm` cited by name gives `refused:forbidden`; a list naming `Nat.no_such_constant` gives `refused:preflight` with `unknown constant` in its detail; a sibling theorem left as `sorry` in the target's own file, and one in an imported sibling module, each give `closed` with the target proved; a request whose sibling module fails to build gives `refused:preflight`; an `@[init]`-attributed sibling that calls `IO.Process.exit 0` gives `refused:prepass`, and, with the pre-pass bypassed, never gives `pass`; a candidate whose `candidate` run reports a type hash other than the pre-flight's gives a type-mismatch refusal, never `pass`; a sandboxed write past the cap to `/` and to `/dev/shm` each fails inside the sandbox (tested in `tests/test_worker_sandbox.py`); project `mathlib` and project `batteries` each give `refused:request`; a request file containing `debug.skipKernelTC` gives `refused:request`; a candidate containing `exact?` gives `refused:request`; `decide +native` gives `refused:request`; a path with a trailing newline gives `refused:request`; with the self-test forced false, a request gives `refused:request` with `sandbox unavailable`; a sibling using `run_cmd` gives `refused:prepass`; a candidate followed by a second command gives `refused:prepass`; a `sorry` candidate gives `refused:axioms`; an auto-bound implicit gives `refused:prepass` in a second theorem, and `refused:build` when the pre-pass is bypassed; a candidate using a deprecated alias gives `refused:build`; a build whose tar holds a symlink, a `../` member, a `Mathlib/` member, an overwrite of an earlier module's `.olean`, or more bytes than the stream cap each gives `refused:build`; unparseable model output gives `no_proof`; a lowered timeout gives `refused:timeout`. Each containment probe — `run_tac` writing a file, `eval%` running `IO.FS.writeFile`, `by_elab`, `run_conv`, `initialize`, signalling a host PID, connecting to `/run/user/<uid>/bus` and to a unix socket under `$HOME`, a `setsid` survivor — is refused at `prepass` through the pipeline, except `eval%`, which core Lean does not parse, so on the core-only fixture that probe is refused at `build`. Run directly through `sandbox-probe`, each leaves no file, signal, connection or surviving process outside the sandbox, while its control write to `/tmp` appears in the tar stream. Every thread pool the tests create is sized by `lean_pool.workers`. — spec alignment 2026-12-10: the auto-bound implicit sits in a second command, which the pre-pass refuses first; the type-mismatch case is driven by the reported hash; the write-cap probes live in the sandbox tests.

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

- (1): **Addressed**, with the operator's V6 bar (Decision 9) and the isolated goal recorded.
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

### Round 3, at `9e84604`

**Goal-fit.**

Finding:

- **(1, load-bearing)** Running `axioms` on every module refused every candidate while any other goal was open.
- **(2)** The async job model left no reader once the session ends.
- **(3)** R27's log contained neither the request nor the output.
- **(4)** The R29 self-test could pass while every check failed.
- **(5)** The `worker_rev` warning changed no decision.
- **(6)** `parallel_attempts` was set to 4 without a measurement.

Disposition: **Addressed** (operator, Decisions 6–7).

- `pass` certifies the target only.
- `/prove` is synchronous.
- R27's log is deleted.
- R29 compiles and replays.
- The warning is deleted.
- `parallel_attempts` defaults to 1.

**Ergonomics.**

Finding:

- **(1, load-bearing)** A long job returned 503 to `/check` for hours.
- **(2)** A lost job id could not be found, and restarts were undefined.
- **(3)** Infrastructure failures gave exit 1.
- **(4)** `check_project_readmes.py` in the bump trigger was noisy.
- **(5)** The per-host V items were a one-off runbook.
- **(6)** `--apply` worked only on `prove`.

Disposition: **Addressed.**

- `/check` queues on the checker lock (Decision 8, R15).
- The job model is gone with async.
- Exits 8 and 9 (R20).
- `forbidden_tokens.py` (R30).
- `selftest` runs on every deploy (R31, §4).
- `--apply` stays on the synchronous `prove`.

**Risk.**

Finding:

- **(1, load-bearing)** `syntax` needs `LEAN_SRC_PATH`.
- **(2)** The tar stream is attacker-framed, and `filter='data'` accepts shadowing and overwrites.
- **(3)** Disk was capped per stream only.
- **(4)** No `--wfail`, and Lean's stdout corrupts the tar stream.
- **(5)** The self-test ran no Lean, and its canary location was unspecified.

The build-and-replay premise was confirmed by probe.

Disposition: **Addressed** (R16, R29).

**Adversarial.**

Finding:

- **(1, load-bearing)** The project name could be `mathlib`, `batteries` or `lean`, defeating the shadowing defence.
- **(2)** No `--wfail`.
- **(3)** `pass` was narrower than claimed: ban scope, no fidelity check, the list taken from the request.
- **(4)** The multiple-open-goals false negative.
- **(5)** Weak tests: the R29 canary, the R29 refusal branch, unpack negatives, R28 matching only `forbidden:`.
- **(6)** Regexes need `fullmatch`.

Disposition: **Addressed.**

- Reserved names and package roots (R13).
- `-DwarningAsError=true`.
- Decision 6 states what `pass` covers.
- The sibling-`sorry` and unpack cases (R21).
- `reaches` and `unknown constant` asserted (R27).
- `fullmatch` (R13).

**From the operator, relayed by the ansible session.** The system-unit measurement on both hosts: bwrap works under `User=nobody` with `NoNewPrivileges=yes`, `PrivateTmp=yes` and `ProtectSystem=strict`, so both stay in the unit.

**Stop.** Round 3's findings sit mostly in implementation detail (environment variables, unpack rules, test assertions, caps), and its design corrections were removals (async jobs, R27, the warning). Both stop signals agree. Step 8 ends here (operator), and Step 8.5's external review follows.

## External Review

### Round 1 (reviewed at `0da1f8f207a7e79953f9381176331f6be12fe023`)

Report: [round1.md](2026-12-08-euclid-and-lean-worker-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Measured | Measured on `claude`, Lean 4.36.0: `lake env lean -DwarningAsError=true f.lean` on `theorem a : True := sorry` / `theorem b : True := trivial` gives rc 1 (`error: declaration uses 'sorry'`), and without the flag rc 0. Fixed: Decision 6's third bullet, §3, and R16 drop `-DwarningAsError=true`, compile with `--json`, and refuse on any error or on a warning inside the target declaration. R21 adds sibling-`sorry` cases, in the same file and in an imported module. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.2 | Fixed | R16 adds `--size 1048576 --tmpfs /dev/shm --remount-ro /dev --remount-ro /`, and §3 records the reviewer's measurement. R29's oracle is now "the canary is absent on the host", with an unsandboxed control. R21 adds write-past-cap probes to `/` and `/dev/shm`. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.3 | Fixed | R31 `selftest` also sends the real `Euclid.exists_prime_gt` proof from the deployed checkout and expects `pass`, so every deploy reads Mathlib's cache as the service user. §4 step 4 re-runs the permission step after every `cache get`. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.4 | Fixed | §3 adds step 0, a pre-flight, once per `/check` and once per `/prove` before any model call. It runs `forbidden-names` and the request as posed, allows only the target's `sorryAx`, and records the target's type. R13 adds step `preflight`, R14 refuses before any model call, and R21 moves the unknown-constant case to `refused:preflight` and adds a broken-sibling case. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.5 | Fixed | §3: `candidate`, `forbidden` and `forbidden-names` import with initializers disabled. A check counts only on its success line, never on exit status. `candidate` compares the target's type with the pre-flight's. The pre-pass refuses the `@[init]`/`@[tactic]`/`@[term_elab]`/`@[command_elab]`/`@[macro]` attribute forms and their `builtin_` variants. R24 records "no check process accepts a verdict from request-derived code". R21 adds the `@[init]` exit-0 probe and the type-mismatch case. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.6 | Fixed | R24: ADR-0006 adds `<project>/forbidden.json` to ADR-0005 decision 2's operator-review list. The CI refusal of a PR that shrinks `forbidden.json` while changing solution `.lean` files is deferred to the auto-merge job (the operator merges every PR by hand until then), as a Backlog row in this commit. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.7 | Rebutted | `lean_pool.workers` exists: `git show 0da1f8f:tests/lean_pool.py` has `def workers(cases: int, cap: int \| None = None, meminfo_path: Path = MEMINFO) -> int:` at line 35, merged in math-proofs#7. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.8 | Fixed | R11 adds `worker/fixture/` (core-only, used by R29 and R31). R21's fixture stays in `tests/fixtures/worker-probes/`. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.9 | Fixed | §6 says V3 and V4 are hand runs of `worker_client.py check`. Round 2's disposition now cites Decision 9. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.10 | Fixed | R26: `LEAN_WORKER_BIND` is set to the host's LAN address until co-location, and to `127.0.0.1:8082` after. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.11 | Fixed | §4 step 4 and R26 add traverse on every parent of the read paths, the deploy user's home included. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.12 | Fixed | R14: on disconnect the worker also closes every in-flight model request. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.13 | Rebutted | V1's figures feed V2's budget check: one real `/check` must finish under `compile_timeout_s`, so a breach is a V2 failure. A checker hash on `/health` changes no verdict, because the client re-runs the real gates on anything it uses and a stale checker costs only time. Round 3 deleted the `worker_rev` warning on the same reads-it ground. The bump itself is enforced by the role's pinned SHA. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.14 | Fixed | R15: `/check` waits up to `compile_timeout_s` plus 30 s. | unjudged || accepted as written (operator, 2026-12-08: "yes") |
| F1.15 | Rebutted | Operator decision 9 ("Isolated goal recorded, not required") chose this bar knowing a sibling citation meets it. The isolated `Euclid.exists_prime_gt` is posed and recorded in V6. | unjudged || accepted as written (operator, 2026-12-08: "yes") |

Stopped: reviewer recommended stopping in round 1

## Spec alignment (2026-12-10, PR1)

- spec: docs/superpowers/specs/2026-12-08-euclid-and-lean-worker-design.md
- anchor: 32145d40c88b10012b362da739f2eddbc5a46f87
- in scope: R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31
- out of scope: none

### Findings

| ID | Reviewer | Verdict | Reason | Amendment |
| --- | --- | --- | --- | --- |
| R4 | both | DIFFERS | euclid/forbidden.json is byte-exact and stage 1 requires the file (probe fixtures included), but _forbidden_load also refuses any constant or module name outside the ASCII LEAN_NAME_RE, so a well-shaped object naming a real Lean constant such as `pow_le_pow_left₀` is a stage-1 finding although R4 only requires an object mapping constant names to module names (the Backlog row 'forbidden.json name grammar' records the gap). | - R4 -> `euclid/forbidden.json` is `{"forbidden": {"Nat.exists_infinite_primes": "Mathlib.Data.Nat.Prime.Infinite", "Nat.not_bddAbove_setOfPred_prime": "Mathlib.Data.Nat.Prime.Infinite", "Nat.infinite_setOfPred_prime": "Mathlib.Data.Nat.PrimeFin", "Nat.exists_prime_lt_and_le_two_mul": "Mathlib.NumberTheory.Bertrand"}}`. Stage 1 requires a `forbidden.json` in every project directory, including the probe fixture projects under `tests/fixtures/`. It must be a JSON object with exactly the key `forbidden`, whose value is an object, possibly empty, mapping constant names to module names, each a dotted name of ASCII identifiers (`LEAN_NAME_RE`). Any other shape, or a name outside that grammar, is a stage-1 finding naming the file. — spec alignment 2026-12-10: stage 1 also applies the ASCII Lean-name grammar to every entry; a non-ASCII constant cannot be listed yet (Backlog row "forbidden.json name grammar"). |
| R14 | both | DIFFERS | R14 says a /prove pre-flight refusal returns step `preflight`, but _prove_claimed returns pipeline.preflight's refusal unchanged, so a pre-pass refusal comes back as step `prepass` and a `\\r\\r\\n` ValueError as step `request` (R13's prepass exception was amended for /check only); the rest holds: attempts 1-8 default 8 else 400, closed/open with the log entry shape, feedback of the latest finished attempt capped at 8,000 chars plus marker, FORBIDDEN_RE candidates logged refused:request unbuilt, and disconnect cancels model sockets and SIGKILLs the process group. | - R14 -> `[PR1]` `POST /prove` takes the R13 fields without `candidate`, plus `attempts`, an integer from 1 to 8 (default 8; any other value is HTTP 400). It returns when the job ends: `{"status": "closed", "proof": <text>, "log": [...]}` or `{"status": "open", "log": [...]}`. Each log entry is `{"attempt": n, "outcome": <"pass" \| "refused:<step>" \| "no_proof" \| "model_error">, "completion_tokens": n, "wall_s": x}`. The pre-flight runs before the first model call; a pre-flight refusal returns `{"status": "refused", "step": <step>, "detail": <text>}` with no model call, where `<step>` is `preflight`, except as R13 says: a pre-pass refusal keeps `prepass`, and a target module whose line endings cannot be read (`\\r\\r\\n`) is refused at `request`. Attempt 1's prompt carries the module's file and the theorem's statement; every later attempt's prompt also carries the outcome of the latest attempt finished when it starts, if any, with that attempt's detail (the refusal detail, the no-proof note or the model error), whose first 8,000 characters are kept and followed by a truncation marker when longer. A model candidate holding a `FORBIDDEN_RE` token is logged `refused:request` and is never built. When the client disconnects, the worker sends SIGKILL to the running candidate's bwrap process within 5 s, closes every in-flight model request, and ends the job. — spec alignment 2026-12-10: /prove returns the pre-flight's own step, as /check does under R13. |
| R21 | A | DIFFERS | R21 says an auto-bound implicit gives refused:build, but the test's case puts it in a second theorem after the candidate, which the real pipeline refuses at `prepass`, and it asserts `build` only with the pre-pass bypassed. The other outcomes are present: PipelineTest, RequestRefusalTest, FaultInjectionTest, ContainmentTest and RealProveTest on worker-probes, eval% at build, and lean_pool.workers pools. Two are weaker than worded: the type-mismatch case passes a different expected hash instead of building a different-typed .olean, and the `/` and `/dev/shm` cap writes are in tests/test_worker_sandbox.py, not test_worker.py. | - R21 -> `[PR1]` `tests/test_worker.py` drives the real pipeline with a fake model server on a core-only fixture, `tests/fixtures/worker-probes/`. The fixture's `forbidden.json` maps `Nat.add_comm` to `Init.Data.Nat.Basic`, and a helper lemma proved with `Nat.add_comm` sits in a separate file that begins with `module`. Expected outcomes: a known-good headline proof gives `closed`; a direct `Nat.add_comm` citation gives `refused:forbidden`; a citation of only the helper gives `refused:forbidden`; an alias-style re-declaration `theorem myAdd : ∀ a b : Nat, a + b = b + a := @Nat.add_comm` cited by name gives `refused:forbidden`; a list naming `Nat.no_such_constant` gives `refused:preflight` with `unknown constant` in its detail; a sibling theorem left as `sorry` in the target's own file, and one in an imported sibling module, each give `closed` with the target proved; a request whose sibling module fails to build gives `refused:preflight`; an `@[init]`-attributed sibling that calls `IO.Process.exit 0` gives `refused:prepass`, and, with the pre-pass bypassed, never gives `pass`; a candidate whose `candidate` run reports a type hash other than the pre-flight's gives a type-mismatch refusal, never `pass`; a sandboxed write past the cap to `/` and to `/dev/shm` each fails inside the sandbox (tested in `tests/test_worker_sandbox.py`); project `mathlib` and project `batteries` each give `refused:request`; a request file containing `debug.skipKernelTC` gives `refused:request`; a candidate containing `exact?` gives `refused:request`; `decide +native` gives `refused:request`; a path with a trailing newline gives `refused:request`; with the self-test forced false, a request gives `refused:request` with `sandbox unavailable`; a sibling using `run_cmd` gives `refused:prepass`; a candidate followed by a second command gives `refused:prepass`; a `sorry` candidate gives `refused:axioms`; an auto-bound implicit gives `refused:prepass` in a second theorem, and `refused:build` when the pre-pass is bypassed; a candidate using a deprecated alias gives `refused:build`; a build whose tar holds a symlink, a `../` member, a `Mathlib/` member, an overwrite of an earlier module's `.olean`, or more bytes than the stream cap each gives `refused:build`; unparseable model output gives `no_proof`; a lowered timeout gives `refused:timeout`. Each containment probe — `run_tac` writing a file, `eval%` running `IO.FS.writeFile`, `by_elab`, `run_conv`, `initialize`, signalling a host PID, connecting to `/run/user/<uid>/bus` and to a unix socket under `$HOME`, a `setsid` survivor — is refused at `prepass` through the pipeline, except `eval%`, which core Lean does not parse, so on the core-only fixture that probe is refused at `build`. Run directly through `sandbox-probe`, each leaves no file, signal, connection or surviving process outside the sandbox, while its control write to `/tmp` appears in the tar stream. Every thread pool the tests create is sized by `lean_pool.workers`. — spec alignment 2026-12-10: the auto-bound implicit sits in a second command, which the pre-pass refuses first; the type-mismatch case is driven by the reported hash; the write-cap probes live in the sandbox tests. |

### Reviewed

- none

### Verifications

- V1: no evidence recorded
- V2: no evidence recorded
- V3: no evidence recorded
- V4: no evidence recorded
- V5: no evidence recorded
- V6: no evidence recorded
- V7: no evidence recorded
