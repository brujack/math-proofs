# Proof-integrity gate (sub-project C, part 1)

- **Approved:** 2026-12-06

## Problem

`lake build --wfail` is this repo's only proof check, and it catches `sorry` and nothing else in the trust base. `~/.claude/standards/lean.md` ("Trust base") records that a custom `axiom`, `native_decide` and a `debug.skipKernelTC` kernel bypass all compile with exit 0. CLAUDE.md says no proof merges before a proof-integrity gate exists (Backlog P1 "proof-integrity gate"). This spec builds that gate as one command, `make check-proofs`. A later local Lean worker harness (ai-config spec `2026-12-05-local-lean-worker-design.md`) may call it as part of its acceptance step, inside its own sandbox.

Statement fidelity (`lake comparator`, challenge files, the equivalence-rule reword) is C part 2 and out of scope here.

## Trust model

PR authors (the operator and Claude sessions) are trusted not to attack the build machine. The gate defends against proofs that are wrong, not against code that attacks the gate: `lake build` runs a PR's macros and `elab` code unsandboxed, locally and in CI, and such code could alter the gate's own run (ai-config round-1 finding 1, measured with a `by_elab` body writing to a `$GITHUB_PATH` stand-in). Hostile text, such as a local model's proof candidates, must pass the worker harness's sandbox before it reaches a PR. A PR that edits the gate's own files (Makefile, checker, scripts, workflow template) is reviewed by a human like any other change. ADR-0004 records this.

## Measurements (2026-12-06, `claude`, Lake 5.0.0, Lean 4.36.0)

All runs used scratch Lake projects in the session scratchpad, not this repo's tree.

**Round 0: `lake check` (rejected).** It builds and replays the default targets in a bwrap sandbox and fails on a non-standard axiom. It caught a custom axiom, `native_decide` and `sorry` (rc 1 each, axiom named). But:

- **Cost:** it replays the whole import closure on every run, with no cache: 91 s for a prelude-only project and 92 s when re-run unchanged (ergonomics lens), 174 s for `import Mathlib.Data.Nat.Prime.Infinite`, and **3253 s with 10.4 GB peak RSS for `import Mathlib`**.
- **Platform:** on the Studio (macOS 27.2.1) it exits 2: `` `lake check` sandboxes the code it checks with `bwrap`, which needs Linux namespaces. ``
- **Sandbox:** after a host `lake build`, it reuses the host build, so the replayed log saw `HOME=/home/bruce` (ai-config lens finding 3b).

**Round 1: module replay plus axiom collection (chosen by the operator, 2026-12-06).**

| Probe (Mathlib-importing scratch project, oleans built by `lake build`)                                                                                                                                  | Command                      | rc  | Time |
| -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------- | --- | ---- |
| `theorem euclid_ge := @_root_.Nat.exists_infinite_primes` in module `Q.E`                                                                                                                                | `lake env leanchecker Q.E`   | 0   | 8 s  |
| ai-config's kernel bypass in `Q.Bad`: `set_option debug.skipKernelTC true in run_cmd ... addDecl (.thmDecl {name := `bad, type := False, value := True.intro})`, then `theorem oops : 1 = 2 := bad.elim` | `lake build Q.Bad`           | 0   |      |
| the same                                                                                                                                                                                                 | `lake env leanchecker Q.Bad` | 1   | 9 s  |

`leanchecker <Module>` on a module with no submodules replays only that module's own declarations through the kernel and trusts its imports' `.olean` files; on a name that prefixes other modules it replays all of them (external round 1, F1.1), which is why the gate uses an exact-module copy of its replay instead (§1.5). The bypass error read `... True` / `but it is expected to have type` / `False`. Mathlib's oleans are already trusted (they come from `lake exe cache get`, unsigned; `lean.md` "Where code runs").

`leanchecker` checks that each declaration type-checks; it does not judge axioms. ai-config measured that it accepts `decide +native`. So axioms need their own check.

**What each mechanism misses (from the round-1 lenses).**

- `example`s add no declaration to the environment, so neither replay nor axiom collection sees them. The goal-fit lens measured `example : 2^10 = 1024 := by native_decide` and `example : (1:Nat) = 2 := bad.elim` (with `axiom bad : False`) passing `lake build --wfail` and `lake check` with rc 0.
- An unused `axiom bad : False` is still caught by the collector, because the axiom is itself a constant of the module and `collectAxioms` of an axiom returns it (external round 1, F1.4: `unusedBad: axiom unusedBad not permitted`, rc 1).
- A `prelude` file can declare its own `False` and an `axiom propext : False`; a name-only allow-list then accepts it (ai-config finding 8).
- A module no glob selects is never built, so it is never replayed or collected (risk lens, `D2_noglob` rc 0 against `D_glob` rc 1).
- `exact?` and similar search tactics compile with rc 0 and yield a kernel-checked proof; they are hygiene, not trust base.

## Design

### 1. `scripts/check-proofs.sh <root> [<Lib>]`

The gate, as one script, so the Makefile, tests and a later harness run the same code. For the project at `<root>` (every library, or only `<Lib>`):

1. It runs the checker's structure stage (`check_project_readmes.py --root <root> --stage 1`, section 3) and stops on any finding. This puts the coverage rules (default targets, globs, orphan files) inside the gate rather than beside it.
2. It lists the libraries (`--list-libs`). With none, it prints `check-proofs: 0 libraries; nothing to check` and exits 0.
3. It needs `lake` and fails closed without it (`check-proofs: lake not found; install elan`). It builds the libraries itself, by the same rule as `make build`: `lake exe cache get` when the manifest has Mathlib (`check_project_readmes.py --manifest-has-mathlib`), then `lake build --wfail <Lib>...`, so it never reads a stale or missing `.olean` and never compiles Mathlib from source in a fresh worktree (external round 1, F1.3).
4. It lists every module of each library: `<Lib>` for `<srcDir>/<Lib>.lean` and `<Lib>.<A>.<B>` for each `<srcDir>/<Lib>/<A>/<B>.lean`, from `git ls-files`.
5. For each module it runs `scripts/CheckProofs.lean` twice, in two processes, because replaying and then re-importing a Mathlib module in one process either segfaults (after freeing the first import) or holds two Mathlib environments at about 16 GB (external round 2, F2.1): first `lake env lean --run scripts/CheckProofs.lean replay <Module>`, then `lake env lean --run scripts/CheckProofs.lean axioms <Module>`. It does not call the `leanchecker` binary: `leanchecker <Name>` replays every module whose name has `<Name>` as a prefix, in parallel (`LeanChecker.lean` `checkOlean`: `target.isPrefixOf m`), so `leanchecker <Lib>` crashed with rc 139 on a Mathlib root plus one submodule and replayed stale `.olean` files whose source was deleted (external round 1, F1.1 and F1.2). Any non-zero exit fails the gate and names the module and mode.
6. It sums the declaration counts the `axioms` runs print. A total of 0 fails the gate (`check-proofs: 0 declarations found in <Lib>; refusing to pass`); a single module with no declaration, such as a root made only of `import` lines (the Mathlib convention), does not (external round 2, F2.2).
7. Every `lake` call strips the four `GIT_*` variables. It prints one summary line on success: `check-proofs: <N> modules replayed, <D> declarations, axioms within {propext, Classical.choice, Quot.sound}`, with `<D>` the sum from step 6.

### 2. `scripts/CheckProofs.lean`

A Lean program run as `lean --run scripts/CheckProofs.lean <mode> <Module>`, one module per run.

- **`replay`** replays exactly that module: an exact-name copy of `replayFromImports` from the toolchain's `LeanChecker.lean` (read the module's `.olean`, import its imports, `env.toKernelEnv.replay` its constants), with no prefix lookup. It prints `replayed <Module>`; a kernel rejection exits 1 with the kernel's `(kernel) declaration type mismatch` (or other kernel) message.
- **`axioms`** imports the module with `importModules` at its default `loadExts := false`, so no package initializer runs and no `.olean` axiom metadata (`exportedAxiomsExt`) is loaded: axioms are derived by walking bodies (external round 2, F2.3). For **every** constant in the module's `constNames`, with no name skipped, it collects axioms with `Lean.CollectAxioms.collect` under one cache shared across the module's constants, so the import closure is walked once per run rather than once per constant. It fails if any axiom is outside the allow-list `propext`, `Classical.choice`, `Quot.sound`. It prints `declarations <Module> <count>` and does not refuse a count of 0; the script refuses a zero total.

Round 2 measured the collector on a `module` file whose private `decide +native` helper was used by a public instance and a mutual pair: `inst`, `ev`, `od` and `pubT` each reported `_private.Probe.X.0.lem._native.decide.ax_1_1` (rc 1). External round 2 measured `importModules`' default `level := .private`, so private constants are in `constNames`, and measured one `axioms`-mode constant on `import Mathlib` at 13.57 s with `loadExts := false`; the shared cache keeps a module with many constants near that figure, which V4 and V5 record.

- It prints each offending declaration and its extra axioms: `<decl>: axiom <name> not permitted`.
- It exits 1 on any offence. It does not refuse a module with zero declarations; the script refuses a zero total across the library (§1.6).
- It pins each allowed axiom to its defining module, read from the environment (`env.getModuleIdxFor?`), not just its name: `propext` must come from `Init.Core`, and `Quot.sound` and `Classical.choice` from `Init.Prelude` (Lean 4.36.0 source: `Init/Core.lean:1605`, `Init/Prelude.lean:543` and `:865`). An axiom with an allowed name from any other module is refused, so a `prelude` file's own `propext` fails. Stage 1 forbids a library named `Init`, `Std`, `Lean`, `Lake` or `Mathlib`, so no project module can take one of those module names.

### 3. Checker stage 1: three new rules

`scripts/check_project_readmes.py` stage 1 gains three rules, each failing closed with one line per finding. The existing rule that `defaultTargets` names exactly the declared libraries (`_target_findings`) stays and is now pinned by R6.

1. **Globs.** Every `[[lean_lib]]` declares `globs = ["<Lib>.*"]` exactly. Message: `lakefile.toml: library <Lib> must declare globs = ["<Lib>.*"]`.
2. **Orphan sources.** Every tracked `.lean` file outside `tests/fixtures/`, except `scripts/CheckProofs.lean`, is `<srcDir>/<Lib>.lean` or under `<srcDir>/<Lib>/` for some library. Message: `<path>: .lean file outside every library; it would never be compiled or checked`.
3. **Forbidden text.** No tracked `.lean` file covered by rule 2 contains, as a whole word:
   - trust base, because `example`s escape replay and axiom collection: `prelude`, and native evaluation in every spelling round 2 found passing all four layers in an `example`: `native_decide`, `+native`, `native :=`, `bv_decide`, `bv_check`;
   - kernel and native escapes, as defence in depth: `axiom` (a declared axiom is also caught by the collector), `skipKernelTC` (matching `debug.skipKernelTC` and `debug.«skipKernelTC»`), `implemented_by`, `extern`, and `unsafe` when the next word is `def`, `instance`, `abbrev`, `opaque` or `axiom` (Aesop's `unsafe` rule phase is ordinary proof syntax: 74 lines in the pinned Mathlib);
   - hygiene, per `lean.md` Proof craft: `exact?`, `apply?`, `simp?`, `simp_all?`, `rw?`, `aesop?`.

   A `?` token ends at its `?`. Matching covers comments too, because `axiom` and `prelude` do not need a declaration position to matter in a later edit; an author rewords such a comment. Message: `<path>:<line>: forbidden token <token>`.

### 4. `make check-proofs` and `make test`

`make check-proofs` runs `scripts/check-proofs.sh . $(LIB)`. `make test` runs it after `build`. With no library, `make test` pays nothing extra.

### 5. Pre-push

`scripts/pre_push_plan.py` gains a `check-proofs` action that runs `make check-proofs`. It fires on any `.lean` file, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `scripts/check-proofs.sh` or `scripts/CheckProofs.lean`. It runs after every `stage2` action and before `lint`, with the four `GIT_*` variables stripped. Like `stage2`, the pre-push action skips with a message when `lake` is absent (a machine without elan, such as the laptop or the Windows box), and CI enforces it; `make check-proofs` itself fails closed without `lake` (external round 1, F1.5).

### 6. CI

`scripts/templates/project.yml` runs `make check-proofs LIB=@LIB@` after `make build LIB=@LIB@`, so each project's job checks only its own library, and its `paths` include the gate's own files (`scripts/check-proofs.sh`, `scripts/CheckProofs.lean`, `tests/fixtures/integrity-probes/**`). The repo is public, so jobs run on GitHub's standard public-repo `ubuntu-latest` runner rather than the 2-vCPU private size (external round 1, F1.6; `gh repo view --json visibility` = `PUBLIC`). Whether the measured peaks (6.4 GB replay, 8.5 GB axioms) fit that runner is not shown by V2, whose probes are core-only; V4 and V5 measure them locally, and the first project's CI run confirms them.

### 7. Probe tests

`tests/fixtures/integrity-probes/` holds a core-only Lake project (`lakefile.toml` with one library `Probe`, `srcDir = "probe"` and `globs = ["Probe.*"]`, a committed `lake-manifest.json`, `lean-toolchain` equal to the root's) and one file set per case. `tests/test_check_proofs.py` copies the project into a temp dir per case, adds that case's files under `probe/`, runs `git init -q` and `git add -A` there (the module listing reads `git ls-files`), and runs `scripts/check-proofs.sh --no-stage1 <tempdir>`. `--no-stage1` skips step 1 only: a probe fixture is not a full project (no README, no workflow), and its forbidden tokens are the point of each case. Stage 1 is tested by the checker's own unit tests, and step 1's ordering by a test with a stubbed checker. A later harness must not pass `--no-stage1`; this is an instruction, not a check, and ADR-0004 records the accepted risk (external round 1, F1.7). Each rc-1 case asserts its own layer's text, so a case failing for another reason does not pass. The probes assert:

| Case             | Content                                                                             | Expect                                     |
| ---------------- | ----------------------------------------------------------------------------------- | ------------------------------------------ |
| `clean` | `theorem good : 1 + 1 = 2 := rfl` in `Probe/Sub.lean`, and a root `Probe.lean` holding only `import Probe.Sub` | rc 0, one `replayed Probe` and one `replayed Probe.Sub` line, summary line |
| `axiom_used`     | `axiom bad : False` + `theorem t : 1 = 2 := bad.elim`                               | rc 1, `t: axiom bad not permitted`         |
| `native`         | `theorem t : 2 + 2 = 4 := by native_decide`                                         | rc 1, the `_native` axiom named            |
| `sorry` | `theorem t : 1 = 2 := sorry` | rc 1, ``declaration uses `sorry` `` |
| `kernel_bypass` | ai-config's `addDecl` probe, no `sorry` | rc 1, `(kernel) declaration type mismatch` |
| `submodule`      | `axiom` use in `Probe/Sub.lean`, imported by no root                                | rc 1, names the submodule's theorem        |
| `empty`          | `Probe.lean` holding only a comment                                                 | rc 1, `0 declarations found`               |
| `import_only_root` | root `Probe.lean` holding only `import Probe.Sub`; `Probe/Sub.lean` holding `theorem good : 1 + 1 = 2 := rfl` | rc 0 |
| `prelude_shadow` | `prelude` + own `False` + `axiom propext : False` + `theorem rh : False := propext` | rc 1, `rh: axiom propext not permitted` |
| `module_private_axiom` | `module` file: `axiom bad : False` + non-public `theorem oops : 1 = 2 := bad.elim` + a trivial `public theorem ok` | rc 1, `axiom bad not permitted` |
| `module_private_native` | `module` file: non-public `theorem big : 2 ^ 20 = 1048576 := by decide +native` + a trivial `public theorem ok` | rc 1, a `_native` axiom named |

The stage-1 rules that the probes would trip (`axiom`, `native_decide`, `prelude`) are off for this fixture because it sits under `tests/fixtures/`; each case still fails on the replay or collector layer, which is what it pins. The checker rules get their own unit tests in `tests/test_check_project_readmes.py`: one passing and one failing case per rule, `@[aesop unsafe ...]` not tripping the `unsafe` rule, and a `tests/fixtures/` file holding a forbidden token that must not trip rule 3. Each case is core-only and takes seconds; the cases run in parallel.

### 8. ADR

ADR-0004 records the mechanism (module replay plus axiom collection), why `lake check` was rejected (cost, platform, sandbox reuse), and the trust model above.

## Requirements

- **R1.** `[PR1]` `scripts/check-proofs.sh [--no-stage1] <root> [<Lib>]` runs checker stage 1 on `<root>` first, unless `--no-stage1` is given, and exits non-zero on any stage-1 finding without running `lake`.
- **R2.** `[PR1]` With no declared library, `scripts/check-proofs.sh` prints `check-proofs: 0 libraries; nothing to check` and exits 0 without running `lake`.
- **R3.** `[PR1]` With at least one library and no `lake` on `PATH`, `scripts/check-proofs.sh` prints `check-proofs: lake not found; install elan` and exits 1.
- **R4.** `[PR1]` `scripts/check-proofs.sh` builds the libraries by the same rule as `make build` (`lake exe cache get` when the manifest has Mathlib, then `lake build --wfail`), then for every module of every selected library (the root module and every tracked `.lean` file under `<srcDir>/<Lib>/`), sequentially, runs `lake env lean --run scripts/CheckProofs.lean replay <Module>` and then `lake env lean --run scripts/CheckProofs.lean axioms <Module>` as two processes, with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` unset for every `lake` call; it never invokes the `leanchecker` binary; it exits 1 naming the module and mode if any run fails; and it sums the `axioms` runs' declaration counts and exits 1 with `check-proofs: 0 declarations found in <Lib>; refusing to pass` when the total is 0.
- **R5.** `[PR1]` `scripts/CheckProofs.lean replay <Module>` replays exactly `<Module>` (no prefix match) through the kernel, prints `replayed <Module>` and exits 1 on a kernel rejection. `scripts/CheckProofs.lean axioms <Module>` imports the module with `loadExts := false`, examines every constant in its `constNames`, skipping none (private and `_`-prefixed names included), with one collection cache shared across them, prints `declarations <Module> <count>` (exiting 0 on a count of 0), and exits 1 printing `<decl>: axiom <name> not permitted` for any constant that depends on an axiom other than `propext` from `Init.Core` or `Quot.sound` and `Classical.choice` from `Init.Prelude` (a same-named axiom from any other module is not permitted).
- **R6.** `[PR1]` Checker stage 1 fails when `defaultTargets` omits a declared library or names an undeclared one, fails on a library named `Init`, `Std`, `Lean`, `Lake` or `Mathlib` with `lakefile.toml: library name <Lib> is reserved`, and fails on a `[[lean_lib]]` whose `globs` is not exactly `["<Lib>.*"]`, with `lakefile.toml: library <Lib> must declare globs = ["<Lib>.*"]`.
- **R7.** `[PR1]` Checker stage 1 fails on a tracked `.lean` file outside `tests/fixtures/`, other than `scripts/CheckProofs.lean`, that is neither `<srcDir>/<Lib>.lean` nor under `<srcDir>/<Lib>/` for some library, with `<path>: .lean file outside every library; it would never be compiled or checked`.
- **R8.** `[PR1]` Checker stage 1 fails, with `<path>:<line>: forbidden token <token>`, on a library `.lean` file containing as a whole word `axiom`, `native_decide`, `+native`, `native :=`, `bv_decide`, `bv_check`, `prelude`, `skipKernelTC` (so `debug.«skipKernelTC»` matches too), `implemented_by`, `extern`, `exact?`, `apply?`, `simp?`, `simp_all?`, `rw?` or `aesop?`, or `unsafe` followed by `def`, `instance`, `abbrev`, `opaque` or `axiom`; it does not fail on `@[aesop unsafe 50%]`, `aesop (add unsafe foo)`, `external` or `axioms`, nor on any file under `tests/fixtures/`.
- **R9.** `[PR1]` `make check-proofs` runs `scripts/check-proofs.sh . $(LIB)`, and `make test` runs `check-proofs` after `build`.
- **R10.** `[PR1]` `scripts/pre_push_plan.py` emits a `check-proofs` action, after every `stage2` action and before `lint`, when the pushed paths include a `.lean` file, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `scripts/check-proofs.sh` or `scripts/CheckProofs.lean`; `scripts/pre-push` runs it as `make check-proofs` with the four `GIT_*` variables stripped; when `lake` is absent the pre-push action prints a skip message and exits 0, as `stage2` does.
- **R11.** `[PR1]` `scripts/templates/project.yml` runs `make check-proofs LIB=@LIB@` after `make build LIB=@LIB@`, and the renderer reports no drift.
- **R12.** `[PR1]` `tests/fixtures/integrity-probes/` holds a core-only Lake project with library `Probe`, `globs = ["Probe.*"]` and a committed `lake-manifest.json`, and `tests/test_check_proofs.py` runs `scripts/check-proofs.sh` on a temp copy per case and asserts: `clean` (a root module plus one submodule) rc 0 with exactly one `replayed Probe` and one `replayed Probe.Sub` line; `axiom_used` rc 1 with `axiom bad not permitted`; `native` rc 1 with a `_native` axiom named; `sorry` rc 1 with ``declaration uses `sorry` ``; `kernel_bypass` (the `addDecl` probe with no `sorry`) rc 1 with `(kernel) declaration type mismatch`; `submodule` rc 1 naming the submodule's theorem; `empty` rc 1 with `0 declarations found`; `import_only_root` (a root holding only `import Probe.Sub`, and a clean submodule) rc 0; `prelude_shadow` rc 1 with `rh: axiom propext not permitted`; `module_private_axiom` (a `module` file whose non-public theorem uses `axiom bad`, beside a trivial public theorem) rc 1 with `axiom bad not permitted`; `module_private_native` (a non-public `decide +native` theorem beside a trivial public theorem) rc 1 with a `_native` axiom named. The test copies each case into a temp dir, runs `git init` and `git add -A` there, and calls `scripts/check-proofs.sh --no-stage1 <tempdir>`.
- **R13.** `[PR1]` `docs/adr/0004-*.md` records module replay plus axiom collection as the integrity gate, why `lake check` was rejected (3253 s and 10.4 GB for `import Mathlib`; Linux only; reuses a host build), and the trust model; `docs/adr/README.md` indexes it.
- **R14.** `[PR1]` CLAUDE.md's Rigor rules, Quick Reference and Pre-push sections name `make check-proofs` and the three stage-1 rules; the proof-integrity half of the rule "no proof merges before it exists" is removed, and the statement-fidelity half (C part 2) stays.
- **V1.** On `claude`, `make test` passes on the branch and `tests/test_check_proofs.py` runs all 11 cases (none skipped).
- **V2.** On the PR, `scripts.yml` runs `tests/test_check_proofs.py` on `ubuntu-latest` with all 11 cases passing.
- **V3.** On the Studio in an interactive shell, `tests/test_check_proofs.py` runs all 11 cases and passes, showing the gate needs no Linux-only tool.
- **V4.** `scripts/check-proofs.sh --no-stage1` on a scratch copy of a one-module project whose module does `import Mathlib` exits 0 in under 60 s on `claude`, and the same copy with a private `decide +native` theorem added exits 1; record both times (predicted from round 2: about 5 s no-op build, 9 s and 6.4 GB per module, 6 s and 8.5 GB for the collector).
- **V5.** `scripts/check-proofs.sh --no-stage1` on a scratch copy of a two-module project (an import-only root plus one submodule importing Mathlib) exits 0 with no run above 9 GB peak RSS (`/usr/bin/time -v`), and exits 1 after a private kernel-bypass declaration is added to the submodule.
- **N1.** No `lake check`, `leanchecker` binary, bwrap or other sandbox in the gate; the worker harness owns sandboxing.
- **N2.** No worker loop, model call or harness code.
- **N3.** No `lake comparator`, challenge file or statement-fidelity check.
- **N4.** No test runs `lake` in the main checkout or writes under its `.lake`; probe tests run in temp copies (ai-config's pilots read that `.lake` read-only).

## Multi-Lens Review

### Round 1 (reviewed at `16fa998`, the `lake check` design)

Three lenses (goal-fit, ergonomics, risk) and ai-config's two-reviewer lens (risk; goal-fit and ergonomics). Their findings rewrote the design: the operator chose module replay plus axiom collection over `lake check` on 2026-12-06, after the measurements above.

| Finding | Source | Where it went |
| --- | --- | --- |
| `example`s and unused axioms escape `lake check`; ban `axiom`, `native_decide` | goal-fit 1 | Rule 3 trust-base tokens; R8 |
| Target tests must check the stub's argv, not only its rc | goal-fit 2 | Moot: probes now run the real script (R12) |
| Cost scales with the import closure: 3253 s for `import Mathlib` | ergonomics 1, ai-config 7 | Mechanism replaced; V4 budget |
| `unsafe` is Aesop syntax (74 Mathlib lines) | ergonomics 2 | `unsafe` only before a declaration keyword; R8 negatives |
| Unbuilt `.lake` reads as a proof failure | ergonomics 3 | The script builds first (R4) |
| Probes slow `test-python` | ergonomics 4 | Core-only probes now take seconds |
| The gate does not run its own coverage check | risk 1, ai-config 3a | Stage 1 runs inside the gate (R1) |
| Axiom output order varies; V3/V4 vacuous | risk 2-3 | Collector compares a set; V3/V4 rewritten |
| CI build forges the verdict | ai-config 1 | Trust model: authors trusted; hostile text goes through the harness sandbox |
| `skip_kernel` probe tested `sorry`, not replay | ai-config 2 | `kernel_bypass` uses the `addDecl` probe (R12) |
| `lake check` reuses a host build | ai-config 3b | `lake check` dropped |
| Token list is the wrong layer for build-time code | ai-config 4 | Rule 3 relabelled: trust base, defence in depth, hygiene |
| A PR can edit the gate | ai-config 5 | Trust model, ADR-0004 |
| Per-project CI checked every library | ai-config 6 | `LIB=` scoping (R11) |
| `prelude` shadows an allowed axiom | ai-config 8 | `prelude` token, collector resolves `Init` names, probe |
| CI bwrap | ai-config 9, risk assumption | Moot: no bwrap |
| `<srcDir>/<Lib>/` must exist for the glob; R2 non-Linux branch dead | ai-config 10 | Platform branch dropped; glob directory noted for the plan |

Disposition: operator, 2026-12-06: "Module replay + axiom collector". Round 2 re-reviews the whole rewritten body.

### Round 2 (reviewed at `7a03e80`)

Two lenses (risk; goal-fit and ergonomics), plus a module-origin question from ai-config answered at `7d47cef`.

| Finding | Source | Where it went |
| --- | --- | --- |
| The `isInternal` skip drops private and `_`-named theorems; a trivial public theorem then satisfies the zero guard | both lenses | No skip (§2, R5); `module_private_*` probes |
| `decide +native`, `native :=` and `bv_decide` pass all four layers in an `example` | risk 2, goal-fit 1 | Rule 3 tokens (R8) |
| The probe harness cannot run: the fixture fails stage 1, there is no git repo, and two cases assert only rc | risk 1 | `--no-stage1`, `git init`, per-layer text (§7, R12) |
| `debug.«skipKernelTC»` evades the token | risk 4 | Token is `skipKernelTC` |
| Two modules in one `leanchecker` call crash (rc 139) | goal-fit 2 | One module per call (R4) |
| Cost is about 5 + 9N + 6 s and 6.4-8.5 GB | goal-fit 2 | V4 records it |
| `collectAxioms` trusts `.olean` axiom metadata | risk assumption | Superseded by external round 2 F2.3: `loadExts := false`, axioms walked from bodies |
| Allowed names must be pinned to their module | ai-config | `Init.Core` / `Init.Prelude` (R5); reserved library names (R6) |

Stopping: round 2's one design finding was fixed by deleting a mechanism (the skip); the rest fixed the test apparatus. Further findings belong to Phase 2's first red test.

## External Review

### Round 1 (reviewed at `bf0c1a7`)

Report: [round1.md](2026-12-06-proof-integrity-gate-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | Confirmed in the 4.36.0 source: `checkOlean` matches `target.isPrefixOf m` and replays matches as parallel `IO.asTask`. The gate no longer calls `leanchecker`; `CheckProofs.lean` replays exactly one module per process (§1.5, §2, R4, R5, N1); `clean` probe asserts one `replayed` line per module (R12); V5 added. | accepted (R2) | |
| F1.2 | Fixed | Exact-module replay from the `git ls-files` list never reads an untracked stale `.olean` (§1.5). | accepted (R2) | |
| F1.3 | Fixed | The script builds by `make build`'s rule: `lake exe cache get` when the manifest has Mathlib, then `lake build --wfail` (§1.3, R4). | accepted (R2) | |
| F1.4 | Fixed | Measurements line corrected; `axiom` moved from trust base to defence in depth (§3). | accepted (R2) | |
| F1.5 | Fixed | Pre-push action skips without `lake` like `stage2`; `make check-proofs` fails closed; CI enforces (§5, R10). | accepted (R2) | |
| F1.6 | Measured | `gh repo view brujack/math-proofs --json visibility` returned `PUBLIC` (2026-12-06, `claude`), so jobs get the standard public-repo runner, not the 2-vCPU private size; V2 confirms the 6.4/8.5 GB peaks fit (§6). | accepted (R2) | accepted (operator, 2026-12-06) |
| F1.7 | Fixed | Accepted and recorded: ADR-0004 states `--no-stage1` is an instruction, not a check (§7). | accepted (R2) | |
| F1.8 | Rebutted | Recorded, not adopted: `lean4lean`, `nanoda_bin` and `leanchecker-paranoid` are alternative kernels, and swapping kernels is C part 2's `--paranoid` territory; an exact-name `replayFromImports` copy is about 20 lines with the default kernel the rest of the toolchain uses. | accepted (R2) | |

### Round 2 (reviewed at `2bea9b0`)

Report: [round2.md](2026-12-06-proof-integrity-gate-design.external-review/round2.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F2.1 | Fixed | Two processes per module, `replay` then `axioms` (§1.5, §2, R4, R5); V5 bounds peak RSS at 9 GB. The single-import alternative (replay, then walk the replayed constants in one process) is weighed and not chosen: unmeasured on Mathlib, and the two-process shape is the measured one. | unjudged | accepted (operator, 2026-12-06) |
| F2.2 | Fixed | The per-module run prints its count and accepts 0; the script refuses a zero total (§1.6, R4, R5); `import_only_root` probe expects rc 0 (R12). | unjudged | accepted (operator, 2026-12-06) |
| F2.3 | Fixed | Chose `loadExts := false`: no initializers run, axioms walked from bodies, with one cache per run so the closure is walked once per module (§2, R5); the metadata-trust sentence is deleted. | unjudged | accepted (operator, 2026-12-06) |
| F2.4 | Fixed | R12 and §7 assert ``declaration uses `sorry` `` with backticks. | unjudged | accepted (operator, 2026-12-06) |
| F2.5 | Fixed | §7 and R12 assert `(kernel) declaration type mismatch`; §1 step 6 rewritten; `clean` row is root plus submodule. | unjudged | accepted (operator, 2026-12-06) |
| F2.6 | Fixed | R4 says every tracked `.lean` file under `<srcDir>/<Lib>/`. | unjudged | accepted (operator, 2026-12-06) |

Stopped: reviewer recommended stopping in round 2

## Amendments

- adds R15 [PR1]: Checker stage 1 fails unless `lakefile.toml` has exactly one `[[require]]`, with `name = "mathlib"`, `scope = "leanprover-community"` and `rev` a 40-hex commit, printing `lakefile.toml: only the pinned mathlib requirement is allowed`, and fails on any `lake-manifest.json` package other than `mathlib` whose `inherited` is not `true`, printing `lake-manifest.json: package <name> is not inherited from mathlib`; unit tests cover a `path = "tests/fixtures/helper"` require, a second git require and a Mathlib fork URL, each failing. — ai-config round 2 F1: a kernel bypass in a required package passed every layer, because the gate replays only the selected libraries; operator 2026-12-06: Mathlib is the only requirement
- R8 -> `[PR1]` Checker stage 1 fails, with `<path>:<line>: forbidden token <token>`, on a library `.lean` file containing as a whole word `example`, `axiom`, `native_decide`, `+native`, `native :=`, `bv_decide`, `bv_check`, `prelude`, `skipKernelTC` (so `debug.«skipKernelTC»` matches too), `implemented_by`, `extern`, `exact?`, `apply?`, `simp?`, `simp_all?`, `rw?` or `aesop?`, or `unsafe` followed by `def`, `instance`, `abbrev`, `opaque` or `axiom`; it does not fail on `@[aesop unsafe 50%]`, `aesop (add unsafe foo)`, `external`, `examples` or `axioms`, nor on any file under `tests/fixtures/`. — ai-config round 2 F2: native evaluation has token-free spellings (`decide (config := ⟨false, true, true, false⟩)`, `{native:=true}`) and `example`s escape replay and axiom collection; operator 2026-12-06: ban `example`, sanity checks become named theorems
- adds R16 [PR1]: CLAUDE.md's Rigor rules and Definition of Done require sanity checks and hypothesis counterexamples as named `theorem`s, not `example`s, so the replay and the axiom check cover them, and say that `example` is a forbidden token in library files. — operator 2026-12-06, follows from the R8 amendment
- R5 -> `[PR1]` `scripts/CheckProofs.lean replay <Module>` replays exactly `<Module>` (no prefix match) through the kernel, prints `replayed <Module>` and exits 1 on a kernel rejection. `scripts/CheckProofs.lean axioms <Module>` imports the module with `loadExts := false`, examines every constant in its `constNames`, skipping none (private and `_`-prefixed names included), collecting axioms with a vendored copy of the toolchain's private `Lean.CollectAxioms.collect` (its exhaustive `ConstantInfo` match kept, so a new variant fails to compile) under one state shared across the module's constants, prints `declarations <Module> <count>` (exiting 0 on a count of 0), and exits 1 printing `<decl>: axiom <name> not permitted` for any constant that depends on an axiom other than `propext` from `Init.Core` or `Quot.sound` and `Classical.choice` from `Init.Prelude` (a same-named axiom from any other module is not permitted). — ai-config round 2 F4: `Lean.CollectAxioms.collect` is private in 4.36 and the public `collectAxioms` restarts its state per call
- R11 -> `[PR1]` `scripts/templates/project.yml` runs `make check-proofs LIB=@LIB@` after `make build LIB=@LIB@`, its `paths` include `scripts/check-proofs.sh`, `scripts/CheckProofs.lean` and `tests/fixtures/integrity-probes/**`, and the renderer reports no drift. — ai-config round 2 F5: a gate-only PR ran no project job
- adds N5: No auto-merge job, now or in C's later parts, merges a PR that touches `scripts/check-proofs.sh`, `scripts/CheckProofs.lean`, `scripts/check_project_readmes.py`, `scripts/templates/project.yml` or `tests/fixtures/integrity-probes/` without the operator's review. — ai-config round 2 F5: human review of gate files rests only on the manual-merge rule, which C is due to replace
- R12 reviewed: ai-config round 2 F3 (a stale sentence that refused zero declarations per module) fixed in the body; F6 (V2 does not show CI memory fits) moved to §6 text, with V4 and V5 as the local measurement
- R15 -> `[PR1]` Checker stage 1 fails unless `lakefile.toml` exists and has exactly one `[[require]]`, with exactly the keys `name = "mathlib"`, `scope = "leanprover-community"` and `rev` a 40-hex commit, printing `lakefile.toml: only the pinned mathlib requirement is allowed`; it fails unless the `lake-manifest.json` entry named `mathlib` has `type` `git`, `url` `https://github.com/leanprover-community/mathlib4`, `rev` and `inputRev` equal to the lakefile's `rev`, and `inherited` `false`, printing `lake-manifest.json: mathlib entry does not match the pinned requirement`; and it fails on any other manifest package whose `inherited` is not `true`, whose `type` is not `git`, or whose `url` does not start with `https://github.com/leanprover-community/` or `https://github.com/leanprover/`, printing `lake-manifest.json: package <name> is not inherited from mathlib`; unit tests cover a missing `lakefile.toml`, a `path = "tests/fixtures/helper"` require, a second git require, a Mathlib fork URL in the lakefile and in the manifest, a manifest rev differing from the lakefile, an inherited `path` entry and an inherited package from another host, each failing. — Phase 2 Task 1 review: Lake fetches what `lake-manifest.json` names (`Lake/Load/Materialize.lean` `PackageEntry.materialize`), so a lakefile pin alone did not stop a fork or path dependency, and a missing lakefile skipped the rule; whether each inherited package's rev matches Mathlib's own manifest needs `.lake/packages` and is recorded as accepted risk in ADR-0004
- R15 -> `[PR1]` Checker stage 1 fails unless `lakefile.toml` exists and has exactly one `[[require]]`, with exactly the keys `name = "mathlib"`, `scope = "leanprover-community"` and `rev` a 40-hex commit, printing `lakefile.toml: only the pinned mathlib requirement is allowed`. It fails unless `lake-manifest.json` exists with exactly the top-level keys `fixedToolchain`, `lakeDir`, `name`, `packages`, `packagesDir` and `version`, `lakeDir` `.lake` and `packagesDir` `.lake/packages`, printing `lake-manifest.json: top-level fields do not match the expected layout`. Every package entry must have exactly the keys `name`, `type`, `url`, `rev`, `inputRev`, `scope`, `subDir`, `manifestFile`, `inherited` and `configFile`, `type` `git`, `subDir` null, `manifestFile` `lake-manifest.json`, `configFile` `lakefile.lean` or `lakefile.toml`, and a `url` that parses (`urllib.parse`) to scheme `https`, host `github.com` and a path `/<owner>/<repo>` with owner `leanprover-community` or `leanprover` and a repo segment matching `[A-Za-z0-9_-][A-Za-z0-9_.-]*`. Exactly one entry is named `mathlib`; it must also have `url` `https://github.com/leanprover-community/mathlib4`, `rev` and `inputRev` equal to the lakefile's `rev`, and `inherited` `false`, else `lake-manifest.json: mathlib entry does not match the pinned requirement`. Every other entry must also have `inherited` `true`, else `lake-manifest.json: package <name> is not inherited from mathlib`, which is also the message for any other entry-level failure. Unit tests cover, each failing: a missing `lakefile.toml`; a missing `lake-manifest.json`; a `path = "tests/fixtures/helper"` require; a second git require; a Mathlib fork URL in the lakefile and in the manifest; a manifest rev differing from the lakefile; two `mathlib` entries; an inherited `type = "path"` entry with an otherwise valid URL; an inherited package from another host; a `..` segment in a URL; a non-null `subDir`; a `configFile` outside the two names; an extra entry key; and a `packagesDir` other than `.lake/packages`. — Phase 2 Task 1 re-review: `startswith` admitted `https://github.com/leanprover/../octocat/...` (measured with `git ls-remote`), Lake reads `subDir` and `configFile` from the entry (`Materialize.lean` 150-154, 279), and a missing manifest was exempt; an allow-list fails closed when a future Lake adds a field
- R8 -> `[PR1]` Checker stage 1 fails, with `<path>:<line>: forbidden token <token>`, on a library `.lean` file (never one under `tests/fixtures/`, which is excluded explicitly) whose code, after `--` line comments, nested `/- -/` block and doc comments, string literals (including raw strings) and character literals are blanked with line breaks kept, contains: as a whole word `example`, `axiom`, `native_decide`, `bv_decide`, `bv_check`, `prelude`, `skipKernelTC` (so `debug.«skipKernelTC»` matches too), `implemented_by`, `extern`, `exact?`, `apply?`, `simp?`, `simp_all?`, `rw?` or `aesop?`; `+native` with any whitespace after the `+`; `native` followed by optional whitespace and `:=`; or `unsafe` anywhere except directly after `aesop` or `add` and whitespace. It does not fail on `@[aesop unsafe 50%]`, `aesop (add unsafe foo)`, `external`, `examples`, `axioms`, or any forbidden word inside a comment or string. Tests cover `native:=true`, `native` then a newline then `:=`, `unsafe partial def`, `unsafe /- c -/ def`, `unsafe inductive`, term-level `unsafe g`, `for example` in a docstring, `axiom` in a string literal, a nested block comment, and correct line numbers after stripping. — Phase 2 Task 2 reviews: `native[ \t]+:=` missed `native:=`; the declaration-keyword list missed `unsafe partial def` and comment-separated forms; scanning comments failed 663 Mathlib docstrings on "for example"; operator 2026-12-06: skip comments and strings, since uncommenting is itself a scanned edit
- R8 -> `[PR1]` Checker stage 1 fails, with `<path>:<line>: forbidden token <token>`, on a library `.lean` file (never one under `tests/fixtures/`, which is excluded explicitly) whose code, after `--` line comments, nested `/- -/` block and doc comments, string literals (including raw strings) and character literals are blanked with line breaks kept, contains: as a whole word `example`, `axiom`, `native_decide`, `bv_decide`, `bv_check`, `prelude`, `skipKernelTC` (so `debug.«skipKernelTC»` matches too), `implemented_by`, `extern`, `exact?`, `apply?`, `simp?`, `simp_all?`, `rw?` or `aesop?`; `+native` with any whitespace after the `+`; `native` followed by optional whitespace and `:=`; or `unsafe` anywhere except as the rule phase in Aesop syntax, that is directly after `[aesop` or `(add` plus whitespace. The blanking fails closed: a `«…»` identifier is kept as code and opens no comment or string, and every balanced `{…}` inside a string literal is scanned as code (recursively), so a forbidden token in an interpolation hole is reported. It does not fail on `@[aesop unsafe 50%]`, `aesop (add unsafe foo)`, `external`, `examples`, `axioms`, or a forbidden word inside a comment or outside any `{…}` of a string. Tests cover `native:=true`, `native` then a newline then `:=`, `unsafe partial def`, `unsafe /- c -/ def`, `unsafe inductive`, term-level `unsafe g`, `Nat.add` followed by `unsafe def`, `def «/-»`, `def «q"»` and `theorem «t--»` each followed by a forbidden token, `native_decide` inside an `s!"{…}"` hole, `for example` in a docstring, `axiom` in a string literal, a nested block comment, and correct line numbers after stripping. — Phase 2 Task 2 re-review: `«…»` identifiers containing `/-`, `"` or `--` desynced the stripper and hid a trust-base bypass (Lean 4.36.0 accepted each with rc 0); interpolation holes were blanked although Lean elaborates them; `Nat.add` satisfied the Aesop exception
- R8 -> `[PR1]` Checker stage 1 fails, with `<path>:<line>: forbidden token <token>`, on a library `.lean` file (never one under `tests/fixtures/`, which is excluded explicitly) whose raw text, with nothing blanked and comments included, contains as a whole word `native_decide`, `bv_decide`, `bv_check`, `skipKernelTC` (so `debug.«skipKernelTC»` matches too), `implemented_by`, `extern`, `exact?`, `apply?`, `simp?`, `simp_all?`, `rw?` or `aesop?`; `+native` with any whitespace after the `+`; or `native` followed by optional whitespace and `:=`. It does not fail on `external` or on a file under `tests/fixtures/`. This scan is a pre-filter that can only over-report; `example`, `axiom`, `unsafe` and `prelude` are refused by R17. — Phase 2 Task 2: three review rounds found 2, 3 and 4 bypasses of a comment-and-string blanking lexer, each confirmed against Lean 4.36.0 (in-file `macro` with `noWs` makes Lean's lexical grammar file-dependent), so no context-free lexer is exact; operator 2026-12-06: enforce the ban with Lean's own parser
- adds R17 [PR1]: `scripts/CheckProofs.lean syntax <Module>` parses `<Module>`'s source with Lean's own frontend after importing its imports, so syntax the file itself defines is honoured, and exits 1 printing `<path>:<line>: forbidden command <what>` for an `example` command, an `axiom` declaration, any declaration with the `unsafe` modifier, a `prelude` header, and any `set_option` naming `debug.skipKernelTC`; a comment, string or docstring containing those words is not a finding; it exits 1 on a parse error. — operator 2026-12-06: the `example` ban moves from a text lexer to Lean's parser
- R4 -> `scripts/check-proofs.sh` builds the libraries by the same rule as `make build` (`lake exe cache get` when the manifest has Mathlib, then `lake build --wfail`), then for every module of every selected library (the root module and every tracked `.lean` file under `<srcDir>/<Lib>/`), sequentially, runs `lake env lean --run scripts/CheckProofs.lean replay <Module>` and then `lake env lean --run scripts/CheckProofs.lean axioms <Module>`, then `lake env lean --run scripts/CheckProofs.lean syntax <Module>` as three processes, with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` unset for every `lake` call; it never invokes the `leanchecker` binary; it exits 1 naming the module and mode if any run fails; and it sums the `axioms` runs' declaration counts and exits 1 with `check-proofs: 0 declarations found in <Lib>; refusing to pass` when the total is 0. — R17 adds a third per-module run
- R12 -> `[PR1]` `tests/fixtures/integrity-probes/` holds a core-only Lake project with library `Probe`, `globs = ["Probe.*"]` and a committed `lake-manifest.json`, and `tests/test_check_proofs.py` runs `scripts/check-proofs.sh` on a temp copy per case and asserts: `clean` (a root module plus one submodule) rc 0 with exactly one `replayed Probe` and one `replayed Probe.Sub` line; `axiom_used` rc 1 with `axiom bad not permitted`; `native` rc 1 with a `_native` axiom named; `sorry` rc 1 with ``declaration uses `sorry` ``; `kernel_bypass` (the `addDecl` probe with no `sorry`) rc 1 with `(kernel) declaration type mismatch`; `submodule` rc 1 naming the submodule's theorem; `empty` rc 1 with `0 declarations found`; `import_only_root` (a root holding only `import Probe.Sub`, and a clean submodule) rc 0; `prelude_shadow` rc 1 with `rh: axiom propext not permitted`; `module_private_axiom` (a `module` file whose non-public theorem uses `axiom bad`, beside a trivial public theorem) rc 1 with `axiom bad not permitted`; `module_private_native` (a non-public `decide +native` theorem beside a trivial public theorem) rc 1 with a `_native` axiom named. The test copies each case into a temp dir, runs `git init` and `git add -A` there, and calls `scripts/check-proofs.sh --no-stage1 <tempdir>`; `example_cmd` (a module holding `example : 1 = 1 := rfl` beside a trivial theorem), `unsafe_decl` (`unsafe def f : Nat := 1`), and `local_syntax` (a module whose own `macro` lets a char literal follow an identifier with no space, then an `example`) each rc 1 with the syntax mode's `forbidden command` line. — probes for R17
- R17 -> `[PR1]` `scripts/CheckProofs.lean syntax <Module> [<option>=<value> ...]` parses and elaborates `<Module>`'s source with Lean's own frontend after importing its imports (with initializer execution enabled, so imported syntax loads), applying the given options (the wrapper passes the lakefile's `[leanOptions]`), and exits 1 printing `<path>:<line>: forbidden command <what>` for an `example` command, an `axiom` declaration, an `unsafe` declaration modifier or `unsafe` term, a `prelude` header, and any `set_option` naming `debug.skipKernelTC`; a finding without a source position is still reported (line 0); a comment, string, docstring or Aesop rule phase (`@[aesop unsafe ...]`, `(add unsafe ...)`) is not a finding; it exits 1 on a parse or elaboration error. The syntax mode is a lint over parsed source and literal quotations for honest authors: commands generated from strings at elaboration time (`run_cmd elabCommand ...`) or a `#eval` that exits the process can evade it, which is accepted under the trust model because a hidden `example` adds nothing to the environment and `replay` and `axioms`, which run no project code (`loadExts := false`, no initializers), carry the integrity guarantee. — Phase 2 Task 3 review: the atom match refused Aesop syntax, `leanOptions` were ignored (a false refusal on `autoImplicit`-dependent files), and meta-code generated commands evade any syntactic walk while no such escape weakens a merged theorem

