# Proof-integrity gate (sub-project C, part 1)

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

`leanchecker <Module>` replays only that module's own declarations through the kernel and trusts its imports' `.olean` files. The bypass error read `... True` / `but it is expected to have type` / `False`. Mathlib's oleans are already trusted (they come from `lake exe cache get`, unsigned; `lean.md` "Where code runs").

`leanchecker` checks that each declaration type-checks; it does not judge axioms. ai-config measured that it accepts `decide +native`. So axioms need their own check.

**What each mechanism misses (from the round-1 lenses).**

- `example`s add no declaration to the environment, so neither replay nor axiom collection sees them. The goal-fit lens measured `example : 2^10 = 1024 := by native_decide` and `example : (1:Nat) = 2 := bad.elim` (with `axiom bad : False`) passing `lake build --wfail` and `lake check` with rc 0.
- An unused `axiom bad : False` adds no axiom to any theorem.
- A `prelude` file can declare its own `False` and an `axiom propext : False`; a name-only allow-list then accepts it (ai-config finding 8).
- A module no glob selects is never built, so it is never replayed or collected (risk lens, `D2_noglob` rc 0 against `D_glob` rc 1).
- `exact?` and similar search tactics compile with rc 0 and yield a kernel-checked proof; they are hygiene, not trust base.

## Design

### 1. `scripts/check-proofs.sh <root> [<Lib>]`

The gate, as one script, so the Makefile, tests and a later harness run the same code. For the project at `<root>` (every library, or only `<Lib>`):

1. It runs the checker's structure stage (`check_project_readmes.py --root <root> --stage 1`, section 3) and stops on any finding. This puts the coverage rules (default targets, globs, orphan files) inside the gate rather than beside it.
2. It lists the libraries (`--list-libs`). With none, it prints `check-proofs: 0 libraries; nothing to check` and exits 0.
3. It needs `lake` and fails closed without it (`check-proofs: lake not found; install elan`). It needs the libraries built: it runs `lake build --wfail <Lib>...` itself, so it never reads a stale or missing `.olean`.
4. It lists every module of each library: `<Lib>` for `<srcDir>/<Lib>.lean` and `<Lib>.<A>.<B>` for each `<srcDir>/<Lib>/<A>/<B>.lean`, from `git ls-files`.
5. For each module it runs `lake env leanchecker <Module>`. Any non-zero exit fails the gate and names the module.
6. It runs `lake env lean --run scripts/CheckAxioms.lean <Module>...` (section 2). Any non-zero exit fails the gate.
7. Every `lake` call strips the four `GIT_*` variables. It prints one summary line on success: `check-proofs: <N> modules replayed, <D> declarations, axioms within {propext, Classical.choice, Quot.sound}`.

### 2. `scripts/CheckAxioms.lean`

A Lean program run with `lean --run`. It imports the given modules and, for every constant whose defining module is one of them (skipping compiler-generated names that `Lean.Name.isInternal` flags, but not auxiliary theorems such as `_native` axioms' users), it collects axioms with `Lean.collectAxioms` and fails if any axiom is outside the allow-list `propext`, `Classical.choice`, `Quot.sound`.

- It prints each offending declaration and its extra axioms: `<decl>: axiom <name> not permitted`.
- It exits 1 on any offence, and 1 when the modules define zero declarations, so an empty run never reads as clean: `check-proofs: 0 declarations found in <modules>; refusing to pass`.
- It pins each allowed axiom to its defining module, read from the environment (`env.getModuleIdxFor?`), not just its name: `propext` must come from `Init.Core`, and `Quot.sound` and `Classical.choice` from `Init.Prelude` (Lean 4.36.0 source: `Init/Core.lean:1605`, `Init/Prelude.lean:543` and `:865`). An axiom with an allowed name from any other module is refused, so a `prelude` file's own `propext` fails. Stage 1 forbids a library named `Init`, `Std`, `Lean`, `Lake` or `Mathlib`, so no project module can take one of those module names.

### 3. Checker stage 1: three new rules

`scripts/check_project_readmes.py` stage 1 gains three rules, each failing closed with one line per finding. The existing rule that `defaultTargets` names exactly the declared libraries (`_target_findings`) stays and is now pinned by R6.

1. **Globs.** Every `[[lean_lib]]` declares `globs = ["<Lib>.*"]` exactly. Message: `lakefile.toml: library <Lib> must declare globs = ["<Lib>.*"]`.
2. **Orphan sources.** Every tracked `.lean` file outside `tests/fixtures/`, except `scripts/CheckAxioms.lean`, is `<srcDir>/<Lib>.lean` or under `<srcDir>/<Lib>/` for some library. Message: `<path>: .lean file outside every library; it would never be compiled or checked`.
3. **Forbidden text.** No tracked `.lean` file covered by rule 2 contains, as a whole word:
   - trust base, because `example`s and unused declarations escape replay and axiom collection: `axiom`, `native_decide`, `prelude`;
   - kernel and native escapes, as defence in depth: `debug.skipKernelTC`, `implemented_by`, `extern`, and `unsafe` when the next word is `def`, `instance`, `abbrev`, `opaque` or `axiom` (Aesop's `unsafe` rule phase is ordinary proof syntax: 74 lines in the pinned Mathlib);
   - hygiene, per `lean.md` Proof craft: `exact?`, `apply?`, `simp?`, `simp_all?`, `rw?`, `aesop?`.

   A `?` token ends at its `?`. Matching covers comments too, because `axiom` and `prelude` do not need a declaration position to matter in a later edit; an author rewords such a comment. Message: `<path>:<line>: forbidden token <token>`.

### 4. `make check-proofs` and `make test`

`make check-proofs` runs `scripts/check-proofs.sh . $(LIB)`. `make test` runs it after `build`. With no library, `make test` pays nothing extra.

### 5. Pre-push

`scripts/pre_push_plan.py` gains a `check-proofs` action that runs `make check-proofs`. It fires on any `.lean` file, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `scripts/check-proofs.sh` or `scripts/CheckAxioms.lean`. It runs after every `stage2` action and before `lint`, with the four `GIT_*` variables stripped.

### 6. CI

`scripts/templates/project.yml` runs `make check-proofs LIB=@LIB@` after `make build LIB=@LIB@`, so each project's job checks only its own library. The probe tests (section 7) run in `scripts.yml` with the rest of `make test-python`.

### 7. Probe tests

`tests/fixtures/integrity-probes/` holds a core-only Lake project (`lakefile.toml` with one library `Probe` and `globs = ["Probe.*"]`, a committed `lake-manifest.json`, `lean-toolchain` equal to the root's) and one source file per case. `tests/test_check_proofs.py` copies the project into a temp dir per case, adds that case's files, runs `scripts/check-proofs.sh <tempdir>`, and asserts:

| Case             | Content                                                                             | Expect                                     |
| ---------------- | ----------------------------------------------------------------------------------- | ------------------------------------------ |
| `clean`          | `theorem good : 1 + 1 = 2 := rfl` in `Probe.lean`                                   | rc 0, summary line                         |
| `axiom_used`     | `axiom bad : False` + `theorem t : 1 = 2 := bad.elim`                               | rc 1, `t: axiom bad not permitted`         |
| `native`         | `theorem t : 2 + 2 = 4 := by native_decide`                                         | rc 1, the `_native` axiom named            |
| `sorry`          | `theorem t : 1 = 2 := sorry`                                                        | rc 1 (`lake build --wfail`)                |
| `kernel_bypass`  | ai-config's `addDecl` probe, no `sorry`                                             | rc 1, the `leanchecker` type-mismatch text |
| `submodule`      | `axiom` use in `Probe/Sub.lean`, imported by no root                                | rc 1, names the submodule's theorem        |
| `empty`          | `Probe.lean` holding only a comment                                                 | rc 1, `0 declarations found`               |
| `prelude_shadow` | `prelude` + own `False` + `axiom propext : False` + `theorem rh : False := propext` | rc 1                                       |

The stage-1 rules that the probes would trip (`axiom`, `native_decide`, `prelude`) are off for this fixture because it sits under `tests/fixtures/`; each case still fails on the replay or collector layer, which is what it pins. The checker rules get their own unit tests in `tests/test_check_project_readmes.py`: one passing and one failing case per rule, `@[aesop unsafe ...]` not tripping the `unsafe` rule, and a `tests/fixtures/` file holding a forbidden token that must not trip rule 3. Each case is core-only and takes seconds; the cases run in parallel.

### 8. ADR

ADR-0004 records the mechanism (module replay plus axiom collection), why `lake check` was rejected (cost, platform, sandbox reuse), and the trust model above.

## Requirements

- **R1.** `[PR1]` `scripts/check-proofs.sh <root> [<Lib>]` runs checker stage 1 on `<root>` first and exits non-zero on any stage-1 finding without running `lake`.
- **R2.** `[PR1]` With no declared library, `scripts/check-proofs.sh` prints `check-proofs: 0 libraries; nothing to check` and exits 0 without running `lake`.
- **R3.** `[PR1]` With at least one library and no `lake` on `PATH`, `scripts/check-proofs.sh` prints `check-proofs: lake not found; install elan` and exits 1.
- **R4.** `[PR1]` `scripts/check-proofs.sh` runs `lake build --wfail` on the libraries, then `lake env leanchecker <Module>` for every module of every selected library (the root module and every tracked file under `<srcDir>/<Lib>/`), then `lake env lean --run scripts/CheckAxioms.lean` over those modules, with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` unset for every `lake` call, and exits 1 naming the module if any step fails.
- **R5.** `[PR1]` `scripts/CheckAxioms.lean` exits 1 and prints `<decl>: axiom <name> not permitted` for any declaration of the given modules that depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound` whose defining module is `Init.Core` for `propext` and `Init.Prelude` for `Quot.sound` and `Classical.choice` (a same-named axiom from any other module is not permitted); it exits 1 with `check-proofs: 0 declarations found in <modules>; refusing to pass` when the modules define no declaration.
- **R6.** `[PR1]` Checker stage 1 fails when `defaultTargets` omits a declared library or names an undeclared one, fails on a library named `Init`, `Std`, `Lean`, `Lake` or `Mathlib` with `lakefile.toml: library name <Lib> is reserved`, and fails on a `[[lean_lib]]` whose `globs` is not exactly `["<Lib>.*"]`, with `lakefile.toml: library <Lib> must declare globs = ["<Lib>.*"]`.
- **R7.** `[PR1]` Checker stage 1 fails on a tracked `.lean` file outside `tests/fixtures/`, other than `scripts/CheckAxioms.lean`, that is neither `<srcDir>/<Lib>.lean` nor under `<srcDir>/<Lib>/` for some library, with `<path>: .lean file outside every library; it would never be compiled or checked`.
- **R8.** `[PR1]` Checker stage 1 fails, with `<path>:<line>: forbidden token <token>`, on a library `.lean` file containing as a whole word `axiom`, `native_decide`, `prelude`, `debug.skipKernelTC`, `implemented_by`, `extern`, `exact?`, `apply?`, `simp?`, `simp_all?`, `rw?` or `aesop?`, or `unsafe` followed by `def`, `instance`, `abbrev`, `opaque` or `axiom`; it does not fail on `@[aesop unsafe 50%]`, `aesop (add unsafe foo)`, `external` or `axioms`, nor on any file under `tests/fixtures/`.
- **R9.** `[PR1]` `make check-proofs` runs `scripts/check-proofs.sh . $(LIB)`, and `make test` runs `check-proofs` after `build`.
- **R10.** `[PR1]` `scripts/pre_push_plan.py` emits a `check-proofs` action, after every `stage2` action and before `lint`, when the pushed paths include a `.lean` file, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `scripts/check-proofs.sh` or `scripts/CheckAxioms.lean`; `scripts/pre-push` runs it as `make check-proofs` with the four `GIT_*` variables stripped.
- **R11.** `[PR1]` `scripts/templates/project.yml` runs `make check-proofs LIB=@LIB@` after `make build LIB=@LIB@`, and the renderer reports no drift.
- **R12.** `[PR1]` `tests/fixtures/integrity-probes/` holds a core-only Lake project with library `Probe`, `globs = ["Probe.*"]` and a committed `lake-manifest.json`, and `tests/test_check_proofs.py` runs `scripts/check-proofs.sh` on a temp copy per case and asserts: `clean` rc 0; `axiom_used` rc 1 with `axiom bad not permitted`; `native` rc 1 with a `_native` axiom named; `sorry` rc 1; `kernel_bypass` (the `addDecl` probe with no `sorry`) rc 1 with `leanchecker`'s type-mismatch output; `submodule` rc 1 naming the submodule's theorem; `empty` rc 1 with `0 declarations found`; `prelude_shadow` rc 1.
- **R13.** `[PR1]` `docs/adr/0004-*.md` records module replay plus axiom collection as the integrity gate, why `lake check` was rejected (3253 s and 10.4 GB for `import Mathlib`; Linux only; reuses a host build), and the trust model; `docs/adr/README.md` indexes it.
- **R14.** `[PR1]` CLAUDE.md's Rigor rules, Quick Reference and Pre-push sections name `make check-proofs` and the three stage-1 rules; the proof-integrity half of the rule "no proof merges before it exists" is removed, and the statement-fidelity half (C part 2) stays.
- **V1.** On `claude`, `make test` passes on the branch and `tests/test_check_proofs.py` runs all 8 cases (none skipped).
- **V2.** On the PR, `scripts.yml` runs `tests/test_check_proofs.py` on `ubuntu-latest` with all 8 cases passing.
- **V3.** On the Studio in an interactive shell, `tests/test_check_proofs.py` runs all 8 cases and passes, showing the gate needs no Linux-only tool.
- **V4.** `scripts/check-proofs.sh` on a scratch copy of a project whose module does `import Mathlib` finishes in under 60 s on `claude`; record the time.
- **N1.** No `lake check`, bwrap or other sandbox in the gate; the worker harness owns sandboxing.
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
