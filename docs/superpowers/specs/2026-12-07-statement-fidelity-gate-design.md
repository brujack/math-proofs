# Statement-fidelity gate (sub-project C, part 2)

## Problem

The kernel checks a proof against its statement, never the statement against what was meant. C1 (`make check-proofs`, ADR-0004) guarantees that every merged module replays through the kernel and uses only `propext`, `Classical.choice` and `Quot.sound`; it says nothing about whether the theorem proved is the one intended. A proof of a weakened statement (an extra hypothesis, a narrower type, a redefined operator) passes C1. CLAUDE.md therefore keeps a merge block: "No proof merges before the statement-fidelity gate (C part 2, Backlog P1) exists."

Two sources of proofs make this concrete:

- A human author can state a headline loosely and prove that.
- The local lean_worker (ai-config Phase A, 2026-12-07: `low16k` closed 28 of 57 held-out Mathlib goals) fills in proofs for statements it is given. A worker that may also edit the statement can make any goal "close".

This gate closes the second source and the drift half of the first: under a fixed toolchain and Mathlib pin, once the operator has reviewed a statement, no later PR can change it without changing a reviewed file. A toolchain or Mathlib bump can change what a Mathlib constant means on both sides at once, so `lake-manifest.json` and `lean-toolchain` are reviewed files too (N5). The gate does not judge whether the reviewed statement is the one meant; a loose challenge the operator approves passes. That stays the operator's review, aided by the Mathlib converse (decision 4) where Mathlib has the result.

Backlog P1 has two rows this spec closes: "statement-fidelity gate" and "statement-equivalence rule (C)". The second records that a proved iff with Mathlib's statement is vacuous for a closed headline (`(∀ n : ℕ, ∃ p, n < p ∧ p.Prime) ↔ (1 + 1 = 2)` compiles), and leaves an operator decision open: does a specialisation of a Mathlib lemma count?

## Decisions (operator, 2026-12-07)

1. **Core mechanism: an operator-reviewed challenge plus `lake comparator`.** Each project's headline statement lives in a challenge module, proved by `sorry`. `lake comparator` establishes that each theorem named in `theorem_names` has exactly the challenge's statement in the solution, uses only the three permitted axioms, and is accepted by the kernel. It compares every constant the statement depends on structurally, transitively and without being listed, down to auxiliary proof terms: a definition is refused when its elaborated term differs, even if its source text is identical (an extra `@[simp]` lemma in scope changed `z._proof_1`). A name in `definition_names` is instead a hole the solution may fill with any body.
2. **Sign-off is the operator's review of the PR that adds or changes a challenge.** There is no hash manifest or signed commit. Challenge files, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and the files the gate runs through (N5) join the paths no auto-merge job may merge without the operator's review (C1's N5).
3. **Layout: one challenge library per project**, `<project>/challenge/<Lib>Challenge.lean`, declared as its own `[[lean_lib]]` outside `defaultTargets`.
4. **The Mathlib rule becomes a review aid.** Where Mathlib has the result, the challenge carries a named converse theorem (`type_of%`) and its docstring names the Mathlib lemma. A specialisation counts only with the operator's review of the converse's prefix. It is evidence for the sign-off, not the gate.
5. **No bespoke definitions in a challenge, for now (operator, 2026-12-08).** A challenge states its theorems over core and Mathlib vocabulary only. Comparator compares a bespoke definition down to its proof terms, so a faithful copy in the project is refused whenever its ambient (imports, simp set) differs; that false-refusal class is not worth carrying in C2. A shared challenge-owned definitions module is the Backlog follow-up. A Lean check enforces it (R17): every constant the challenge module declares, apart from compiler-generated names, must be a public theorem, so a `def`, an `instance`, `notation` or a `macro` (each of which declares a constant) is refused, whatever its source form. Text rules were rejected for this: three Step 8 rounds bypassed line-level readers with `lemma`, `open … in theorem`, a name on the next line, a `namespace` and `private`.
6. **Trust model: authors are trusted, as in ADR-0004 (operator, 2026-12-08).** Build-time code in a solution (`#eval`, `run_cmd`, an initializer) runs unsandboxed in `make build` and can forge a build artifact comparator reads; round 3 forged `<Lib>Challenge.olean` and comparator passed a weakened headline with no tracked file changed. The gate is not a defence against a hostile author; the worker harness owns sandboxing. One cheap guard stays: `scripts/fidelity.sh` deletes the challenge library's build artifacts immediately before comparator, so comparator rebuilds the challenge from the reviewed source inside `bwrap`. Tampering with shared Mathlib `.olean` files is an accepted risk (ADR-0005).

Companion obligations (sanity theorems, a counterexample per hypothesis) stay a reviewer rule: they are named theorems in the project library, covered by C1's replay and axiom checks, and nothing checks that they exist.

## Measurements (2026-12-07, `claude`, Lake 5.0.0, Lean 4.36.0)

| What                                 | Command                                                                                                                                                                    | Population                                                                                                        | Result                                                                            |
| ------------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------- |
| comparator ships with the pin        | `lake +leanprover/lean4:v4.36.0 comparator --help`                                                                                                                         | the pinned toolchain                                                                                              | present; needs `bwrap`, a `lake-manifest.json`, a JSON config                     |
| `bwrap` usable unprivileged          | `bwrap --ro-bind / / --unshare-user --unshare-net true`                                                                                                                    | `claude` only (Ubuntu 26.04, `kernel.apparmor_restrict_unprivileged_userns = 1`, profile `bwrap-userns-restrict`) | rc 0; bubblewrap 0.11.1                                                           |
| faithful core-only solution          | `lake comparator` on a scratch project, `add_comm'` in both modules                                                                                                        | one scratch project, core only                                                                                    | rc 0, `Your solution is okay!`, 2.15 s, 122,544 KB                                |
| extra hypothesis in the solution     | same project, `(_ : 0 < a)` added                                                                                                                                          | same                                                                                                              | rc 1, `error: Challenge and solution theorem statement do not match: 'add_comm''` |
| `HAdd Nat Nat Nat` instance override | same project, high-priority instance making `+` constant                                                                                                                   | same                                                                                                              | refused with the same `do not match` error                                        |
| Mathlib headline                     | scratch copy of the main checkout's `.lake/packages` (Mathlib `fc4f59e`), `module`/`public import Mathlib.Data.Nat.Prime.Infinite`, Euclid `∀ n, ∃ p, n ≤ p ∧ Nat.Prime p` | one module importing one Mathlib file, already built                                                              | rc 0, 6.91 s, 133,112 KB; the converse theorem in the challenge compiled          |
| weakened Mathlib headline            | same, solution proves `∃ p, n ≤ p ∧ 2 ≤ p`                                                                                                                                 | same                                                                                                              | rc 1, `error: Challenge and solution theorem statement do not match: 'euclid'`    |
| `definition_names` lists holes      | challenge `def myAdd a b := a + b`, solution `def myAdd _ _ := 0`, headline `myAdd a b = myAdd b a` by `rfl` | core only | `definition_names: ["myAdd"]`: rc 0, `Your solution is okay!`; `definition_names: []`: rc 1, `Const does not match between challenge and target 'myAdd'` |
| challenge importing a project module | challenge `import Foo.Defs`, `Foo/Defs.lean` weakened to `def Good _ := True` (Step 8 risk lens) | core only | rc 0: the import is the same constant on both sides |
| renamed headline / absent name | `theorem_names` names a constant the solution lacks (Step 8 lenses) | core only | rc 1 via `PANIC ... Constant <name> not found in environment` and `error: Child exited with 134` |
| deep Mathlib closure (2026-12-08) | scratch copy of `.lake/packages`, `public import Mathlib`, headline `MeasureTheory.integral_add` | one module, already built (build 8.93 s, 2,872,196 KB) | comparator rc 0, 53.38 s, 386,272 KB |
| top-level `srcDir` redirect (Step 8 round 2) | `srcDir = "tests/fixtures/x"` at the package level; reviewed `foo/challenge/` a decoy | core only | rc 0: Lake built the redirected tree; stage 1 and C1 read no such key |
| `theorem_names` names only the converse (round 2) | weakened headline, `theorem_names: ["headline_matches_core"]` | core only | rc 0; with both names, rc 1 `statement do not match: 'headline'` |
| same definition text, different ambient (round 2) | `def z : {n // n * 1 + 0 = n} := ⟨5, by simp⟩`, solution has one extra `@[simp]` lemma | core only | rc 1, `Const does not match between challenge and target 'z._proof_1'` |
| broken solution build (round 2) | type error in the solution's proof | core only | rc 1, `error: build failed` |
| line-level theorem reader (round 3) | `open Nat in theorem headline …` in the challenge, `theorem_names` from `theorem` lines only | core only | rc 0 with a weakened headline; the same for a name on the next line (`theorem\n  headline`) |
| namespaced and private names (round 3) | `namespace Foo` / `theorem t`; `private theorem u` | core only | `["t","u"]`: `Constant t not found`; `["Foo.t","u"]`: `Constant u not found`; `["Foo.t"]`: rc 0 |
| forged challenge build (round 3) | solution `#eval` during `lake build` rebuilds `FooChallenge.olean` from a weakened copy under `.lake/` | core only | comparator rc 0, `Your solution is okay!`; no tracked file changed |
| converse as a named theorem          | `lean conv.lean`: `theorem conv_ok : type_of% @_root_.Nat.add_comm := @my_add_comm` and `conv_bad` with an extra hypothesis                                                | core only                                                                                                         | `conv_ok` compiles; `conv_bad` fails with `Type mismatch`                         |

The Mathlib timing covers a headline whose dependency closure is shallow (one Mathlib file); comparator exports and replays the closure, so cost scales with how deep the headline reaches into Mathlib, not with what it imports. A deep closure (`MeasureTheory.integral_add` under `public import Mathlib`) took 53.38 s.

## Design

### Components

1. **Challenge library.** For each project library `<Lib>` with `srcDir = "<project>"`, a `[[lean_lib]]` named `<Lib>Challenge` with `srcDir = "<project>/challenge"` and no `globs` key, so Lake builds only the root module `<Lib>Challenge` and its imports. The file `<project>/challenge/<Lib>Challenge.lean` imports only `Init`, `Std`, `Lean` and Mathlib modules and declares only public theorems, with fully qualified names (the project declares each under the same name): the headline, with a docstring giving the informal statement and its source, proved by `sorry`; and, where Mathlib has the result, `theorem <headline>_matches_mathlib : type_of% @_root_.<MathlibName> := @<headline>`, or the instantiated form for a specialisation (`type_of% (@_root_.<MathlibName> <args>)`). It holds no definition, instance, notation or macro (decision 5).
2. **`<project>/comparator.json`**, written by hand and reviewed with the challenge. Stage 1 checks its shape: four keys pinned, `definition_names` always `[]`, `theorem_names` a non-empty list of distinct names. Which names it must hold is decided by Lean, not text (component 5).
3. **Lakefile key allow-list.** Stage 1 accepts only `name`, `defaultTargets`, `leanOptions`, `require` and `lean_lib` at the top level of `lakefile.toml`, and only `name`, `srcDir`, `globs` and `leanOptions` in a `[[lean_lib]]`. A package-level `srcDir`, `roots`, `moreLeanArgs`, `buildDir`, `packagesDir` or any other key could relocate or re-elaborate a module without touching a reviewed file (round 2 measured the `srcDir` redirect passing comparator).
4. **Library selection.** `--list-libs` prints project libraries only, so `make build` and `make check-proofs` never build or check a challenge library, and `sorry` in a challenge never meets `--wfail`. `--list-challenge-libs` prints the declared challenge libraries, which `check-proofs.sh`'s inventory uses to accept their root `.olean`, which comparator leaves in `.lake/build/lib/lean/`.
5. **`scripts/fidelity.sh <root> [<Lib>]` and `make fidelity [LIB=<Lib>]`.** Like `scripts/check-proofs.sh`, it takes the project root, so tests run it on a temp copy without the repo's `Makefile`. For each selected project it: fetches the Mathlib cache when the manifest has Mathlib and builds `<Lib>` with `--wfail` (as `check-proofs.sh` does); builds `<Lib>Challenge` without `--wfail` (its `sorry` warns); runs `scripts/CheckProofs.lean`'s new `challenge` mode, which requires the challenge's declared constants to be exactly the public theorems named in `theorem_names`; deletes the challenge library's build artifacts; and runs `lake comparator`, which rebuilds the challenge from source inside `bwrap`. Building first means comparator never meets a checkout without `.lake`.
6. **Wiring:** `make test`, pre-push `fidelity <project>` actions, each project workflow, and `scripts.yml`, which installs bubblewrap because no project workflow exists yet.
7. **Docs:** ADR-0005, CLAUDE.md (Rigor rules, DoD, Layout, Quick Reference, Pre-push, CI), and the Backlog.

### Data flow

`make fidelity LIB=<Lib>` (or every project with `LIB=` empty) runs `scripts/fidelity.sh . <Lib>`: for each selected project, the build steps and the `challenge` check of component 5, then from the root `lake comparator --config <project>/comparator.json`, all with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` stripped. The comparator evaluates the configuration, builds and exports both modules inside `bwrap`, compares each name in `theorem_names` and every constant its statement depends on, and replays the solution through the kernel.

### Failure handling

| Condition | Exit | Message |
| --- | --- | --- |
| comparator exits 1, output has `error: build failed` | 1 | `fidelity: <project>: build failed`, then comparator's last 40 output lines |
| comparator exits 1 otherwise | 1 | `fidelity: <project>: comparator refused`, then its last 40 output lines (a `PANIC` line is not an `error:` line) |
| comparator exits 2 | 1 | `fidelity: <project>: comparator could not start (exit 2)`, then its last 40 output lines |
| comparator exits otherwise | 1 | `fidelity: <project>: comparator failed (exit <rc>)`, then its last 40 output lines |
| building `<Lib>` fails | 1 | `fidelity: <project>: project build failed` |
| building `<Lib>Challenge` fails | 1 | `fidelity: <project>: challenge build failed` |
| `challenge` mode refuses | 1 | `fidelity: <project>: challenge check failed`, then the mode's own lines |
| no `lake` on `PATH`, `CI=true` | 1 | `fidelity: lake not found` |
| no `lake` on `PATH`, `CI` unset | 0 | `fidelity: skipped, lake not found (install elan)` |
| no `bwrap` (`$COMPARATOR_BWRAP`, else `bwrap` on `PATH`), `CI=true` | 1 | `fidelity: bwrap not found` |
| no `bwrap`, `CI` unset | 0 | `fidelity: skipped, bwrap not found (install bubblewrap; Linux only)` |
| no project library | 0 | `fidelity: 0 libraries; nothing to compare` |
| `LIB` names no project library | 1 | `fidelity: <LIB> is not a project library` |

### Testing

- `tests/fixtures/fidelity-probes/`: a core-only Lake project (no Mathlib, so it runs in seconds) with one project library, its challenge library and a committed `lake-manifest.json`. The headline uses `+` on `Nat` directly. `tests/test_fidelity.py` copies it to a temp directory per case, edits the solution, and runs `scripts/fidelity.sh` there.
- The faithful case expects rc 0 **and** `Lean default kernel accepts the solution`, so a run that compared nothing cannot pass.
- Refusal cases each expect rc 1, the fidelity message and the line naming the cause, so an edit that merely fails to build cannot pass: an extra hypothesis (`statement do not match`); a high-priority `HAdd Nat Nat Nat` instance declared before the headline (`statement do not match`); a custom `axiom` the proof uses (`Illegal axiom detected`); the headline renamed in the solution (`Constant <headline> not found`); a type error in the solution's proof (`project build failed`); a type error in the challenge (`challenge build failed`); a `def`, an `open Nat in theorem` not listed in `theorem_names`, and a `private theorem` in the challenge (`challenge check failed` with the R17 line); and a forged `<Lib>Challenge.olean` built from a weakened challenge left in `.lake/build/lib/lean/` before the run (`statement do not match`, because the guard deletes it).
- Stage-1 unit tests for every R1-R5 message; planner tests for the `fidelity` actions and their triggers; a Makefile test that `make build` and `make check-proofs` never name a challenge library.

## Requirements

- **R1.** `[PR1]` Checker stage 1 fails with `lakefile.toml: project <Lib> has no challenge library <Lib>Challenge` when a project library `<Lib>` (srcDir `<project>`) has no `[[lean_lib]]` named `<Lib>Challenge`; with `lakefile.toml: challenge library <Lib>Challenge must declare srcDir = "<project>/challenge" and no globs` when that entry's `srcDir` differs or it has a `globs` key; and with `lakefile.toml: challenge library <X>Challenge has no project library <X>` for a library whose name ends in `Challenge` without a project library of the stem. The existing rules that a library's `srcDir` is a kebab-case directory whose UpperCamelCase is the library name, that it declares `globs = ["<Lib>.*"]`, and that it holds a tracked module under `<srcDir>/<Lib>/` do not apply to a challenge library. `scripts/check_project_readmes.py --list-challenge-libs` prints each declared challenge library name, one per line.
- **R2.** `[PR1]` Checker stage 1 fails with `lakefile.toml: defaultTargets names challenge library <Lib>Challenge` when `defaultTargets` lists a challenge library, and does not require `defaultTargets` to list challenge libraries.
- **R3.** `[PR1]` Checker stage 1 fails on a challenge file with `<project>/challenge/<Lib>Challenge.lean: missing` when it is not tracked, and with `<path>:<line>: challenge imports <Module>; only Init, Std, Lean and Mathlib may be imported` for any header `import`, in any module-system form (`public`, `meta`, `private`, `all`), whose module's first component, guillemets removed, is not `Init`, `Std`, `Lean` or `Mathlib`; `<line>` is the import's line in the unmodified file. It applies its existing rules to challenge files unchanged: the forbidden-token pre-filter, the plain-identifier path rule and the no-stray-`.lean` rule. It does not read the challenge's declarations; R17 does.
- **R4.** `[PR1]` Checker stage 1 fails on `<project>/comparator.json` with `<project>/comparator.json: <reason>` unless it is a JSON object whose `challenge_module` is `"<Lib>Challenge"`, whose `solution_module` is `"<Lib>"`, whose `theorem_names` is a non-empty list of distinct strings, whose `definition_names` is exactly `[]`, whose `permitted_axioms` is exactly `["propext", "Quot.sound", "Classical.choice"]` in that order, and which has no other key; `<reason>` names the offending key and the expected value; a missing file gives `<project>/comparator.json: missing`.
- **R5.** `[PR1]` Checker stage 1 fails with `lakefile.toml: key <key> is not allowed` for any top-level key other than `name`, `defaultTargets`, `leanOptions`, `require` and `lean_lib`, and with `lakefile.toml: library <Lib> key <key> is not allowed` for any `[[lean_lib]]` key other than `name`, `srcDir`, `globs` and `leanOptions`.
- **R6.** `[PR1]` `scripts/check_project_readmes.py --list-libs` prints project libraries only, never a challenge library, so `make build` with `LIB=` empty builds no challenge library and `scripts/check-proofs.sh` neither builds nor checks one; `make check-proofs LIB=<Lib>Challenge` and `make build LIB=<Lib>Challenge` exit 1 naming `<Lib>Challenge` as not a project library.
- **R7.** `[PR1]` `scripts/check-proofs.sh`'s built-module inventory accepts exactly `<root>/.lake/build/lib/lean/<Lib>Challenge.olean` for each library `--list-challenge-libs` prints whose `<srcDir>/<Lib>Challenge.lean` is tracked (it does not fail `was built but is not a tracked module of a declared library`), never replays, axiom-checks or syntax-checks it, and still fails on any other untracked `.olean`, including one under `<Lib>Challenge/`.
- **R8.** `[PR1]` `scripts/fidelity.sh <root> [<Lib>]`, run by `make fidelity [LIB=<Lib>]` as `scripts/fidelity.sh . $(LIB)`, handles each selected project library in `--list-libs` order, with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` stripped from every `lake` call: it runs `lake exe cache get` when `--manifest-has-mathlib` says so and `lake build --wfail <Lib>` (on failure `fidelity: <project>: project build failed`); `lake build <Lib>Challenge` (on failure `fidelity: <project>: challenge build failed`); the R17 `challenge` mode (on failure `fidelity: <project>: challenge check failed`, then the mode's lines); then it deletes every file under `<root>/.lake/build/` whose path, below `lib/lean/` or `ir/`, is `<Lib>Challenge` with any extension or lies under `<Lib>Challenge/`; and finally runs `lake comparator --config <project>/comparator.json` from `<root>`. After a comparator exit 0 it prints `fidelity: <project> ok`. On exit 1 whose output contains `error: build failed` it prints `fidelity: <project>: build failed`; on any other exit 1 `fidelity: <project>: comparator refused`; on exit 2 `fidelity: <project>: comparator could not start (exit 2)`; on any other non-zero exit `fidelity: <project>: comparator failed (exit <rc>)`; each comparator message is followed by the comparator's last 40 output lines. It exits 1 after handling every selected project if any failed. With no project library it prints `fidelity: 0 libraries; nothing to compare` and exits 0; for a `<Lib>` that is not a project library it prints `fidelity: <Lib> is not a project library` and exits 1. It never passes `--inadvisably-no-sandbox`.
- **R9.** `[PR1]` `scripts/fidelity.sh` checks `lake` on `PATH`, then `bwrap` as comparator finds it (the path in `COMPARATOR_BWRAP` when set and executable, otherwise `bwrap` on `PATH`). If one is missing it exits 1 with `fidelity: lake not found` or `fidelity: bwrap not found` when `CI=true`, and otherwise prints `fidelity: skipped, lake not found (install elan)` or `fidelity: skipped, bwrap not found (install bubblewrap; Linux only)` and exits 0.
- **R10.** `[PR1]` `make test` runs `fidelity` after `check-proofs` (`test: lint test-hooks test-python build check-proofs fidelity`).
- **R11.** `[PR1]` The pre-push planner emits `fidelity <project>` actions, sorted, after `check-proofs` and before `lint`: one for each project with a changed `.lean` file or `comparator.json` under `<project>/`, and one for every project when `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `scripts/fidelity.sh` or `scripts/check_project_readmes.py` changes; a changed `comparator.json` also triggers `stage1`; `scripts/pre-push` runs each as `make fidelity LIB=<Lib>` with stdin from `/dev/null`.
- **R12.** `[PR1]` `scripts/templates/project.yml` installs bubblewrap with `sudo apt-get install -y bubblewrap` and runs `make fidelity LIB=@LIB@` with `CI=true` after `make check-proofs LIB=@LIB@`; its `paths` add `scripts/fidelity.sh` and `tests/fixtures/fidelity-probes/**`, and the rendered workflows are regenerated.
- **R13.** `[PR1]` `.github/workflows/scripts.yml` installs bubblewrap with `sudo apt-get install -y bubblewrap` before `make test-python`, so `tests/test_fidelity.py` runs the comparator under `CI=true`.
- **R14.** `[PR1]` `tests/fixtures/fidelity-probes/` is a core-only Lake project (no `[[require]]`) with one project library, its challenge library (one headline over `Nat` using `+`, no definitions) and a committed `lake-manifest.json`; `tests/test_fidelity.py` runs `scripts/fidelity.sh <copy>` on temp copies of it and asserts: the faithful case exits 0 with `Lean default kernel accepts the solution`; an extra hypothesis and a high-priority `HAdd Nat Nat Nat` instance declared before the headline each exit 1 with `comparator refused` and `statement do not match`; a custom `axiom` used by the proof exits 1 with `comparator refused` and `Illegal axiom detected`; the headline renamed in the solution exits 1 with `comparator refused` and `Constant <headline> not found`; a type error in the solution's proof exits 1 with `project build failed`; a type error in the challenge exits 1 with `challenge build failed`; a `def` in the challenge, an `open Nat in theorem` in the challenge not listed in `theorem_names`, and a `private theorem` in the challenge each exit 1 with `challenge check failed` and their R17 line; a `<Lib>Challenge.olean` built from a weakened challenge and placed in `.lake/build/lib/lean/` before the run exits 1 with `statement do not match`; under `CI=true` with no `bwrap` it exits 1 with `fidelity: bwrap not found`. With `CI=true` a missing `lake` or `bwrap` fails the test rather than skipping it.
- **R15.** `[PR1]` CLAUDE.md's Rigor rules replace "No proof merges before the statement-fidelity gate (C part 2, Backlog P1) exists." with a rule that every project's headline statement lives in `<project>/challenge/<Lib>Challenge.lean`, a file of theorems only over core and Mathlib vocabulary; that `make fidelity` (ADR-0005) checks the project proves exactly those statements; that the operator's review of a PR changing a challenge, `comparator.json`, `lakefile.toml`, `lake-manifest.json` or `lean-toolchain` is the sign-off; and that an agent never edits a challenge to make a comparison pass. The Mathlib-equivalence sentence becomes: where Mathlib has the result, the challenge carries a named `type_of%` converse theorem and names the Mathlib lemma in its docstring, as evidence for the sign-off. The project declares every challenge theorem, the Mathlib converse included, under the same fully qualified name, and copies its statement verbatim, `optParam` and `autoParam` text included. The DoD gains `make fidelity passes`; Layout, Quick Reference, Pre-push and CI name `make fidelity`, `scripts/fidelity.sh` and the challenge directory.
- **R16.** `[PR1]` `docs/adr/0005-statement-fidelity-gate.md` records decisions 1-6 with the accepted risk that build-time code can forge shared Mathlib `.olean` files, the rejected alternatives (a companion-presence checker as the core, a signed hash manifest, signed commits, a shared `Challenges` library, challenges outside Lake, verbatim-copied bespoke definitions) and the trust model, and is indexed in `docs/adr/README.md`; the Backlog rows "statement-fidelity gate" and "statement-equivalence rule (C)" are removed, and rows are added for "challenge definitions module" (P2: a challenge-owned definitions module both sides import, lifting decision 5), "comparator external kernels" (P3) and "C1 package srcDir" (P2: before this spec, a package-level `srcDir` made C1's tracked-file and inventory checks walk a tree other than the one Lake built; R5 now refuses the key).
- **R17.** `[PR1]` `scripts/CheckProofs.lean` gains a `challenge` mode, `--root <dir> --src <dir> challenge <Lib>Challenge <name>...`, bound to the project as the other modes are (R18 of C1). It loads the module and takes every constant whose defining module is `<Lib>Challenge`. It exits 1 with `check-proofs: <name> is private` for a private constant; ignores the remaining constants whose name has a component starting with `_` (compiler-generated); exits 1 with `check-proofs: <name> is a <kind>, not a theorem` for any other constant that is not a theorem; exits 1 with `check-proofs: <name> is declared but not in theorem_names` or `check-proofs: <name> is in theorem_names but not declared` when the remaining theorem names differ from the given names; and otherwise prints `challenge <Lib>Challenge <n> theorems` and exits 0. `scripts/fidelity.sh` passes the `theorem_names` of `comparator.json` as the names.

### Verifications

- **V1.** On `claude`, `make test` passes on the branch and `tests/test_fidelity.py` runs every case with none skipped.
- **V2.** On the PR, `scripts.yml` runs `tests/test_fidelity.py` on `ubuntu-latest` with every case passing and the job log showing `Lean default kernel accepts the solution`, which shows `bwrap` works unprivileged on the runner.
- **V3.** On the Studio, `scripts/fidelity.sh` on the fixture prints `fidelity: skipped, bwrap not found (install bubblewrap; Linux only)` and exits 0.
- **V4.** On `claude`, after the branch's changes, `make fidelity` on a scratch project whose headline is `MeasureTheory.integral_add` under `public import Mathlib` exits 0; record wall time and peak RSS (pre-branch comparator alone: 53.38 s, 386,272 KB). If the run exceeds 120 s, add a Backlog row to move `fidelity` from pre-push to CI only.

### Non-goals

- **N1.** No lean_worker integration: the worker loop, its prompts and its goal format are not touched.
- **N2.** No `--paranoid` and no `external_kernels` in any `comparator.json` (Backlog P3).
- **N3.** No check that sanity theorems, hypothesis counterexamples or the Mathlib converse exist; they stay a reviewer rule.
- **N4.** No sign-off record beyond the operator's PR review: no hash manifest, no signed-commit check.
- **N5.** No auto-merge job, now or later, merges without the operator's review a PR that touches `*/challenge/**`, `*/comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `scripts/fidelity.sh`, `scripts/CheckProofs.lean`, `scripts/check_project_readmes.py`, `scripts/check-proofs.sh`, `scripts/pre-push`, `scripts/pre_push_plan.py`, `scripts/render_project_files.py`, `scripts/templates/project.yml`, `scripts/ci-gate.sh`, `.github/required-status-checks`, anything under `.github/workflows/` or `tests/fixtures/fidelity-probes/`.
- **N6.** No `--inadvisably-no-sandbox` anywhere.
- **N7.** No test runs `lake` in the main checkout or writes under its `.lake`; fixture tests run in temp copies.
- **N8.** No edit to ai-config's `~/.claude/standards/lean.md` from this repo.
- **N9.** No bespoke definition, instance, notation or macro in a challenge (decision 5).

## Multi-Lens Review

### Round 1 (reviewed at `d32f0dd`)

#### Goal-Fit

Finding: Worth building; nothing simpler gets most of the value. The gate stops statement drift after review, not a loose statement the operator approves, so the Problem section overclaimed. Refusal tests asserted only rc 1, which a fixture that fails to build also gives. Premise probe: a `def` changed behind the same name is refused with `definition_names: []` (`Const does not match ... 'f'`).
Assumption: comparator reuses the prebuilt Mathlib inside its sandbox rather than rebuilding it; settled by V4.
Disposition: Addressed (operator, 2026-12-07): Problem narrowed to drift; every refusal case asserts its cause line (R12).

#### Ergonomics

Finding: Every non-zero comparator exit read as "refused": a build failure, an exit 2 (missing manifest) and a renamed headline (cause on a `PANIC` line, not an `error:` line) were indistinguishable. `comparator.json` changes did not trigger stage 1 at pre-push. Pre-push ran comparator for every project on any `.lean` change, while cost scales with the headline's dependency closure. The bwrap remedy is wrong on macOS.
Assumption: comparator cost per project stays small enough for pre-push; V4 only varied the import, not the closure depth.
Disposition: Addressed (operator, 2026-12-07): exits 1, 2 and other get distinct messages with the last 40 lines (R7); `comparator.json` triggers stage 1 and `fidelity <project>` is scoped per changed project (R10); V4 measures a deep closure; remedy says "Linux only". `comparator.json` stays hand-written.

#### Risk

Finding: A challenge importing a project module escapes review: with `import Foo.Defs` and `Good` weakened to `True`, comparator returned rc 0. `scripts.yml` never installs bubblewrap, so V2 could not pass. R6's allow-path was unpinned. Refusal tests as above.
Assumption: `bwrap` works unprivileged on `ubuntu-latest` after `apt-get install bubblewrap`; settled by V2.
Disposition: Addressed (operator, 2026-12-07): challenge imports limited to Init, Std, Lean and Mathlib (R3); R15 installs bubblewrap in `scripts.yml`; R6 pinned to `<Lib>Challenge.olean` via `--list-challenge-libs` (R1).

#### Adversarial Spec Review (judge)

Finding: `definition_names` lists holes, not protected names: with `["myAdd"]` a solution redefining `myAdd := 0` passed (rc 0), reproduced by the author; with `[]` it was refused. The Data-flow sentence had it backwards. The import leak as in Risk. A weak challenge passes by design (review and converse only). Faithful variants (binder names, `variable`, implicit binders, module/non-module mix) pass; a definition restated as `Nat.add a b` is refused, so definitions must be copied verbatim.
Assumption: unprivileged `bwrap` on `ubuntu-latest` (V2).
Disposition: Addressed (operator, 2026-12-07): R4 requires `definition_names: []`; Data flow corrected; verbatim-copy rule in decision 1 and R13.

### Round 2 (reviewed at `51ed6d0`; the review section above was given as history)

#### Goal-Fit

Finding: Still worth building. R7 called a broken solution build "comparator refused" (rc 1, `error: build failed`), inviting an agent to edit the challenge. The drift claim overreached: a toolchain or Mathlib bump changes Mathlib constants on both sides, and neither file was reviewed. V4 changed no decision.
Assumption: a deep dependency closure costs seconds, not minutes; the author measured `MeasureTheory.integral_add` under `public import Mathlib`: comparator 53.38 s, 386,272 KB.
Disposition: Addressed (operator, 2026-12-08): `build failed` message (R8); claim scoped to a fixed pin and the manifest and toolchain added to N5; V4 now decides whether fidelity leaves pre-push.

#### Ergonomics

Finding: Stage 1's existing kebab-case `srcDir` rule refuses every challenge library (blocking; real checker run). The `HAdd` case could not produce `statement do not match` with a headline that never uses `+`. A push touching only `comparator.json` or `scripts/fidelity.sh` ran comparator without a build, and comparator never runs `cache get`. V3's message lacked "; Linux only".
Assumption: comparator obtains Mathlib's `.olean` files in a checkout without `.lake`; made moot by building first (R8).
Disposition: Addressed (operator, 2026-12-08): R1 exempts the `srcDir` rule; fixture headline uses `+` and the override sits before it; `fidelity.sh` runs `make build LIB=<Lib>` first; V3 text matches R9.

#### Risk

Finding: A package-level `srcDir` in `lakefile.toml` redirects every library to an unreviewed tree (`tests/fixtures/x/`), making the reviewed challenge a decoy; comparator rc 0, and neither stage 1 nor C1 reads the key (also a latent C1 defect). A `Mathlib.*` module inside a project and several modules on one `import` line were probed and are not vectors. The missing-manifest case asserted only fidelity's own message.
Assumption: stage 1 can know every Lake configuration input that decides which file a module is built from; an allow-list must be complete for Lake 5.0.0's TOML keys.
Disposition: Addressed (operator, 2026-12-08): lakefile key allow-list (R5); `lakefile.toml` in N5; C1 defect to the Backlog (R16); missing-manifest case asserts comparator's `lake-manifest.json` line.

#### Adversarial Spec Review (judge)

Finding: `theorem_names` naming only the converse left a weakened headline uncompared (rc 0). Decision 1's claim that imported constants are not compared was wrong (a solution omitting the import and redefining `Good` was refused). Bespoke definitions are compared down to proof terms: identical source with one extra `@[simp]` lemma in scope was refused (`z._proof_1`), so verbatim copies give false refusals under differing imports. `not found in environment` also matches missing builtins.
Assumption: a project can reproduce a Mathlib-importing challenge's bespoke definitions constant for constant; moot under decision 5.
Disposition: Addressed (operator, 2026-12-08): `theorem_names` must equal the challenge's theorems (R4); decision 1 reworded; bespoke definitions banned in a challenge (decision 5, R3, N9) with a Backlog row for a shared definitions module; rename case asserts `Constant <headline> not found`.

### Round 3 (reviewed at `250e25d`; earlier rounds given as history)

#### Goal-Fit

Finding: Still worth building; decision 5 costs scope, not soundness. The build-first step broke two R14 cases (a solution type error now fails in the build, and the build rewrites a missing `lake-manifest.json`), and the test copy lacked the `Makefile`. R4's `theorem`-line reader let `open Nat in theorem headline` go uncompared (rc 0); Mathlib's `lemma` (53,279 lines in Mathlib) is the default keyword and slipped both R3 and R4.
Assumption: D's first headline can be stated over Mathlib vocabulary; the operator answered yes (2026-12-08).
Disposition: Addressed (operator, 2026-12-08): R14 re-targeted (`project build failed`, `challenge build failed`, missing-manifest case dropped); `fidelity.sh` takes a root (R8); declarations checked by Lean (R17).

#### Ergonomics

Finding: R4's names did not match comparator's: namespaced headlines and `private theorem` could never pass, failing with the same `Constant … not found` line as a rename. Comment stripping shifted line numbers or produced false refusals. R9 ignored `COMPARATOR_BWRAP`. The converse obligation on the project was undocumented.
Assumption: on a warm `.lake`, `lake exe cache get` is a fast no-op; it already runs in `check-proofs` (C1), so `fidelity` adds one call per project.
Disposition: Addressed (operator, 2026-12-08): R17 reads fully qualified names from Lean and refuses `private`; R3 keeps only header imports, with original line numbers; R9 honours `COMPARATOR_BWRAP`; R15 documents the converse and verbatim `optParam`/`autoParam`.

#### Risk

Finding: The line-level reader missed `open … in`, `set_option … in`, a split `theorem` line, `lemma` and `alias` (rc 0 with a weakened headline). N5 omitted the files the gate runs through (`Makefile`, workflows, `ci-gate.sh`, `required-status-checks`, pre-push, planner, renderer). The R5 allow-list held under probing.
Assumption: unprivileged `bwrap` on `ubuntu-latest` (V2); the `bwrap-userns-restrict` profile ships with the `apparmor` package.
Disposition: Addressed (operator, 2026-12-08): R17 replaces both line rules; N5 lists the gate's files.

#### Adversarial Spec Review (judge)

Finding: Solution build-time code runs unsandboxed before comparator and forged `<Lib>Challenge.olean` from a weakened copy; comparator reused it (rc 0, no tracked file changed). The same route likely reaches shared Mathlib `.olean` files. Instance, coercion, `optParam`, `autoParam` and universe probes found no false negative: every difference was refused structurally.
Assumption: `lake exe cache get` replaces a tampered Mathlib `.olean`; not needed under the trusted-author model.
Disposition: Addressed (operator, 2026-12-08): trusted-author model kept (decision 6), with a guard that deletes the challenge's build artifacts before comparator and an R14 forged-olean case; Mathlib tampering is an accepted risk in ADR-0005.
