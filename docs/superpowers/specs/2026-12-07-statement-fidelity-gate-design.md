# Statement-fidelity gate (sub-project C, part 2)

## Problem

The kernel checks a proof against its statement, never the statement against what was meant. C1 (`make check-proofs`, ADR-0004) guarantees that every merged module replays through the kernel and uses only `propext`, `Classical.choice` and `Quot.sound`; it says nothing about whether the theorem proved is the one intended. A proof of a weakened statement (an extra hypothesis, a narrower type, a redefined operator) passes C1. CLAUDE.md therefore keeps a merge block: "No proof merges before the statement-fidelity gate (C part 2, Backlog P1) exists."

Two sources of proofs make this concrete:

- A human author can state a headline loosely and prove that.
- The local lean_worker (ai-config Phase A, 2026-12-07: `low16k` closed 28 of 57 held-out Mathlib goals) fills in proofs for statements it is given. A worker that may also edit the statement can make any goal "close".

Backlog P1 has two rows this spec closes: "statement-fidelity gate" and "statement-equivalence rule (C)". The second records that a proved iff with Mathlib's statement is vacuous for a closed headline (`(∀ n : ℕ, ∃ p, n < p ∧ p.Prime) ↔ (1 + 1 = 2)` compiles), and leaves an operator decision open: does a specialisation of a Mathlib lemma count?

## Decisions (operator, 2026-12-07)

1. **Core mechanism: an operator-reviewed challenge plus `lake comparator`.** Each project's headline statement lives in a challenge module, proved by `sorry`. `lake comparator` establishes that the project's theorem of the same name has exactly that statement (definitions, notation and instances included), uses only the three permitted axioms, and is accepted by the kernel.
2. **Sign-off is the operator's review of the PR that adds or changes a challenge.** There is no hash manifest or signed commit. Challenge files and `comparator.json` join the paths no auto-merge job may merge without the operator's review (C1's N5).
3. **Layout: one challenge library per project**, `<project>/challenge/<Lib>Challenge.lean`, declared as its own `[[lean_lib]]` outside `defaultTargets`.
4. **The Mathlib rule becomes a review aid.** Where Mathlib has the result, the challenge carries a named converse theorem (`type_of%`) and its docstring names the Mathlib lemma. A specialisation counts only with the operator's review of the converse's prefix. It is evidence for the sign-off, not the gate.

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
| converse as a named theorem          | `lean conv.lean`: `theorem conv_ok : type_of% @_root_.Nat.add_comm := @my_add_comm` and `conv_bad` with an extra hypothesis                                                | core only                                                                                                         | `conv_ok` compiles; `conv_bad` fails with `Type mismatch`                         |

The Mathlib timing covers a headline whose dependency closure is one Mathlib file's; a headline importing all of `Mathlib` is not measured (V4).

## Design

### Components

1. **Challenge library.** For each project library `<Lib>` with `srcDir = "<project>"`, a `[[lean_lib]]` named `<Lib>Challenge` with `srcDir = "<project>/challenge"` and no `globs` key, so Lake builds only the root module `<Lib>Challenge` and its imports. The file `<project>/challenge/<Lib>Challenge.lean` holds the headline theorem with a docstring giving the informal statement and its source, proved by `sorry`; any bespoke definitions the statement uses; and, where Mathlib has the result, `theorem <headline>_matches_mathlib : type_of% @_root_.<MathlibName> := @<headline>`, or the instantiated form for a specialisation (`type_of% (@_root_.<MathlibName> <args>)`).
2. **`<project>/comparator.json`**, written by hand and reviewed with the challenge. Stage 1 checks its shape and never parses Lean.
3. **Stage 1 rules** in `scripts/check_project_readmes.py` (R1-R4).
4. **Library selection.** `--list-libs` prints project libraries only, so `make build` and `make check-proofs` never build or check a challenge library, and `sorry` in a challenge never meets `--wfail`.
5. **`scripts/fidelity.sh` and `make fidelity [LIB=<Lib>]`**, which run `lake comparator` per selected project.
6. **Wiring:** `make test`, a pre-push `fidelity` action, and each project workflow.
7. **Docs:** ADR-0005, CLAUDE.md (Rigor rules, DoD, layout, Quick Reference, Pre-push, CI), and the Backlog.

### Data flow

`make fidelity LIB=<Lib>` (or every project with `LIB=` empty): for each selected project, `cd` to the repository root and run `lake comparator --config <project>/comparator.json` with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` stripped. The comparator evaluates the configuration, builds and exports both modules inside `bwrap`, compares every name in `theorem_names` and `definition_names`, and replays the solution through the kernel. It runs after `make build`, so the Mathlib cache and the project's build exist.

### Failure handling

| Condition                        | Exit       | Message                                                                         |
| -------------------------------- | ---------- | ------------------------------------------------------------------------------- |
| comparator exits non-zero        | 1          | `fidelity: <project>: comparator refused`, then comparator's own `error:` lines |
| no `bwrap` on `PATH`, `CI=true`  | 1          | `fidelity: bwrap not found`                                                     |
| no `bwrap` on `PATH`, `CI` unset | 0          | `fidelity: skipped, bwrap not found (install bubblewrap)`                       |
| no `lake` on `PATH`              | as `bwrap` | `fidelity: lake not found` / `fidelity: skipped, lake not found (install elan)` |
| no project library               | 0          | `fidelity: 0 libraries; nothing to compare`                                     |
| `LIB` names no project library   | 1          | `fidelity: <LIB> is not a project library`                                      |

### Testing

- `tests/fixtures/fidelity-probes/`: a core-only Lake project (no Mathlib, so it runs in seconds) with one project library and its challenge. `tests/test_fidelity.py` copies it to a temp directory per case, edits the solution, and runs `scripts/fidelity.sh` there.
- The faithful case expects rc 0 **and** `Lean default kernel accepts the solution` in the output, so a run that compared nothing cannot pass.
- Refusal cases, each rc 1 with `comparator refused`: an extra hypothesis; a `HAdd` instance override; a bespoke definition changed behind the same name; a custom `axiom` the proof uses; the headline renamed in the solution.
- Stage-1 unit tests for every R1-R4 message; planner tests for the `fidelity` action and its triggers; a Makefile test that `make build` and `make check-proofs` never name a challenge library.

## Requirements

- **R1.** `[PR1]` Checker stage 1 fails with `lakefile.toml: project <Lib> has no challenge library <Lib>Challenge` when a project library `<Lib>` (srcDir `<project>`) has no `[[lean_lib]]` named `<Lib>Challenge`, and with `lakefile.toml: challenge library <Lib>Challenge must declare srcDir = "<project>/challenge" and no globs` when that entry's `srcDir` differs or it has a `globs` key; a library whose name ends in `Challenge` without a project library of the stem is reported as `lakefile.toml: challenge library <X>Challenge has no project library <X>`; the existing rules that a library declares `globs = ["<Lib>.*"]` and holds a tracked module under `<srcDir>/<Lib>/` do not apply to a challenge library.
- **R2.** `[PR1]` Checker stage 1 fails with `lakefile.toml: defaultTargets names challenge library <Lib>Challenge` when `defaultTargets` lists a challenge library, and no longer requires `defaultTargets` to list challenge libraries.
- **R3.** `[PR1]` Checker stage 1 fails with `<project>/challenge/<Lib>Challenge.lean: missing` when the challenge file is not tracked, and applies its existing rules to challenge files unchanged: the forbidden-token pre-filter, the plain-identifier path rule and the no-stray-`.lean` rule.
- **R4.** `[PR1]` Checker stage 1 fails on `<project>/comparator.json` with `<project>/comparator.json: <reason>` unless it is a JSON object whose `challenge_module` is `"<Lib>Challenge"`, whose `solution_module` is `"<Lib>"`, whose `theorem_names` is a non-empty list of strings, whose `definition_names` is a list of strings, whose `permitted_axioms` is exactly `["propext", "Quot.sound", "Classical.choice"]` in that order, and which has no other key (so `external_kernels` is refused); a missing file gives `<project>/comparator.json: missing`.
- **R5.** `[PR1]` `scripts/check_project_readmes.py --list-libs` prints project libraries only, never a `*Challenge` library, so `make build` with `LIB=` empty builds no challenge library and `scripts/check-proofs.sh` neither builds nor checks one; `make check-proofs LIB=<Lib>Challenge` and `make build LIB=<Lib>Challenge` exit 1 naming `<Lib>Challenge` as not a project library.
- **R6.** `[PR1]` `scripts/check-proofs.sh`'s built-module inventory accepts an `.olean` under `<root>/.lake/build/lib/lean/` that is a tracked module of a challenge library (it does not fail `was built but is not a tracked module of a declared library`) and never replays, axiom-checks or syntax-checks it.
- **R7.** `[PR1]` `scripts/fidelity.sh` with `make fidelity [LIB=<Lib>]` runs, for each selected project library in `--list-libs` order, `lake comparator --config <project>/comparator.json` from the repository root with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` stripped; it prints `fidelity: <project> ok` after a comparator exit 0, and on a non-zero exit prints `fidelity: <project>: comparator refused` and exits 1 after checking every selected project; with no project library it prints `fidelity: 0 libraries; nothing to compare` and exits 0; for a `LIB` that is not a project library it prints `fidelity: <LIB> is not a project library` and exits 1. It never passes `--inadvisably-no-sandbox`.
- **R8.** `[PR1]` When `bwrap` or `lake` is not on `PATH`, `scripts/fidelity.sh` exits 1 with `fidelity: bwrap not found` or `fidelity: lake not found` if `CI=true`, and otherwise prints `fidelity: skipped, bwrap not found (install bubblewrap)` or `fidelity: skipped, lake not found (install elan)` and exits 0; the `lake` check comes first.
- **R9.** `[PR1]` `make test` runs `fidelity` after `check-proofs` (`test: lint test-hooks test-python build check-proofs fidelity`).
- **R10.** `[PR1]` The pre-push planner emits a `fidelity` action after `check-proofs` and before `lint` on a change to any `.lean` file, any `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Makefile`, `scripts/fidelity.sh` or `scripts/check_project_readmes.py`, and `scripts/pre-push` runs it as `make fidelity LIB=` with stdin from `/dev/null`.
- **R11.** `[PR1]` `scripts/templates/project.yml` installs bubblewrap with `sudo apt-get install -y bubblewrap` and runs `make fidelity LIB=@LIB@` with `CI=true` after `make check-proofs LIB=@LIB@`; its `paths` add `scripts/fidelity.sh` and `tests/fixtures/fidelity-probes/**`, and the rendered workflows are regenerated.
- **R12.** `[PR1]` `tests/fixtures/fidelity-probes/` is a core-only Lake project (no `[[require]]`) with one project library and its challenge library, and `tests/test_fidelity.py` runs `scripts/fidelity.sh` on temp copies of it: the faithful case exits 0 with `Lean default kernel accepts the solution` in the output; an extra hypothesis, a high-priority `HAdd` instance override, a bespoke definition changed behind the same name, a custom `axiom` used by the proof, and the headline renamed in the solution each exit 1 with `comparator refused`; under `CI=true` with `bwrap` absent from `PATH` it exits 1 with `fidelity: bwrap not found`. With `CI=true` a missing `lake` or `bwrap` fails the test rather than skipping it.
- **R13.** `[PR1]` CLAUDE.md's Rigor rules replace "No proof merges before the statement-fidelity gate (C part 2, Backlog P1) exists." with a rule that every project's headline statement lives in `<project>/challenge/<Lib>Challenge.lean`, that `make fidelity` (ADR-0005) checks the project proves exactly that statement, that the operator's review of the PR adding or changing a challenge or `comparator.json` is the sign-off, and that an agent never edits a challenge to make a comparison pass; the Mathlib-equivalence sentence becomes: where Mathlib has the result, the challenge carries a named `type_of%` converse theorem and names the Mathlib lemma in its docstring, as evidence for the sign-off; the DoD gains `make fidelity passes`; Layout, Quick Reference, Pre-push and CI name `make fidelity`, `scripts/fidelity.sh` and the challenge directory.
- **R14.** `[PR1]` `docs/adr/0005-statement-fidelity-gate.md` records decisions 1-4 above, the rejected alternatives (a companion-presence checker as the core, a signed hash manifest, signed commits, a shared `Challenges` library, challenges outside Lake) and the trust model, and is indexed in `docs/adr/README.md`; the Backlog rows "statement-fidelity gate" and "statement-equivalence rule (C)" are removed and a P3 row "comparator external kernels" is added.

### Verifications

- **V1.** On `claude`, `make test` passes on the branch and `tests/test_fidelity.py` runs every case with none skipped.
- **V2.** On the PR, `scripts.yml` runs `tests/test_fidelity.py` on `ubuntu-latest` with every case passing and the job log showing `Lean default kernel accepts the solution`, which shows `bwrap` works unprivileged on the runner.
- **V3.** On the Studio, `scripts/fidelity.sh` on the fixture prints `fidelity: skipped, bwrap not found (install bubblewrap)` and exits 0.
- **V4.** On `claude`, `lake comparator` on a scratch project whose headline module does `public import Mathlib` exits 0 in under 120 s; record time and peak RSS.

### Non-goals

- **N1.** No lean_worker integration: the worker loop, its prompts and its goal format are not touched.
- **N2.** No `--paranoid` and no `external_kernels` in any `comparator.json` (Backlog P3).
- **N3.** No check that sanity theorems, hypothesis counterexamples or the Mathlib converse exist; they stay a reviewer rule.
- **N4.** No sign-off record beyond the operator's PR review: no hash manifest, no signed-commit check.
- **N5.** No auto-merge job, now or later, merges a PR that touches `*/challenge/**`, `*/comparator.json`, `scripts/fidelity.sh` or `tests/fixtures/fidelity-probes/` without the operator's review.
- **N6.** No `--inadvisably-no-sandbox` anywhere.
- **N7.** No test runs `lake` in the main checkout or writes under its `.lake`; fixture tests run in temp copies.
- **N8.** No edit to ai-config's `~/.claude/standards/lean.md` from this repo.
