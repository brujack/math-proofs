# Proof-integrity gate (sub-project C, part 1)

## Problem

`lake build --wfail` is this repo's only proof check, and it catches `sorry` and nothing else in the trust base. `~/.claude/standards/lean.md` ("Trust base") records that a custom `axiom`, `native_decide` and a `debug.skipKernelTC` kernel bypass all compile with exit 0. CLAUDE.md says no proof merges before a proof-integrity gate exists (Backlog P1 "proof-integrity gate"). This spec builds that gate. It is also the acceptance step a later local Lean worker harness will call (ai-config spec `2026-12-05-local-lean-worker-design.md`, §4), so it must be one command.

Statement fidelity (`lake comparator`, challenge files, the equivalence-rule reword) is C part 2 and out of scope here.

## Measurements (2026-12-06, `claude`, Lake 5.0.0, Lean 4.36.0)

All runs used scratch Lake projects in the session scratchpad, not this repo's tree.

| Case (one library, `defaultTargets` names it)                     | `lake check` rc | Last line                                            |
| ----------------------------------------------------------------- | --------------- | ---------------------------------------------------- |
| clean `theorem good : 1 + 1 = 2 := rfl`                           | 0               | `Uses axioms: Classical.choice, propext, Quot.sound` |
| `axiom bad : False` used by a theorem                             | 1               | `... Quot.sound, bad`                                |
| `by native_decide`                                                | 1               | `... Quot.sound, t._native.native_decide.ax_1_1`     |
| `:= sorry`                                                        | 1               | `... Quot.sound, sorryAx`                            |
| `set_option debug.skipKernelTC true in` + `sorry`                 | 1               | `... Quot.sound, sorryAx`                            |
| Mathlib import, `euclid_ge := @_root_.Nat.exists_infinite_primes` | 0               | `Uses axioms: propext, Classical.choice, Quot.sound` |

- **Population:** core-only probe projects for the first five rows; one project requiring this repo's pinned Mathlib (`fc4f59e`) for the last, with `.lake/packages` copied into the scratch project. That copy left 0 files newer in this repo's `.lake` (`find .lake -newer`).
- **Cost:** about 60-120 s per core-only case and 174 s for the Mathlib case. Most of it is a fixed replay cost (`leanchecker --from-export` inside bwrap), not the size of the library.
- **Manifest:** `lake check` with no `lake-manifest.json` exits 2 (`resolves dependencies inside a sandbox that cannot write`). This repo commits its manifest.
- **macOS:** on the Studio (macOS 27.2.1, same Lake), `lake check` exits 2: `` `lake check` sandboxes the code it checks with `bwrap`, which needs Linux namespaces. `` The operator decided (2026-12-06) not to write a macOS implementation.
- **Empty targets:** `lean.md` records that `lake check` on an empty `defaultTargets` exits 0 and prints `Uses no axioms`, checking nothing. This repo's `defaultTargets` is `[]` today.

What `lake check` does not catch, from `lean.md`'s mechanism table and Proof craft:

- a `.lean` file no default target compiles (default globs build only what the root imports);
- `exact?`, `apply?`, `simp?` and similar search tactics, which compile with rc 0, print `Try this:` and add no axiom;
- `@[implemented_by]`, `@[extern]` and `unsafe`, which change compiled code but add no axiom.

## Design

### 1. `make check-proofs`

A new Makefile target, run by `make test` after `build`:

1. It gets the library list as `make build` does (`$(CHECKER) --list-libs`). With no library it prints `make check-proofs: 0 libraries; nothing to check` and exits 0 without calling `lake`, because `lake check` over an empty target list checks nothing and exits 0.
2. On a non-Linux host (`uname -s` is not `Linux`):
   - outside CI it prints `make check-proofs: skipped: lake check needs bwrap (Linux only); CI enforces it` and exits 0;
   - under CI (`CI` set, as the existing targets detect it) it prints the same reason and exits 1.
3. On Linux it needs `lake` and fails closed without it (`check-proofs: lake not found; install elan`), then runs `$(LAKE) check` from the repo root with the four `GIT_*` variables stripped, and exits with its status.

Stage 1 of the checker (section 2) guarantees `defaultTargets` names every library, so `lake check` covers every library.

### 2. Checker stage 1: three new rules

`scripts/check_project_readmes.py` stage 1 gains three rules. Each fails closed with one line per finding:

1. **Globs.** Every `[[lean_lib]]` declares `globs = ["<Lib>.*"]` exactly, so every file under the library's directory is built (`lean.md`, Toolchain and Lake). Message: `lakefile.toml: library <Lib> must declare globs = ["<Lib>.*"]`.
2. **Orphan sources.** Every tracked `.lean` file (from `git ls-files`) outside `tests/fixtures/` is a module the library's glob selects: `<srcDir>/<Lib>.lean` or a file under `<srcDir>/<Lib>/`. Message: `<path>: .lean file outside every library; it would never be compiled or checked`.
3. **Forbidden text.** No tracked `.lean` file outside `tests/fixtures/` contains any of these tokens:
   - `exact?`, `apply?`, `simp?`, `simp_all?`, `rw?`, `aesop?`;
   - `implemented_by`, `extern`, `unsafe`;
   - `debug.skipKernelTC`.

   A token matches only as a whole word (a `?` token ends at its `?`), so `external` does not match `extern`. It matches on any line, comments included; an author rewords a comment that trips it. Message: `<path>:<line>: forbidden token <token>`.

`axiom`, `sorry`, `admit` and `native_decide` are left to `lake check`, which names the axiom each one adds.

### 3. Pre-push

`scripts/pre_push_plan.py` gains a `check-proofs` action that runs `make check-proofs`. It fires on the same paths that fire `stage2` for every project: any `.lean` file, `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`. It runs after `stage2` and before `lint`. `scripts/pre-push` gains its arm, with the four `GIT_*` variables stripped.

### 4. CI

`scripts/templates/project.yml` gains a `make check-proofs` step after `make build`, with `CI: "true"`, and every rendered `<project>.yml` follows from the renderer. `ubuntu-latest` provides user namespaces for bwrap; this is V2.

### 5. Proof that the gate fires

`tests/fixtures/integrity-probes/` holds a core-only Lake project (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain` copied from the root) and one source file per case: `clean`, `axiom`, `native_decide`, `sorry`, `skip_kernel`. `tests/test_check_proofs.py`:

- **Probe tests (Linux only):** for each case it copies the project to a temp dir with only that case as the library source, runs `lake check` there, and asserts the clean case gives rc 0 with exactly `Classical.choice, propext, Quot.sound`, and each bad case gives rc 1 with its own axiom named (`bad`, `_native.native_decide`, `sorryAx`). The cases run in parallel. On macOS they skip outside CI and fail under CI, like the target.
- **Target tests:** with a stub `lake` on `PATH`, they drive `make check-proofs` through each branch: 0 libraries (stub not called), non-Linux outside and under CI, `lake` missing, and pass-through of the stub's rc 0, 1 and 2. A test that fakes the platform overrides `uname` through `PATH`.

The checker rules get unit tests in `tests/test_check_project_readmes.py`: one passing and one failing case per rule, plus a `tests/fixtures/` file that holds a forbidden token and must not trip rule 3.

### 6. ADR

ADR-0004 records the decision: `lake check` is the integrity gate, Linux-only by the operator's choice, with no macOS path, and the three stage-1 rules close what it misses.

### What a later harness inherits

The worker harness calls `make check-proofs` (or `lake check`) on its own pristine copy as its acceptance step. ai-config measured that nested bwrap is refused, so the harness must not wrap `lake check` in its own sandbox; the harness's sandbox covers only its candidate compiles. That is the harness spec's design, not this one's.

## Requirements

- **R1.** `[PR1]` `make check-proofs` with no declared library prints `make check-proofs: 0 libraries; nothing to check`, exits 0, and does not invoke `lake`.
- **R2.** `[PR1]` On a host where `uname -s` is not `Linux`, `make check-proofs` with at least one library prints `make check-proofs: skipped: lake check needs bwrap (Linux only); CI enforces it`, and exits 0 when `CI` is unset and 1 when `CI` is set.
- **R3.** `[PR1]` On Linux with at least one library, `make check-proofs` fails with `check-proofs: lake not found; install elan` when `lake` is absent, and otherwise runs `lake check` with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR` and `GIT_INDEX_FILE` unset and exits with its status.
- **R4.** `[PR1]` `make test` runs `check-proofs` after `build`.
- **R5.** `[PR1]` Checker stage 1 fails on a `[[lean_lib]]` whose `globs` is not exactly `["<Lib>.*"]`, with `lakefile.toml: library <Lib> must declare globs = ["<Lib>.*"]`.
- **R6.** `[PR1]` Checker stage 1 fails on a tracked `.lean` file outside `tests/fixtures/` that is neither `<srcDir>/<Lib>.lean` nor under `<srcDir>/<Lib>/` for some library, with `<path>: .lean file outside every library; it would never be compiled or checked`.
- **R7.** `[PR1]` Checker stage 1 fails on a tracked `.lean` file outside `tests/fixtures/` containing `exact?`, `apply?`, `simp?`, `simp_all?`, `rw?`, `aesop?`, `implemented_by`, `extern`, `unsafe` or `debug.skipKernelTC` as a whole word, with `<path>:<line>: forbidden token <token>`; it does not fail on `external`, and does not fail on the same token in a file under `tests/fixtures/`.
- **R8.** `[PR1]` `scripts/pre_push_plan.py` emits a `check-proofs` action, after every `stage2` action and before `lint`, when the pushed paths include a `.lean` file, `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`; `scripts/pre-push` runs it as `make check-proofs` with the four `GIT_*` variables stripped.
- **R9.** `[PR1]` `scripts/templates/project.yml` runs `make check-proofs` after `make build` with `CI: "true"`, and the renderer reports no drift.
- **R10.** `[PR1]` `tests/fixtures/integrity-probes/` holds a core-only Lake project with a committed `lake-manifest.json` and the cases `clean`, `axiom`, `native_decide`, `sorry` and `skip_kernel`; on Linux a test asserts `lake check` gives rc 0 and `Uses axioms: Classical.choice, propext, Quot.sound` for `clean`, and rc 1 with `bad`, `_native.native_decide` or `sorryAx` named for the others.
- **R11.** `[PR1]` `docs/adr/0004-*.md` records `lake check` as the integrity gate, Linux-only with no macOS implementation, and is indexed in `docs/adr/README.md`.
- **R12.** `[PR1]` CLAUDE.md's Rigor rules and Pre-push sections name `make check-proofs` and the three stage-1 rules, and the proof-integrity half of the rule "no proof merges before it exists" is removed (the statement-fidelity gate, C part 2, still blocks a headline proof).
- **V1.** On `claude`, `make test` passes on the branch, and the probe tests run (not skip) and pass.
- **V2.** On the PR, the scripts workflow's probe tests run on `ubuntu-latest` and pass, showing bwrap works on the runner.
- **V3.** On the Studio in an interactive shell, `make test` passes with `check-proofs` printing its `0 libraries` line (no library exists yet), and the probe tests skip with the reason named.
- **V4.** After V1, `find .lake -newer <stamp>` in the main checkout counts 0 files written by the probe tests.
- **N1.** No macOS implementation of the integrity check: no `sandbox-exec`, no unsandboxed `leanchecker` path.
- **N2.** No worker sandbox, worker loop or model call.
- **N3.** No `lake comparator`, challenge file or statement-fidelity check.
- **N4.** No test writes under the main checkout's `.lake`; probe tests run in temp copies.
