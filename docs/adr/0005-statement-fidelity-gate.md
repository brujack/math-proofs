# ADR-0005: the statement-fidelity gate is an operator-reviewed challenge compared by `lake comparator`

**Date:** 2026-12-08
**Status:** Accepted

## Context

The kernel checks a proof against its statement, never the statement against what was meant. `make check-proofs` (ADR-0004) guarantees that every merged module replays through the kernel and uses only `propext`, `Classical.choice` and `Quot.sound`; it says nothing about whether the theorem proved is the one intended. A proof of a weakened statement (an extra hypothesis, a narrower type, a redefined operator) passes it. Until this gate, CLAUDE.md kept a merge block for that reason.

Two sources of proofs make the risk concrete. A human author can state a headline loosely and prove that. The local lean_worker fills in proofs for statements it is given, and a worker that may also edit the statement can make any goal close.

Under a fixed toolchain and Mathlib pin, once the operator has reviewed a statement, no later PR may change it without changing a reviewed file. A toolchain or Mathlib bump can change what a Mathlib constant means on both sides at once, so `lake-manifest.json` and `lean-toolchain` are reviewed files too. The gate does not judge whether the reviewed statement is the one meant; a loose challenge the operator approves passes.

## Decision

1. **Core mechanism: an operator-reviewed challenge plus `lake comparator`.** Each project's headline statement lives in a challenge module, proved by `sorry`. `lake comparator` establishes that each theorem named in `theorem_names` has exactly the challenge's statement in the solution, uses only the three permitted axioms, and is accepted by the kernel. It compares every constant the statement depends on, structurally and transitively, down to auxiliary proof terms. `definition_names` is always `[]`: a name there is a hole the solution may fill with any body.
2. **Sign-off is the operator's review of the PR that adds or changes a challenge.** There is no hash manifest and no signed commit. The challenge files, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and the files the gate runs through join the paths no auto-merge job may merge without the operator's review.
3. **Layout: one challenge library per project**, `<project>/challenge/<Lib>Challenge.lean`, declared as its own `[[lean_lib]]` outside `defaultTargets`, with no `globs`, so Lake builds only that root module and its imports. `--list-libs` never prints it, so `make build` and `make check-proofs` never build it and its `sorry` never meets `--wfail`.
4. **The Mathlib rule becomes a review aid.** Where Mathlib has the result, the challenge carries a named converse theorem (`type_of%`) and its docstring names the Mathlib lemma. The old rule, a proved equivalence with Mathlib's statement, is vacuous for a closed headline (`(∀ n : ℕ, ∃ p, n < p ∧ p.Prime) ↔ (1 + 1 = 2)` compiles). The converse is evidence for the sign-off, not the gate. A specialisation of a Mathlib lemma counts only with the operator's review of the converse's prefix.
5. **No bespoke definitions in a challenge, for now.** A challenge states its theorems over core and Mathlib vocabulary only. Comparator compares a definition down to its proof terms, so a faithful copy in the project is refused whenever its ambient (imports, simp set) differs; that false-refusal class is not worth carrying. The enforcement is a Lean check, by allow-list and not by name (below). A shared, challenge-owned definitions module is the Backlog follow-up.
6. **Trust model and ordering.** Authors are trusted as in ADR-0004, but a solution-only PR touches no reviewed file, so solution code must not run unsandboxed before the comparison. A solution `#eval` that rewrote the challenge source during `make build` made comparator pass a weakened headline. So:
   - **Fidelity runs first.** `make fidelity` runs before any build of solution code, in `make test`, pre-push and CI (`make test` order: `lint test-hooks test-python fidelity build check-proofs`; the Makefile declares `.NOTPARALLEL:`). It never builds the project library: comparator builds the solution inside `bwrap`, where the source tree is read-only and only `.lake` is writable.
   - **Prevent author code from elaborating.** The `challenge-pre` and `challenge` modes of `scripts/CheckProofs.lean` read the imports from Lean's parsed header (only `Init`, `Std`, `Lean`, `Mathlib`), parse commands in order applying `open`, `namespace`, `section` and `end` so scoped notation parses as it will elaborate, and fully expand each command's macros. On the expanded syntax they refuse any tactic syntax (`by`, `decreasing_by`, `termination_by`, auto-params), every metaprogramming kind (`run_tac`, `run_cmd`, `run_elab`, `run_meta`, `by_elab`, `#eval` and the other `#` commands, `elab`, `macro`, `macro_rules`, `syntax`, `notation`, quotations) and the term elaborators that evaluate code (`eval%`, `include_str`), and require every theorem's body to be exactly `sorry` or `@<earlier theorem>`. Only then does anything elaborate.
   - **Later layers.** After elaboration: every constant of the challenge module must be a theorem listed in `theorem_names` or a compiler-generated constant under a listed theorem's prefix (`_proof_<n>`, `_auto_<n>`, `match_<n>`); private constants are refused; every persistent environment extension other than a short allow-list must hold no entry for the challenge module; and an info-tree walk refuses any node a code-running elaborator produced. The command allow-list is the module header, module doc comments, `theorem` with its doc comment and no attributes, `namespace`, `section`, `end` and `open` without `in`.
   - **Pre-build preflight.** Before anything builds, `fidelity.sh` checks every stage-1 structural finding for the project (`check_project_readmes.py --challenge-preflight <Lib>`: lakefile and manifest allow-lists, the challenge library rules, `comparator.json`, the challenge file, the orphan and identifier rules; not the README, CLAUDE.md or workflow rules), so a committed `roots` or `globs` cannot make `lake build` compile another file outside the sandbox.
   - **Reviewed-file guard.** The challenge directory, `comparator.json`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` must equal `HEAD`, with nothing untracked, ignored or missing, checked before the first build and again immediately before comparator.
   - **Build-directory symlink refusal.** `.lake`, `.lake/build`, `.lake/build/lib`, `.lake/build/lib/lean` and `.lake/build/ir` must not be symlinks, checked before the build and before comparator, because a symlinked directory defeats the deletion below.
   - **Artifact deletion.** The challenge library's build artifacts are deleted before its build and again before comparator, so comparator rebuilds the challenge from reviewed source and a forged `.olean` cannot be trusted.
   - **No `lakefile.lean`.** Lake prefers an untracked `lakefile.lean` over `lakefile.toml`, so the gate refuses one at the root. `--inadvisably-no-sandbox` is never passed.
   - **One scoped exemption.** `--challenge-preflight` drops the two Mathlib-pin findings when the lakefile has no `[[require]]` and the manifest lists no packages (`_core_only` in `scripts/check_project_readmes.py`), so the core-only fidelity probe project can run the gate. It applies only in the preflight; full stage 1 still refuses that state. Accepted as a scoped allow-path.

### Rejected alternatives

- **A companion-presence checker as the core** (checking that a project theorem has a matching challenge by name or text). It checks that a name exists, not that the statement is the same, and text readers were bypassed in three review rounds (`lemma`, `open … in theorem`, a name on the next line, `namespace`, `private`).
- **A signed hash manifest, and signed commits.** They record a sign-off the PR review already records, and add keys and a refresh step on every toolchain bump.
- **A shared `Challenges` library.** It couples every project's statements to one library and one review surface.
- **Challenges outside Lake.** Comparator needs a Lake module on both sides.
- **Verbatim-copied bespoke definitions.** Comparator refuses a faithful copy whenever the ambient differs (one extra `@[simp]` lemma changed `z._proof_1`).
- **A deny-list of code-running elaborators as the main defence.** A macro imported from another module expanded to `run_tac`, and Mathlib's `eval%` and `linarith` preprocessors ran code past the list. The list stays only as one layer, after the pre-pass that stops author code from elaborating.
- **Re-elaborating statements in the same process.** Author code that runs during elaboration can defeat any later check in that process (a wrapped `run_tac` calling `IO.Process.exit 0` passed).

### Accepted risks

- Shared Mathlib or package `.olean` files, a package's lakefile under `.lake/packages/`, or a Lake artifact cache under the toolchain directory, tampered with by an earlier local build, sandboxed or not. CI starts from a fresh runner with no `.lake` or Lake cache, so the risk reaches only local runs.
- A future code-evaluating term elaborator that is not on the list. The pre-pass refuses all tactic syntax and the listed kinds, and the info-tree walk catches the known elaborators, but a new elaborator that evaluates code and is on neither list would run.
- The checker itself runs challenge code during its elaboration after the pre-pass, but only for constructs the pre-pass allowed (a theorem statement over core and Mathlib vocabulary with a `sorry` or `@<name>` body).

## Consequences

- `make fidelity [LIB=<Lib>]` runs `scripts/fidelity.sh . <Lib>`. It skips with a message when `lake` or `bwrap` is absent, and under `CI=true` it fails instead. `bwrap` is Linux only, so macOS machines skip locally and CI is the check there.
- Wiring: `make test` runs `fidelity` before `build`; pre-push runs `fidelity <project>` actions after `stage1` and before every `stage2` and `check-proofs`; each project workflow installs bubblewrap and runs `make fidelity LIB=<Lib>` before `make build`; `scripts.yml` installs bubblewrap so `tests/test_fidelity.py` runs the comparator.
- A project theorem must have the same fully qualified name as its challenge theorem and copy the statement verbatim, `optParam` and `autoParam` text included; binder names may differ.
- Cost, measured on `claude` (Lake 5.0.0, Lean 4.36.0): comparator takes 2.15 s on a core-only project, 6.91 s for a headline over one shallow Mathlib file, and 53.38 s for `MeasureTheory.integral_add` under `public import Mathlib`. Cost scales with how deep the headline reaches into Mathlib, not with what it imports.
- Sanity theorems, hypothesis counterexamples and the Mathlib converse stay a reviewer rule; nothing checks that they exist.
- Open follow-ups are Backlog rows: a challenge definitions module, comparator external kernels, `lakefile.lean` in C1, the auto-merge job's hold list, C1's package-level `srcDir`, the bubblewrap apt index, and the pre-push library name.

## Related

- ADR-0001: the toolchain pin policy and `--wfail`.
- ADR-0002: the layout and README standard, and the stage-1 checker this gate extends.
- ADR-0003: ci-gate, the required context that waits for the project workflow's `make fidelity` step.
- ADR-0004: the proof-integrity gate, whose trust model this gate tightens.
- Spec: `docs/superpowers/specs/2026-12-07-statement-fidelity-gate-design.md`. Plan: `docs/superpowers/plans/2026-12-08-statement-fidelity-gate.md`.
