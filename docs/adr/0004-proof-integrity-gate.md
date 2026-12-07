# ADR-0004: the proof-integrity gate is module replay plus axiom collection

**Date:** 2026-12-06
**Status:** Accepted

## Context

`lake build --wfail` is the proof check, but it passes a library that declares an `axiom`, uses `native_decide` or `implemented_by`, or hides a `sorry` behind `#guard_msgs`: none of these fails the build. The kernel checks a proof against its statement, so anything that adds a trusted assumption, bypasses the kernel or never reaches it defeats the check silently. CLAUDE.md said no proof merges before a gate for these exists (Backlog P1). This ADR records that gate (sub-project C1). The spec is `docs/superpowers/specs/2026-12-06-proof-integrity-gate-design.md` and the plan `docs/superpowers/plans/2026-12-06-proof-integrity-gate.md`.

## Decision

1. **The mechanism is `make check-proofs`** (`scripts/check-proofs.sh`), in three layers:
   - Stage 1 of `scripts/check_project_readmes.py`: library structure (reserved library names, `globs = ["<Lib>.*"]`, no `.lean` file outside a library), the lakefile and manifest allow-list (Mathlib-only requirement), and a raw-text pre-filter for forbidden tokens (`native_decide`, `bv_decide`, `skipKernelTC`, `implemented_by`, `extern`, the `?` search tactics, `+native`, `native :=`). The pre-filter can only over-report.
   - `lake build --wfail`, as `make build` runs it.
   - Module identity comes from the build, not a listing (spec R18-R21). Before the build, every `.lean` file Lake can see under a selected library must be tracked as a regular file with no symlink in its path, and stage 1 requires plain ASCII identifier path components there. After the build, every `.olean` under `<root>/.lake/build/lib/lean/` must be a tracked module of a declared library and every tracked module of a selected library must have been built; the checked set is exactly the built set. Each mode refuses a module whose `.olean` (and, for `syntax`, source) resolves outside the project, so a dependency exporting the same module name cannot stand in for it. Enumeration is NUL-delimited throughout.
   - For every module of every selected library, three separate processes of `scripts/CheckProofs.lean`: `replay` (the exact module through the kernel, no prefix match), `axioms` (every constant in the module, including private and `_`-prefixed names, against the allow-list `propext`, `Classical.choice`, `Quot.sound`, pinned by module, with `loadExts := false`) and `syntax` (Lean's own frontend, which refuses an `example`, an `axiom` declaration, `unsafe`, a `prelude` header and `set_option debug.skipKernelTC`). Replay and axioms carry the guarantee. Syntax is a lint for honest authors.
2. **`lake check` is rejected.** Measured on `import Mathlib`: 3253 s and 10.4 GB. It runs only on Linux (bwrap) and reuses a host build rather than the one under test.
3. **The `leanchecker` binary is rejected.** It matches module names by prefix, and it exits 139 (rc 139) on a Mathlib root module plus a submodule.
4. **A text lexer is rejected as the integrity mechanism.** Three review rounds found 2, 3 and 4 bypasses in successive designs. An in-file `macro` or `noWs` redefines what the source means, so no context-free lexer can decide it. The raw-text scan stays only as a pre-filter.
5. **Only Mathlib may be required.** Stage 1 allows exactly one `[[require]]` (`leanprover-community/mathlib`, a 40-hex `rev`) and a manifest whose other entries are all inherited from it, so no other package's build-time code is introduced by a PR.

### Trust model

- Authors are trusted. The gate stops mistakes and honest shortcuts, and it is not a defence against a hostile author.
- Build-time code (a lakefile, a `macro`, `run_cmd`, an initializer) runs unsandboxed. The worker harness owns sandboxing; no `bwrap` or other sandbox is in the gate.
- A PR that touches a gate file (`scripts/check-proofs.sh`, `scripts/CheckProofs.lean`, `scripts/check_project_readmes.py`, `scripts/templates/project.yml`, `tests/fixtures/integrity-probes/`) needs the operator's review, and no auto-merge job may merge one without it (N5).
- `--no-stage1` is an instruction to the script, not a check: a caller that passes it skips stage 1.

### Accepted risks

- An inherited package's `rev` is not checked against Mathlib's own manifest, and package names are not bound to repositories. The allow-list pins owner (`leanprover-community` or `leanprover`), host and shape of the URL only.
- The syntax mode can be evaded by meta-code (`run_cmd elabCommand ...`, a `#eval` that exits). Replay and axioms still cover what the evasion declares.
- Untracked, symlinked and stale-built modules are refused locally; a CI checkout has none of them, so the local refusal keeps pre-push from passing what CI would fail. A stale `.olean` blocks the local gate until `lake clean`.

## Consequences

- `make test` runs `check-proofs` after `build`; the pre-push hook runs the `check-proofs` action after `stage2` and before `lint`; each project workflow runs `make check-proofs LIB=<Lib>` after `make build`.
- Sanity checks and hypothesis counterexamples are written as named `theorem`s, because `example` is refused and a named theorem is covered by replay and the axiom check.
- Cost: each of the three modes re-imports the dependency closure, so a check takes about three times the import time and 8.5 GB per mode on `import Mathlib` (Backlog P3, "check-proofs cost"). Measured on `claude` at the pinned Mathlib (spec V4, V5, with `module` files and `public import Mathlib`, since a plain `import Mathlib` file fails `--wfail` at this pin): one module 34 s and 8.5 GB peak RSS (rc 0), with a private `decide +native` rc 1; two modules 52.5-56 s and 8.53 GB (rc 0), with a private kernel bypass rc 1 at 8.95 GB, 50 MB under V5's 9 GB bound.
- Out of scope, still open: a statement-fidelity check for headline theorems (C part 2).

## Related

- ADR-0001: the toolchain pin policy and `--wfail`.
- ADR-0002: the layout and README standard, and the stage-1 checker this gate extends.
- ADR-0003: ci-gate, the required context that waits for the project workflow's `check-proofs` step.
- Spec: `docs/superpowers/specs/2026-12-06-proof-integrity-gate-design.md`. Plan: `docs/superpowers/plans/2026-12-06-proof-integrity-gate.md`.
