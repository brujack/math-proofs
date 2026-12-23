# Architectural Decision Records

Repo-specific decisions for the `math-proofs` repository. Cross-cutting decisions live in ai-config's `docs/adr/`.

| ADR                                                     | Title                                                                                                   | Date       | Status   |
| ------------------------------------------------------- | ------------------------------------------------------------------------------------------------------- | ---------- | -------- |
| [0001](0001-lean-4-and-mathlib-toolchain-pin-policy.md) | Lean 4 with Mathlib, the toolchain pin policy, and `--wfail` as the proof check                         | 2026-12-04 | Accepted |
| [0002](0002-project-layout-and-readme-standard.md)      | One project per headline theorem, the README standard and its two-stage checker                         | 2026-12-04 | Accepted |
| [0003](0003-ci-gate-is-a-required-context.md)           | ci-gate is a required context in its own workflow, and its accepted trade-offs                          | 2026-12-04 | Accepted |
| [0004](0004-proof-integrity-gate.md)                    | The proof-integrity gate is module replay plus axiom collection, and its trust model                    | 2026-12-06 | Accepted |
| [0005](0005-statement-fidelity-gate.md)                 | The statement-fidelity gate is an operator-reviewed challenge compared by `lake comparator`             | 2026-12-08 | Accepted |
| [0006](0006-lean-worker.md)                             | The Lean worker is a deployed checking service whose pass certifies only the target, contained by bwrap | 2026-12-09 | Accepted |
| [0007](0007-external-proof-audit.md)                   | External proofs are re-checked by a sandboxed audit tool whose published record holds no audited text (amended 2026-12-19: C15 to C17, source-built kernels; the verification note and `site.json`; 2026-12-22: C18; 2026-12-23: C19, export faithfulness)  | 2026-12-17 | Accepted |
| [0008](0008-proof-claims-are-measured-not-asserted.md) | Proof claims are measured, not asserted: every claim names its mechanism, and equality claims their measured hashes, machines and commit | 2026-12-19 | Accepted |
