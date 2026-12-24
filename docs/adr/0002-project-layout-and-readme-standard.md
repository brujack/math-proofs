# ADR-0002: One project per headline theorem, the README standard and its two-stage checker

**Date:** 2026-12-04
**Status:** Accepted

## Context

The operator's requirement is that math-proofs look like `math` structurally, with the same README structure and the same rigor. The bootstrap scaffold was a generic single-library repo: one root `MathProofs.lean`, one `ci.yml`, no project tables, no README checker and no CLAUDE.md budget. Sub-project A of four (layout, harness parity, Lean rigor, first proof) closes that gap. The design is in the spec; this ADR records the decisions that later work depends on.

## Decision

1. **One project is one headline theorem** (`euclid/`, `fermat-little/`), a top-level kebab-case directory holding `<Lib>.lean` (the directory name in UpperCamelCase) plus `README.md` and `CLAUDE.md`. The root README groups projects by topic.
2. **The `[[lean_lib]]` entries in `lakefile.toml` are the only project list**, each with `srcDir = "<project>"`, and `defaultTargets` names exactly those libraries, so a plain `make build` builds every project. The checker derives the list from them and fails when a directory, README, CLAUDE.md, workflow or root README row disagrees.
3. **Eight-section project README**, math's nine adapted for proofs: What it proves, Quick start, The mathematics, The proof in Lean, Axioms, Statement fidelity, Build and test, References. Usage is dropped; Performance becomes Axioms; Correctness becomes Statement fidelity. The root README has five sections: Projects, Quick Reference, Development Setup, Architectural Decisions, License.
4. **The checker asks Lean to resolve math-to-Lean cells.** `scripts/check_project_readmes.py` runs in two stages:
   - Stage 1 is structural and never needs lake: headings and order, badge, links, references, the project list, cell grammar and the import rule.
   - Stage 2 runs after `make build LIB=<Lib>` and `lake build --wfail <Module>` for each cited module, so stale artifacts never resolve. It generates `.lake/readme-check/Check.lean` and has Lean bind each declaration to its module with `Environment.getModuleIdxFor?`. A non-zero exit, or an error line mapping to no cell, fails the check.
   - The checker never parses Lean declarations; reading `import` header lines is its only Lean-source parsing.
   - Flags: `--root`, `--stage`, `--project`, `--list-libs`, `--manifest-has-mathlib`.
5. **No cross-project imports.** A project imports only Mathlib, Lean core and its own modules. The checker rejects an import of another project's library in every module-system form (`public`, `meta`, `private` modifiers, optional `all`). A project's workflow does not run when another project changes, so a cross-project import would let an edit break a project whose CI never ran.
6. **Per-project workflows are rendered** from `scripts/templates/project.yml` by `scripts/render_project_files.py`; without `--write` it reports drift and exits 1. Each workflow is `pull_request`-only, path-filtered, with one `test` job. Real-tree stage 2 runs there, where the Mathlib cache and build already exist.
7. **CLAUDE.md is capped at 30,000 bytes**, enforced by `scripts/claude_md_budget.py` and the pre-push hook. The script names this ADR as its amendment path: raising the ceiling needs an amendment here.
8. **`ci.yml`'s `auto-merge` job is removed.** A job cannot `needs:` a job in another workflow file, and no required status check covers the project workflows until sub-project B adds ci-gate, so an auto-merge could land a PR whose project build failed. Between A and B the operator merges by hand; B restores auto-merge behind ci-gate.

## Consequences

- A README table cannot cite a declaration that does not exist or lives in another module; the check is Lean's, not a text scan.
- A new project is one directory, one `[[lean_lib]]`, one rendered workflow and one root README row, all cross-checked.
- Stage 2 costs a Mathlib cache fetch on a fresh checkout; pushes touching only docs never need lake.
- Between A and B no PR merges automatically.
- Between A and B branch protection on `master` requires only `lint` and `secret-scan` (operator decision, 2026-12-04). `test` comes only from path-filtered workflows, so a required `test` would leave a PR outside those paths pending forever. The operator reads the project and `scripts` results before merging. B makes ci-gate required, or restores `test` (Backlog P1).
- Isolating projects by import rule trades away sharing a lemma between projects until it is promoted into a project that owns it.

## Amendment (2026-12-18): Proofs and Audits

The root README's sections become six: Proofs, Audits, Quick Reference, Development Setup, Architectural Decisions, License (operator, 2026-12-18). The repository now does two things: it proves theorems, and it audits proofs others have published ([ADR-0007](0007-external-proof-audit.md)). One `## Projects` section described only the first.

- `## Proofs` takes over the project tables and their rule from `## Projects`. Every table sits under a `###` topic heading with the header `Project | Theorem | CI`, and each declared project has exactly one row.
- `## Audits` holds one table with the header `Audit | Proof | Verdict`. Each `audits/<family>/` that holds an `audit.json` has exactly one row, and the row's first cell links that family's page on the audit site, `https://brujack.github.io/math-proofs/<family>/`. The site is where most readers start, so the README points there, and a new audit cannot go unlisted.

The checker (`scripts/check_project_readmes.py`, stage 1) enforces both. The section text that explains what each part does is free prose.

## Amendment (2026-12-24): lists and mirrors kept by hand

ADR-0008 was missing from the root README for five days after it was accepted, and `AGENTS.md`, which says it mirrors `CLAUDE.md`, held nothing about the audit tool. Nobody noticed because nothing compared them. The checker (stage 1) now enforces two more rules:

- Every `docs/adr/NNNN-*.md` is linked from the root README's `## Architectural Decisions` section and from `docs/adr/README.md`, by a link a reader can see: one inside a code fence or an HTML comment does not count. Every link in `docs/adr/README.md` leads to a file.
- `AGENTS.md` is its own three-line header followed by everything in `CLAUDE.md` below the title, line for line. A partial mirror was considered and rejected: comparing only names misses changed wording, and part of this drift was changed wording.

## Related

- [Design spec](../superpowers/specs/2026-12-03-project-layout-and-readme-standard-design.md)
- [Implementation plan](../superpowers/plans/2026-12-04-project-layout-and-readme-standard.md)
- [ADR-0001](0001-lean-4-and-mathlib-toolchain-pin-policy.md)
