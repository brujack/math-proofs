# Superpowers Specs and Plans

Master status index for all specs and implementation plans in this directory.

## Status Key

| Status      | Meaning                          |
| ----------- | -------------------------------- |
| Done        | Implemented and merged to master |
| In Progress | Currently being implemented      |
| Pending     | Not yet started                  |

---

## All Plans

| Date         | Plan | Spec | Status |
| ------------ | ---- | ---- | ------ |
| 2026-12-03 | [A: project layout and README standard](plans/2026-12-04-project-layout-and-readme-standard.md) | [spec](specs/2026-12-03-project-layout-and-readme-standard-design.md) | Pending |

## Backlog

- **P1:** a gate or monitor that reports success over work it did not check, or anything that blocks commit, push or release.
- **P2:** a latent or narrow bug, an unpinned supply-chain input, CI misbehaviour, or a test gap guarding a real risk.
- **P3:** docs, diagnosability, a low-risk test gap, tech-debt, and parked prophylactic items.

| Priority | Feature                      | Description                                                                                                                                                                                                                                                                                                                                                                                                                              |
| -------- | ---------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| P1       | proof-integrity gate         | `lake build --wfail` catches `sorry` (measured at bootstrap) but not an `axiom` declaration, `native_decide` or `implemented_by`, none of which warn. Add a mechanical gate (`#print axioms` over every exported theorem against the allow-list `propext`, `Classical.choice`, `Quot.sound`, plus a declared-exclusions file) before the first proof merges.                                                                             |
| P1       | statement-fidelity gate      | The kernel checks the proof, not the statement. Each theorem needs sanity `example`s, a counterexample for each dropped hypothesis, and, where Mathlib has the result, a proved equivalence to Mathlib's statement. Spec the gate before the first proof merges.                                                                                                                                                                         |
| P2       | ai-config Lean support       | ai-config has no `lean.md` standard, and the Phase 3 gates (security, maintainability, pr-review) do not detect `.lean` files. Raised with the ai-config session; tracked there.                                                                                                                                                                                                                                                         |
| P2       | toolchain download integrity | elan is pinned and checksum-verified in CI, but the Lean toolchain elan then fetches and the Mathlib cache from `lake exe cache get` are not independently checksummed here. Establish what elan and the cache verify, and pin what they do not.                                                                                                                                                                                         |
| P2       | gitleaks default allowlist   | `useDefault = true` merges gitleaks 8.21.2's built-in allowlist, whose unanchored `gitleaks.toml` path entry exempts every path containing that string (`sub/.gitleaks.toml`, `foo-gitleaks.toml`, `gitleaks.toml.bak`), whatever the repo's own anchored entry says. Measured 2026-12-04 with the CI-pinned binary and a planted AWS key. Closing it means not extending the default ruleset, so it needs a design, not a one-line fix. |
| P2       | Mathlib cache in CI          | `test` fetches the Mathlib cache on every run. Cache `.lake/packages` keyed on `lake-manifest.json` if run time becomes a cost.                                                                                                                                                                                                                                                                                                          |
| P3       | local Lean install           | `claude` has no elan; `make build` fails closed until dotfiles installs elan at the CI-pinned version and checksum.                                                                                                                                                                                                                                                                                                                      |

## Adding a new entry

When a new spec or plan is created, add a row to the All Plans table. Set status to **In Progress** when implementation starts, **Done** when the PR merges. Also add a `> **Status: DONE**` banner at the top of the plan file once complete. Move backlog items to the All Plans table when their spec is written (delete the backlog row).
