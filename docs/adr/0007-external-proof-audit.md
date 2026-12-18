# ADR-0007: external proofs are re-checked by a sandboxed audit tool whose published record holds no text the audited code chose

**Date:** 2026-12-17
**Status:** Accepted

## Context

OpenAI published a Lean proof of Beal's conjecture (`openai/math`, family 385), and Andrew Sutherland published an independent check suite for it. The operator wanted that suite re-run on our own machine, extended with our own statement checks, and published. The proof is someone else's code: building and checking it runs their macros, tactics and initializers, and their export is the input our kernels parse. The repo's own gates (ADR-0004, ADR-0005) assume a reviewed author. The Lean worker (ADR-0006) contains untrusted proposals, but it checks one target in our own project, not a 925-module external closure.

The spec is `docs/superpowers/specs/2026-12-16-external-proof-audit-design.md` (approved 2026-12-17, with amendments to R6, R7, R18, R19, R20 and N5); the plan is `docs/superpowers/plans/2026-12-17-external-proof-audit.md`.

## Decision

1. **One stdlib tool, `scripts/audit_external.py`, runs a family's audit from reviewed inputs under `audits/<family>/`.** `audit.json` pins the repo, commit, toolchain, Mathlib, closure size and each comparator's config and challenge hashes; the operator's review of it is the sign-off on what is compared. No Lake configuration from the audited repo is ever loaded: every Lake call uses a `lakefile.toml` the tool generated.
2. **The challenge is built and exported before any solution file is built or loaded** (S0 to C4), in a `pristine/` tree that never holds a solution file, and its export hash is re-checked before the comparator reads it.
3. **Every step that runs or reads audited code runs in one bwrap wrapper**: all namespaces unshared, environment cleared, hostname `audit`, only `/usr`, `/etc/ld.so.cache`, `/etc/ssl`, `/etc/alternatives`, `~/.elan` and the tool directory bound read-only, a per-step writable set, and the run directory at `/w`. `lake comparator` runs inside it with `--inadvisably-no-sandbox`, because bwrap cannot nest on this host; our wrapper replaces Lake's.
4. **Audited code cannot change what later steps see.** A trusted `lake env true` writes `.lake/config` once; `.lake/build` is writable only during C5, hashed into `manifest.txt`, and re-hashed before every later check and at the end. Reviewed inputs (targets files, `Sanity.lean`) are read once, when the run attests them.
5. **Peak memory is measured on the host** from a per-step systemd user scope's cgroup `memory.peak`, never from inside the sandbox, where audited code forged it.
6. **The verdict separates judgment from failure to judge.** `fail` is a rejection by a kernel, a count, a hash or a rule; `error` is a check that could not reach a judgment (missing tool, timeout, signal, out of memory, Lake's exit 2). A run is `pass` only when every check except the information-only C6 passed; a `--checks` subset is always `partial`.
7. **The published record holds no text the audited code chose.** `make audit-record` refuses a run whose inputs differ from `origin/master` or whose tree was dirty, and publishes only S0 to C4 and C14 details, counts and hashes, the allow-listed logs, and the C12 log filtered to Lake's fixed vocabulary. `make audit-site` renders it to `gh-pages` with `git commit-tree`; the renderer re-checks the inputs and labels runs it cannot vouch for.

## Consequences

- A false theorem cannot reach `pass`: C12 compares against the protected challenge export and five kernels replay the solution export. The per-kernel and per-module entries are evidence of independent checks, not the verdict's only support.
- Host paths remain visible inside the sandbox through `/proc/self/mountinfo` (bwrap cannot hide bind sources without privilege). The guarantee is therefore about publication (N5 as amended), not about what audited code can read.
- A tampered Mathlib cache would change both exports identically. For Beal and FLT the byte-identical match with Sutherland's reference export hashes is the evidence the cache is clean; a comparator without a reference hash is shown as "Mathlib unattested".
- Each audit costs several hours of CPU and about 12 GB of disk; runs live under `~/.cache/math-proofs/audit/runs/` and `make audit-prune` keeps the newest three per family.
- The audit never runs in CI; its unit tests do, with fake tools, plus one real-bwrap S0 test.

## Related

- ADR-0004 (proof-integrity gate), ADR-0005 (statement-fidelity gate), ADR-0006 (Lean worker sandbox).
- Spec `docs/superpowers/specs/2026-12-16-external-proof-audit-design.md`; plan `docs/superpowers/plans/2026-12-17-external-proof-audit.md`.
