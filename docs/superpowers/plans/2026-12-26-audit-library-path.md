# Checkers Start Without `lake env`: Implementation Plan

> **Status: DONE** (math-proofs#55, merged 2026-12-27)

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Nothing that an audited build left behind can decide which program, library or configuration a check runs.

**Architecture:** The checks start their programs through `lake env` only to get `LEAN_PATH`. It also puts the audited tree's `.lake/build/bin` first on `PATH` and its `.lake/build/lib` first on `LD_LIBRARY_PATH`, and it reads the Lake configuration cached in the tree. The audit computes `LEAN_PATH` itself and starts each program directly, by absolute path. `lake env` then has no caller after audited code has run.

**Tech Stack:** Python 3 standard library, unittest, ruff 0.17.4, pyright 1.1.411.

## Global Constraints

- Operator, 2026-12-26: a PR of its own, before Beal, Euclid and Fibonacci are recorded again.
- `scripts/audit_external.py` uses the standard library only. No change to any recorded run, `audit.json`, patch or challenge.
- Results do not change: same checks, same export hashes, same counts.
- This replaces the first form of this plan, a rule that refused foreign files in the library directory. That rule left `bin` and the cached configuration open. Its commit is undone in the same PR.

## Measured (2026-12-26, `claude`)

- **The attack.** A test project claims `theorem Bad.no : False`. With a `librt.so.1` in `.lake/build/lib` whose constructor prints `replaying Bad` and `checked 1 declarations` and exits 0, `lake env lean4lean -v Bad` prints those lines and exits 0, which C10 accepts. A planted `.lake/build/bin/lean` is what `lake env lean` runs (C4, C7).
- **The remedy.** Started directly with `LEAN_PATH` and `LEAN_SYSROOT` and an otherwise empty environment, lean4lean refuses that module with exit 1 while both files are in place.
- **Same results.** On the finished Fibonacci run, started directly: lean4lean checks `Fib.Basic` (17 declarations), `leanchecker -v --fresh Fib` exits 0 with its line, `lean` prints axioms, and `leanexport` with the audit's arguments gives the recorded hash `a3b43bdf…`.
- No kept run on either machine holds a file beside `lean` in `.lake/build/lib` or a `.lake/build/bin`.

## Verification

- `make test`; a real Fibonacci audit on `claude` from the finished branch: 19 of 19 pass, export hashes and counts equal to the recorded runs.
- Both measured attacks as a real test through C10's and C7's own code path: C10 is `fail`, because the checker runs and refuses, and C7 prints the real axioms.

---

### Task 1: Start every checker directly

```yaml-task
id: 1
description: Compute LEAN_PATH in the audit and start each checker, exporter and Lean run by absolute path without lake env.
role: executor
model: sonnet
tdd: required
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p test_audit_source_checks.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
  - tests/test_audit_source_checks.py
depends_on: []
```

**Rules:**

- One function gives the environment of a direct start in a tree: `LEAN_PATH` is `/w/<tree>/.lake/build/lib/lean`, then `/w/<tree>/.lake/packages/<name>/.lake/build/lib/lean` for each package of the attested Lake manifest, in the order Lake gives them; `LEAN_SYSROOT` is the toolchain the program belongs to. It comes from attested data only and never from a file in the tree.
- C4, C7, C9, C10 (modules and `empty`), C3's and C11's exports, C15, C16 and C19 start their program by absolute path with it. For C15 and C16 the sysroot is the source-built tree. No `PATH` entry and no `LD_LIBRARY_PATH` points into a tree.
- The library traces of C15 to C17 start the loader in the same environment as the program they stand for.
- C19 no longer needs the loader form; remove it with its constants.
- What stays: the prep step (`lake env true` before audited code runs in `sol`), the builds (`lake build`), and `lake comparator` in C12 and C17, which loads no audited workspace. A test names these and fails when another `lake env` appears in the script.
- Remove what this makes unused, `SOURCE_CONFIG_TMPFS` included if nothing else needs it, and the first form's rule.

- [ ] Undo the commit of the first form. Write the tests, see them fail on the old commands, implement.
- [ ] Commit: `fix(audit): start checkers directly instead of through lake env`.

## Orchestrator steps

1. Backlog: remove the P1 row "release C9/C12 load from workspace `LD_LIBRARY_PATH`" in this branch.
2. Run the classes that need real bwrap. Two reviewers, one of them attacking; Phase 3 gates; full suite; Fibonacci on `claude`; draft PR.
3. After the merge: the six recorded runs of the BSD spec's V1.
