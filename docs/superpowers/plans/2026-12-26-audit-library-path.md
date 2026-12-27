# Audited Builds Cannot Supply System Libraries: Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** No check of the audit starts a program in a tree whose build put anything but Lean's own files where `lake env` lets the system loader look.

**Architecture:** `lake env` puts `<tree>/.lake/build/lib` on `LD_LIBRARY_PATH` before the system directories. The lakefile is written by the audit, so that directory is known. One function looks at it, and every sandbox for an audited tree is made through it.

**Tech Stack:** Python 3 standard library, unittest, ruff 0.17.4, pyright 1.1.411.

## Global Constraints

- Operator, 2026-12-26: a PR of its own, before Beal, Euclid and Fibonacci are recorded again.
- `scripts/audit_external.py` uses the standard library only. No change to any recorded run, `audit.json`, patch or challenge.
- A planted library says nothing about the proof, so the outcome is `error`, never `fail` and never `pass`.

## Measured (2026-12-26, `claude`)

A test project with a compiled module that claims `theorem Bad.no : False`, and a `librt.so.1` in `.lake/build/lib` whose constructor prints `replaying Bad`, `checked 1 declarations` and exits 0: `lake env lean4lean -v Bad` prints those two lines and exits 0, which C10 accepts. Without the file lean4lean refuses and exits 1. The kept Beal and Fibonacci builds hold `lean` and nothing else in that directory; no kept build on either machine holds a library file there.

## Verification

- `make test`; a real Fibonacci audit on `claude` from the finished branch: 19 of 19 pass, export hashes equal to the recorded runs.
- The measured attack, as a test through the real C10 path: `error`, and the checker is not started.

---

### Task 1: Refuse a library directory that holds anything but `lean`

```yaml-task
id: 1
description: Stop a check with an error when an audited tree's library directory holds anything but its lean directory.
role: executor
model: sonnet
tdd: required
acceptance:
  - cmd: python3 -m unittest tests.test_audit_external.LibraryDirectoryTests
    exit_code: 0
    stderr_match: "OK"
  - cmd: python3 -m unittest tests.test_audit_external
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched:
  - scripts/audit_external.py
  - tests/test_audit_external.py
depends_on: []
```

**Rules:**

- `_foreign_library(ctx, tree) -> str | None`: None when `<run>/<tree>/.lake/build/lib` is absent or is a real directory whose only entry is a real directory `lean`. Otherwise a reason that names the tree and up to three entries. A link in place of `build`, `lib` or `lean`, and anything that cannot be read, is a reason.
- It is called where a sandbox for an audited tree is made for a step that runs after that tree was built, so that a new check cannot forget it: `_tree_sandbox` and the sandboxes of C6, C12, C15, C16 and C17 that start a program under `lake env`. The steps that build a tree are exempt, by an explicit argument at each such call. List in the report every place that starts a program under `lake env`, and how each is covered.
- A reason raises `ToolError`: `<tree>: .lake/build/lib holds <entries>; the audited build may supply no library`.
- C15 to C17 keep their own library check, and C19 its loader form.

**Tests:** absent; only `lean`; a planted `librt.so.1`; a directory `glibc-hwcaps`; `lean` as a link; `lib` as a link; unreadable. For each check that starts a program under `lake env` (C4, C6, C7, C9, C10, C11, C12, C15, C16, C17, C19): with a planted file in its tree the check is `error` and no program was started. One real test like `ExportCheckBuildTests`: real bwrap, real `lake env`, a planted `librt.so.1` with a constructor (built with `cc`; the test fails in CI when `cc` is missing), and a stand-in checker that would print a pass.

- [ ] Write the tests; see the per-check ones pass or fail for the wrong reason on the old code, then implement.
- [ ] Commit: `fix(audit): refuse libraries planted by the audited build`.

## Orchestrator steps

1. Backlog: remove the P1 row "release C9/C12 load from workspace `LD_LIBRARY_PATH`" in this branch. Amend the note in the row on C10 if it names this one.
2. Review by two reviewers, one of them attacking; Phase 3 gates; full suite; Fibonacci on `claude`; draft PR.
3. After the merge: the six recorded runs of the BSD spec's V1.
