# Audit statement source (C14) Implementation Plan

spec: docs/superpowers/specs/2026-12-17-audit-statement-source-design.md

> **Status: DONE** — merged as PR #21 (1eb8121) on 2026-12-18; V2 passed and the V1 run passed (spec, "Post-merge verification"); the V1 published-page check follows publication.

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add C14, which ties the audited statement to an earlier, independent, pinned source by byte comparison, gated on default-branch ancestry and commit order, and publish it.

**Architecture:** The pure parts (config validation of `statement_sources`, the block cut, the block comparison, the owner/name parse, the C14 rules over a git runner) live in a new stdlib module `scripts/audit_sources.py`, so the 4,400-line `scripts/audit_external.py` only wires them in (the maintainability Backlog row "audit tool module size"). `audit_external.py` loads the config, fetches the sources, registers C14 after C1, prints source digests in `audit-pins`, and publishes C14 in the record; `scripts/render_audit_site.py` renders its line and links from `results.json`.

**Tech Stack:** Python 3 stdlib, git, `unittest`; no Lean.

## Global Constraints

- Stdlib only in `scripts/audit_sources.py`, `scripts/audit_external.py` and `scripts/render_audit_site.py` (`tests/test_audit_external.py` `StdlibOnlyTests`).
- Every git call strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR`, `GIT_INDEX_FILE` (the existing `_git`/`_outside` helpers do; use them).
- A new test file must be added to a shard in `tests/ci_shards.json` (`tooling-scripts`).
- No noqa, no analyzer suppressions; ruff 0.17.4 and pyright 1.1.411 from `.venv/bin`.
- `make test` takes about 19 min here, above the 600 s Bash cap: task gates are scoped; the orchestrator runs `make test </dev/null` once after Task 5, in the background.

## Verification Planning

- Session-level: `make test </dev/null` passes (bats 45/45, `Ran N tests ... OK`, build and check-proofs lines) on the branch head.
- After merge (spec V1): a full beal-385 run from master shows C14 `pass` with `statement text identical to google-deepmind/formal-conjectures @ a14440d1 (2 declarations), committed 2025-08-29 by GitHub, before the audited commit (2026-12-15)`.
- Spec V2: C14's code on a copy of the V1 run directory, with a scratch config re-pinning `sha256`, fails with the R8 reason for `2 < z` → `3 < z` and for one added space, and with the R5 `fail` reason for the PR commit `a82c7876a111339dcd825d014fb2efce3fe3ad65`.
- Edge cases each covered by a Task 1 or Task 3 test: exit 128 from `merge-base` is `error`, a prefix block, offsets across commits, a `github.com@evil` URL.

---

### Task 1: audit_sources.py pure functions

```yaml-task
id: 1
description: New stdlib module with statement_sources validation, the block cut, the block comparison and owner/name parsing, with tests
model: sonnet
tdd: required
requirements: [R1, R7, R8, R13, R14, R15]
acceptance:
  - cmd: .venv/bin/python -m unittest tests.test_audit_sources -q
    exit_code: 0
  - cmd: .venv/bin/ruff check scripts/audit_sources.py tests/test_audit_sources.py
    exit_code: 0
  - cmd: .venv/bin/ruff format --check scripts/audit_sources.py tests/test_audit_sources.py
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_sources.py tests/test_audit_sources.py
    exit_code: 0
  - cmd: .venv/bin/python -m unittest tests.test_ci_shards -q
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_sources.py, tests/test_audit_sources.py, tests/ci_shards.json]
depends_on: []
```

**Interfaces (Produces):**

- `GITHUB_REPO = re.compile(r"https://github\.com/([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+?)(\.git)?")` used with `fullmatch`.
- `@dataclass(frozen=True) class StatementSource: repo: str; commit: str; path: str; sha256: str | None; definitions: tuple[str, ...]; comparator: str`.
- `load_sources(raw: object, comparator_names: Sequence[str], where: str, *, partial: bool) -> tuple[StatementSource, ...]`: R1. Raises the caller-supplied error type passed as `error: type[Exception]` (keyword), so `audit_external.ConfigError` is used there; `None` or absent → `()`. `sha256` `"<64 hex>"` → `None` only when `partial`.
- `owner_name(repo: str) -> str` → `"owner/name"`.
- `cut_block(text: str, header: str) -> str`: R7 as amended (block runs to the next non-blank column-0 line, which must start a command); raises `BlockError(kind)` with `kind` in `{"not found", "not unique", "block end is not a new command"}`; the text is decoded UTF-8 strictly from the file's bytes and split on `"\n"` only (`text.split("\n")`, never `splitlines()`, so `\r`, `\x0c` and `\u2028` stay in the block and take part in the comparison); lines joined with `"\n"`, no trailing newline.
- `first_difference(a: str, b: str) -> int | None`: R8 line number from 1, prefix → shorter count + 1, equal → `None`.

- `uncovered_line(text: str, headers: Sequence[str]) -> int | None`: R13; the first 1-based line of `text` (split on `"\n"` only) covered by no block of `headers`, no blank line, no leading licence comment line and no `import`/`namespace`/`end <name>` line, else `None`; a licence comment without its closing `-/` or with an inner `/-`/`-/` returns that line. Shares the block span logic with `cut_block` (one helper returning `(start, last)` line indices), not a copy.
- `namespace_path(text: str, header: str, *, source: bool) -> tuple[str, ...]`: R14; the column-0 `namespace X`/`end X` stack before the header's line; raises `ContextError(line, kind)` for an `end` that does not close the last name and, when `source` is true, for a source line before the header outside the amended R14 allowlist (comment spans, blank, import/namespace/end, earlier compared blocks of the entry passed as `earlier: Sequence[str]` headers, attached `@[...]` lines); the context-word denylist is removed. `out_of_order(source: str, challenge: str, headers: Sequence[str]) -> str | None`: R15, the first header out of source order. One licence helper replaces `_licence_end`'s three-way sentinel: it returns the count of covered leading lines and the failing line or None.

**Tests:** R1 refusals one per clause (unknown field, missing field, `https://github.com@evil.example/o/n`, `https://gitlab.com/g/p`, 39-hex commit, uppercase sha, `../x` path, empty `definitions`, duplicate header, unknown comparator, placeholder sha in a full config) and the accepted beal shape; `cut_block` runs past blank and indented lines, ends at each terminator and at end of file, fails at a non-command column-0 line; `COMMAND_WORDS` equals the amended R7 list; `uncovered_line` (R13) passes the real Beal challenge shape and returns the line of a `#exit` decoy, a decoy in a `/-` comment, a stray `open`, a continuation after a `where` block, a licence comment with an inner `/-` or no closing `-/`, and an `import` with a non-matching name; not found (absent header) and not unique; the block always includes the header line itself; `first_difference` equal, line 2 differs, prefix case; a block whose lines end `\r\n` against the same block ending `\n` differs (R8), proving no line-ending normalisation (N3).

### Task 2: config, fetch and audit-pins wiring

```yaml-task
id: 2
description: AuditConfig.statement_sources from load_config, fetch_sources sparse clone and blob copy, audit-pins source digest lines
model: sonnet
tdd: required
requirements: [R1, R2, R16]
acceptance:
  - cmd: .venv/bin/python -m unittest tests.test_audit_external -q
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_external.py scripts/audit_sources.py tests/test_audit_external.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [1]
```

**Interfaces:** Consumes Task 1. Produces `AuditConfig.statement_sources: tuple[StatementSource, ...] = ()`, `fetch_sources(ctx: Ctx) -> None` (called right after `fetch_src`, before `copy_challenges`; `_clone_at(src.repo, run/"sources"/str(i), src.commit, str(PurePosixPath(src.path).parent) or None)`, then `_git(clone, "cat-file", "blob", f"{commit}:{path}")` bytes written to `run/"sources"/f"{i}.lean"`; any failure → `SetupError`), and `pins()` printing `source <i> sha256 <digest>` per source after the challenge lines, with neither C1 nor C14 run. Add `statement_sources` to the top-level optional keys.

**Tests:** config with and without sources (FullConfigTests, PartialConfigTests); `fetch_sources` with a local fixture git repo (existing fake-git or `git init` helpers in the file); a missing blob raises `SetupError`; pins output contains the source line and the run calls no `check_c1`.

### Task 3: C14 rules and registration

```yaml-task
id: 3
description: C14 rules (hash, ancestry exit codes, %ct order, challenge re-hash, per-header blocks), detail and results fields, registered after C1 in ALWAYS_FIRST
model: sonnet
tdd: required
requirements: [R3, R4, R5, R6, R9, R13, R14, R15, R17, R18]
acceptance:
  - cmd: .venv/bin/python -m unittest tests.test_audit_sources tests.test_audit_external -q
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_external.py scripts/audit_sources.py tests/test_audit_external.py tests/test_audit_sources.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_sources.py, tests/test_audit_sources.py, scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [2]
```

**Interfaces:** Produces in `audit_sources.py`: `judge_source(src: StatementSource, files: SourceFiles, challenge: ChallengeFile, *, git: Callable[[Path, Sequence[str]], tuple[int, str, str]]) -> SourceVerdict` with frozen dataclasses `SourceFiles(source_file: Path, source_clone: Path, audited_clone: Path, audited_commit: str)` and `ChallengeFile(path: Path, rel: str, sha256: str)` (parameter objects, so the signature stays within PLR0913) where `SourceVerdict(status: str, reason: str, detail: str, fields: dict[str, str])`; steps and exact reasons are spec R3–R9, in order 1 hash, 2 ancestry (`merge-base --is-ancestor <commit> refs/remotes/origin/HEAD`: 0 continue, 1 `fail`, else `error` with git's first stderr line), 3 `log -1 --format=%ct` in each clone compared as ints, dates `datetime.fromtimestamp(t, UTC).date().isoformat()`, committer `%cn`, 4 challenge re-hash, 5–6 each header, then R15 `out_of_order`, then per header R14: `namespace_path` in both files (source with the entry's earlier headers), equal paths or `fail` with the R14 reasons. In `audit_external.py`: `check_c14(ctx)` via `_run_check`, passing `_git`-based runner; worst status over entries wins (`error` over `fail`); no sources → `pass` with `no independent statement source`; when every entry passes, for each comparator named by an entry, `uncovered_line(challenge text, union of that comparator's entries' definitions)` returning `n` fails each of its entries with `<challenge path>: line <n>: not part of a compared block` (R13); `CHECKS` gets `"C14"` after `"C1"`, `ALWAYS_FIRST` becomes `("S0", "C1", "C14", "C2", "C3", "C4")`; C14's `results.json` entry carries `sources: [fields...]` (`repo`, `commit`, `path`, `committer`, `committed`, `audited_committed`).

**Tests (fixture repos made with `git init`, commits with `GIT_COMMITTER_DATE`):** pass with two headers and the exact detail; hash mismatch both digests; non-default-branch commit (exit 1) `fail`; no `origin/HEAD` and a missing object with no remote (exit 128) `error`, not `fail`; source after audited commit; offsets `T05:00Z` vs `T07:46Z` written `-08:00`; challenge re-hash mismatch; one-byte diff names header and line; prefix block; `plan_checks({"C14"})` order; mutation: deleting the exit-1 branch's `fail` must turn the non-default-branch test red (report it).

### Task 4: record and site

```yaml-task
id: 4
description: C14 published unredacted, sources archived as .lean.txt after re-hash, family page line with links built only from results.json fields
model: sonnet
tdd: required
requirements: [R10]
acceptance:
  - cmd: .venv/bin/python -m unittest tests.test_audit_external tests.test_render_audit_site -q
    exit_code: 0
  - cmd: make lint
    exit_code: 0
  - cmd: .venv/bin/pyright scripts/audit_external.py scripts/render_audit_site.py tests/test_audit_external.py tests/test_render_audit_site.py
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py, scripts/render_audit_site.py, tests/test_render_audit_site.py]
depends_on: [3]
```

**Interfaces:** `RECORD_PUBLIC` gains `"C14"`; `record()` re-hashes each `sources/<i>.lean` against the run's config `sha256` and copies it to `sources/<i>.lean.txt` (mismatch → refuse the record, naming the file). Renderer: a "Statement source" row per C14 `sources` entry: the detail text, a link `https://github.com/<owner>/<name>/blob/<commit>/<path>` built only after `GITHUB_REPO` fullmatch, 40-hex commit and plain-component path (else the entry is shown unlinked with a `note`), and an `archived copy` link to the recorded `.lean.txt`; the failure reason when C14 failed; `no independent statement source` when absent. Never read master's `audit.json` for these fields.

**Tests:** recorded run holds `sources/0.lean.txt`; tampered copy refuses the record; page shows the detail and both links; a results entry with `https://github.com@evil.example/...` renders unlinked; changing the pin in the reader's current `audit.json` does not change an old run's link.

### Task 5: beal-385 source, ADR and docs

```yaml-task
id: 5
description: R11 entry in beal-385 audit.json with a test reading the real file, ADR-0007 decision 7 names C14, CLAUDE.md layout line
model: sonnet
tdd: required
requirements: [R11, R12]
acceptance:
  - cmd: .venv/bin/python -m unittest tests.test_audit_sources -q
    exit_code: 0
  - cmd: .venv/bin/python scripts/check_project_readmes.py
    exit_code: 0
  - cmd: make lint
    exit_code: 0
max_retries: 3
files_touched: [audits/beal-385/audit.json, tests/test_audit_sources.py, docs/adr/0007-external-proof-audit.md, CLAUDE.md]
depends_on: [4]
```

**Content:** the exact R11 entry (`definitions` `["def bealConjecture : Prop :=", "theorem beal_conjecture : bealConjecture :="]`); test `RealBealSourceTests` loads `audits/beal-385/audit.json` through `audit_external.load_config` and asserts the entry field by field; ADR-0007 decision 7 reads "publishes only S0 to C4 and C14 details"; CLAUDE.md layout line for `scripts/audit_sources.py` (byte budget: under 30000, currently about 20.5 KB).

Orchestrator, after Task 5: `make test </dev/null` once (background), paste the `Ran N tests` line; then Phase 3.

## Non-goal check

- **N1** CLEAR. Resolution: none needed.
- **N2** CLEAR. Resolution: none needed.
- **N3** UNCLEAR: "Task 1: `cut_block(text: str, header: str) -> str`: R7; ... lines joined with `"\n"`, no trailing newline." (If the cut splits with str.splitlines() (or strips \r), rejoining with "\n" silently normalises CRLF, \x0b, \x0c and \u2028 line separators before the comparison; settled by requiring a split on "\n" only, plus a test where a \r\n or \x0c difference between source and audited text fails R8.) Resolution: plan revised. Before: Task 1 `cut_block` "lines joined with `\"\\n\"`, no trailing newline." After: the text is decoded UTF-8 strictly from the file's bytes and split on `"\n"` only (never `splitlines()`), so `\r`, `\x0c` and `\u2028` stay in the block; Task 1's tests add a `\r\n` block against a `\n` block that must differ under R8.
- **N4** CLEAR. Resolution: none needed.
