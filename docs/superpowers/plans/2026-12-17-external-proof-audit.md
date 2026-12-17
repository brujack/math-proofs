# External proof audit — Implementation Plan

> **Status: DONE** — merged as PR #18 (9d48b8b) on 2026-12-17; post-merge V1 (recorded run from master), V2 negative controls, V3 dupskip sign-off and V4 Pages are pending.

spec: docs/superpowers/specs/2026-12-16-external-proof-audit-design.md

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Build `scripts/audit_external.py` and `scripts/render_audit_site.py`, the reviewed Beal inputs under `audits/`, and the `make audit*` targets, so one command re-checks OpenAI's Beal proof on `claude` and records the result.

**Architecture:** One stdlib script runs a family's audit in a fresh run directory: setup (fetch, `pristine/`, `sol/`, tool builds), then S0 and C1 to C13, each sandboxed step through one bwrap argv builder, writing `results.json` after every check. `--pins` and `--record` are modes of the same script. A second stdlib script renders recorded runs to static HTML and publishes `gh-pages` by `git commit-tree`.

**Tech Stack:** Python 3 standard library, `unittest` with fake tool binaries on `PATH`, ruff 0.17.4, pyright 1.1.411, bwrap 0.11.1, elan with v4.34.1 and v4.36.0.

## Global Constraints

- Work happens in a worktree `.worktrees/external-audit` on branch `feat/external-audit`; the PR is opened as a draft.
- Both scripts import only the Python standard library (R24); ruff's `C901` (complexity ≤ 10) applies, so checks are small functions.
- Unit tests never run real `lake`, `lean`, `bwrap`, `curl` or `git push`: each test puts fake executables in a temporary directory first on `PATH` and redirects `HOME` and the cache root to a temporary directory. A fake `bwrap` drops its arguments up to and including `--` and `exec`s the rest.
- Real Lean runs only inside the wrapper the script builds, never by hand, and never `lake` inside a copy of OpenAI's repo.
- Repo is public: no home path, hostname or token in any committed file.
- Every `git` call in tests and scripts strips `GIT_DIR`, `GIT_WORK_TREE`, `GIT_COMMON_DIR`, `GIT_INDEX_FILE`.
- Task gates run `make lint`, pyright on the touched Python files and `python3 -m unittest discover -s tests -p 'test_audit*.py'`; the orchestrator runs `make test` once after Task 13 (about 1000 s).
- Reference values (Measurements, verified 2026-12-17): Beal config `833ebaff…` / challenge `2e4ed8b5…`; FLT config `5a33a0d1…` / challenge `0e961f67…` (full hashes in Task 1); closure 925; Mathlib packages 9; Beal C12 counts 125,664, FLT 125,666.

## Verification

- `make test` passes (paste the `Ran N tests ... OK` line).
- `make audit-pins FAMILY=beal-385` prints closure 925 and the four config/challenge SHA-256s equal to `audits/beal-385/audit.json`.
- `make audit FAMILY=beal-385`, run in the background (about 4 to 5 h), ends `pass` with exit 0; all four export hashes match the references; con-leche/con-ron counts 125,664 and 125,666 (V1). Then `make audit-record RUN=<dir>` records it, and the operator reviews the `dupskip:` set into `expected_dupskips` (V3).
- The V2 negative controls each end `fail`, or for the record control, `audit-record` refuses; recorded in the PR body.
- Edge cases: an import-only module passes C10 with 0; a run killed by a timeout ends `error` (exit 3); a changed `audit.json` byte is refused by `audit-record`.

---

### Task 1: Reviewed inputs and config loading

```yaml-task
id: 1
description: Add audits/ inputs (audit.json, tools.json, targets, patch) and load_config with full and partial validation
role: executor
model: sonnet
tdd: required
requirements: [R22, R24]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
max_retries: 3
files_touched: [audits/beal-385/audit.json, audits/beal-385/Beal.targets.txt, audits/beal-385/FermatLastTheorem.targets.txt, audits/tools.json, audits/patches/lean4lean-dupskip.patch, scripts/audit_external.py, tests/test_audit_external.py, tests/ci_shards.json]
depends_on: []
```

**Files:** create the four `audits/` inputs; create both Python files; add `test_audit_external.py` to the `tooling-scripts` shard of `tests/ci_shards.json` (Task 12 adds `test_render_audit_site.py`).

- `audit.json` is the spec's Config example with real values: Beal `config_sha256` `833ebaffa7f2758208d61b980113f846d72e624d54b4797a7fc01c23966b74a7`, `challenge_sha256` `2e4ed8b5901ee6ae39be335874d5e455a0984dd2009f9e2dc7e397e3d90424a9`; FLT `5a33a0d1ef05119c9b4f33d108780faaa210800847b289296f1f5db299bc948f`, `0e961f67571a87990206274bfbbabd7b7c8a559b089b33cd29b3992a3abc8223`; reference export hashes as in the spec; `sanity_theorems` left as `[]` (Task 13 fills it); no `expected_dupskips` yet.
- Targets: copy `<scratch>/probe-d4/Beal.targets.txt` and `FermatLastTheorem.targets.txt` byte for byte (scratch is `/tmp/claude-1000/s/444920976748/scratchpad`).
- Patch: `<scratch>/probe-d4/lean4lean-dupskip.patch` with its `lean-toolchain` hunk removed (R14).
- `tools.json`: `{"leanprover/lean4:v4.34.1": {"lean4export": {"url": "https://github.com/leanprover/lean4export", "commit": "076e8e57707e813375e8f9da8bf989799ace9680"}, "lean4lean": {"url": "https://github.com/digama0/lean4lean", "commit": "0048ed71e784ecb5344de3c056cc415e8564f016", "patch": "audits/patches/lean4lean-dupskip.patch", "patch_sha256": "<sha256 of the committed patch>"}}}`.

**Interfaces — produces:** `class ConfigError(Exception)`; frozen dataclasses `Comparator` and `AuditConfig` mirroring every spec Config key (`expected_dupskips: tuple[str, ...] | None`); `load_config(path: Path, *, partial: bool = False) -> AuditConfig` raising `ConfigError` on a missing key, a non-hex hash, a `<64 hex>` placeholder (unless `partial`), or a bad `module_prefix`; `load_tools(path: Path, toolchain: str) -> dict`; `main(argv) -> int` returns 2 on `ConfigError`.

**Tests:** full config loads; each required key missing → `ConfigError`; placeholder refused full, accepted partial; partial needs only `family, repo, sha, subdir, module_prefix, closure_roots` and per comparator `name, config, challenge`; `main` exits 2; R24 test: `ast`-parse both scripts, every imported top-level module is in `sys.stdlib_module_names` (skip the second file until it exists).

### Task 2: Header parser and closure

```yaml-task
id: 2
description: Parse Lean module headers and compute the solution closure (R4, R5)
role: executor
model: sonnet
tdd: required
requirements: [R4, R5]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [1]
```

**Interfaces — produces:** `class SetupError(Exception)`; `@dataclass Header(imports: list[str], has_commands: bool)`; `parse_header(text: str) -> Header`: optional `module` line, then comments (`--` line and nested `/- -/`) and `import`, `public import`, `meta import`, `public meta import`, `import all` lines (one name per `import` keyword, per Lean v4.34.1 `Module.import`; the name may sit on the next line; `prelude`, misordered modifiers, `public`/`meta`/`all` without `module`, and `public import all` are refused), ending at the first other token; `has_commands` is true when anything but whitespace and comments follows. `compute_closure(src_root: Path, roots: list[str], prefix: str) -> dict[str, Header]` walks only `prefix` modules, raises `SetupError` on a top-level name outside `prefix, Mathlib, Init, Std, Lean`, a component not matching `[A-Za-z_][A-Za-z0-9_]*`, or a missing file.

**Tests:** each import form; multi-line imports; `import` inside a block comment ignored; foreign top-level refused; `Foo'` component refused; import-only module has `has_commands` False (copy the two real headers: `ProbeLaws`, `LocalLaws` from the spec's F1.1 row); a module with a `theorem` has True; closure of a three-file fixture tree.

### Task 3: Sandbox argv, process runner and S0

```yaml-task
id: 3
description: Build the R6 bwrap argv, run commands under /usr/bin/time -v with timeouts, and implement S0 (R6, R7, R19)
role: executor
model: sonnet
tdd: required
requirements: [R6, R7, R19]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [2]
```

**Interfaces — produces:**

- `bwrap_argv(*, run_dir: Path, tools_dir: Path, elan_dir: Path, writable: list[str], overlay_tree: str | None, tunables: bool, share_net: bool = False) -> list[str]`: exactly the spec's Sandbox block (`nice -n 10 bwrap --unshare-all --new-session --die-with-parent --clearenv --hostname audit`, `/usr` and `/etc/ld.so.cache`, `/etc/ssl` read-only, the `/bin /sbin /lib /lib64` symlinks, `--proc /proc --dev /dev`, tmpfs `/tmp /run /var`, `--dir /home/audit`, `~/.elan` at `/home/audit/.elan`, tools at `/tools`, run dir at `/w` read-only, each `writable` path (relative to the run dir) re-bound read-write at `/w/<path>`, `--overlay-src <run>/pristine/.lake/packages --tmp-overlay /w/<overlay_tree>/.lake/packages` when `overlay_tree`, the four `--setenv`s, `GLIBC_TUNABLES` only when `tunables`), ending in `--`.
- `@dataclass Proc(rc: int, out: str, err: str, peak_rss_kb: int | None, timed_out: bool, signal: int | None)`; `run(argv: list[str], *, timeout: float, cwd: Path | None = None) -> Proc`; `sandboxed(cmd: list[str], *, cwd_inside: str, **bwrap_kw) -> list[str]` prefixes `/usr/bin/time -v -o /tmp/time.txt`… and reads `Maximum resident set size` back (time file under a writable tmpfs, printed to stderr at the end by a `sh -c` wrapper).
- `check_s0(ctx) -> CheckResult` with `@dataclass CheckResult(id, name, status, seconds, peak_rss_kb, counts: dict, log: str, detail: str, reason: str, kernels: list | None = None)`; status in `pass|fail|error`.
- S0 probes per R7: `curl -sS -m5 -o /dev/null http://1.1.1.1/` exit 0 outside, 7 inside; abstract listener `@math-proofs-audit-<pid>` via `socket.AF_UNIX` with a leading NUL, connect from outside succeeds and from inside (`python3 -I -c` client) is refused; inside `lake --version` exit 0, `/run/docker.sock` absent, `uname -n` = `audit`, `env` names exactly `HOME PATH LANG GLIBC_TUNABLES PWD`. A missing probe binary is `error`.

**Tests:** argv contains every flag above and no host path after `--` except via binds; `tunables=False` drops `GLIBC_TUNABLES`; S0 fails for each wrong probe outcome (spec Testing S0 list) using fake `curl`, `uname`, `env`, `bwrap`; timeout → `timed_out`; a child killed by `SIGKILL` → `signal == 9`.

### Task 4: Workspace setup and tool builds

```yaml-task
id: 4
description: Create the run directory, fetch src, generate pristine/ and sol/, and build pinned tools into the keyed cache (R2, R8, R14)
role: executor
model: sonnet
tdd: required
requirements: [R2, R8, R14]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [3]
```

**Interfaces — produces:** `@dataclass Ctx(cfg, run_dir: Path, cache_root: Path, tools: dict[str, Path], closure: dict[str, Header], results: list[CheckResult], jobs: int | None, timeout_scale: float)`; `new_run_dir(cache_root, family) -> Path` (`runs/<family>/<UTC %Y%m%dT%H%M%SZ>`, refuses an existing one); `fetch_src(ctx)` (blobless sparse clone with `GIT_LFS_SKIP_SMUDGE=1`, `SetupError` unless `HEAD` is `sha`); `make_pristine(ctx)` (generated `lakefile.toml` with one `mathlib` require at `mathlib_rev`, `leanOptions`, a `ComparatorChallenges` lib for the copied challenges; `lean-toolchain`; copies the pinned challenges and `Sanity.lean`; runs `lake -f lakefile.toml update` and `lake exe cache get` outside the sandbox); `make_sol(ctx)` (closure files byte for byte, pristine's manifest, `lean-toolchain`, `lakefile.toml` with lib `AuditSolution`, `globs = ["<prefix>.+"]`); `build_tool(ctx, name) -> Path`: cache key `<cache>/audit-tools/<toolchain>/<name>-<commit>-<patch sha12 or none>/`, clone at commit outside, check the patch SHA-256 then `git apply`, write `lean-toolchain`, clone each `lake-manifest.json` package at its `rev` into `.lake/packages/<name>` outside, then `lake build` inside the sandbox with only that directory writable; reused while the key's directory has a `.built` stamp.

**Tests (fake `git`, `lake`):** every generated `lakefile.toml` exists and every recorded `lake` call has `-f lakefile.toml` (R2); no closure file under `pristine/` (R8); patch hash mismatch → `SetupError`; cache key reuse skips the build; `HEAD` mismatch → `SetupError`.

### Task 5: C1 challenge pins and C2 pristine Mathlib

```yaml-task
id: 5
description: Implement C1 (R3) and C2 (R9 first clause)
role: executor
model: sonnet
tdd: required
requirements: [R3, R9]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [4]
```

**Interfaces — produces:** `check_c1(ctx) -> CheckResult`, `check_c2(ctx) -> CheckResult`, `build_listing(pristine: Path) -> str` (size and mtime of every file under each `packages/*/.lake/build`, sorted), stored in `ctx` for C13. C1 per R3 (regular file via `os.lstat`, SHA-256, challenge header imports via `parse_header`, config JSON keys). C2 per R9: package count equals `mathlib_packages`, each package rev equals the audited manifest's entry of the same name, `git -C <pkg> status --porcelain` exit 0 and empty, listing non-empty.

**Tests:** spec Testing C1 and C2 lists, each a failing case, plus one passing fixture.

### Task 6: C3 challenge build and export, C4 sanity

```yaml-task
id: 6
description: Implement C3 and C4 with both print-axioms forms and reference-hash attestation (R10, R11 challenge half)
role: executor
model: sonnet
tdd: required
requirements: [R10, R11]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [5]
```

**Interfaces — produces:** `parse_axioms(out: str) -> dict[str, frozenset[str]] | None` reading `'<n>' depends on axioms: [a, b]` and `'<n>' does not depend on any axioms` (empty set), `None` on any other non-blank line; `export_stats(path: Path) -> dict[str, int]` streaming NDJSON, counting the first key of each record (`thm`, `def`, `inductive`, `opaque`, `quot`, `axiom`) and collecting theorem names with values for a given name set; `attest(sha: str, ref: str | None) -> str` → `match` / `mismatch` / `unattested`; `append_export_hash(ctx, path)` writes `exports.sha256`. C3 writable: `pristine/.lake/build`, `pristine/.lake/config`, `exports/challenge`. C4 writable: `pristine/.lake/build`, `pristine/.lake/config`; it also refuses `example` or `axiom` commands in `Sanity.lean` and requires its `theorem` names to equal `sanity_theorems`.

**Tests:** `does not depend on any axioms` → empty set → pass; `sorryAx` → fail; missing result → fail; extra line → fail; mismatch reference → C3 fail; absent → `unattested`; zero-declaration export → fail; warning other than ``declaration uses `sorry` `` → fail.

### Task 7: Prep step, C5 build and manifest, C6 scan

```yaml-task
id: 7
description: Implement the trusted prep step, C5 with manifest.txt and the path charset rule, and C6 (R16, R26)
role: executor
model: sonnet
tdd: required
requirements: [R16, R26]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [6]
```

**Interfaces — produces:** `prep_sol(ctx)` (`lake -f lakefile.toml env true`, writable `sol/.lake/config` only); `check_c5(ctx)` (writable `sol/.lake/build` only; `lake build --wfail AuditSolution`; built `.olean` set equals the closure; size equals `expected_modules`; any path outside `[A-Za-z0-9_./-]` fails; writes `manifest.txt` as `<sha256>  <path>` lines sorted by path); `verify_manifest(ctx) -> str | None` (None when `sol/.lake/build` re-hashes equal); `check_c6(ctx)` counts the spec's tokens in the closure, status always `pass` with `counts`.

**Tests:** 924 built modules → fail; a path with a space or newline → fail; manifest lists one `.olean` per module; a file changed after C5 → `verify_manifest` names it; C6 never fails.

### Task 8: C7, C9, C10

```yaml-task
id: 8
description: Implement C7 corroboration, C9 leanchecker --fresh and C10 patched lean4lean with replay sets (R12, R13, R17 workers)
role: executor
model: sonnet
tdd: required
requirements: [R12, R13, R17]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [7]
```

**Interfaces — produces:** `check_c7`, `check_c9`, `check_c10`; each first calls `verify_manifest` (a mismatch is `fail`) and runs with no writable bind. C9: `leanchecker -v --fresh <solution_module>` per comparator under `lake env`, requires `replaying <m> with --fresh`. C10: `workers(jobs) = max(1, min(os.cpu_count(), MemAvailable // 8 GiB, jobs or ∞))` recorded in `counts["workers"]`; per closure module `lean4lean -v <m>` under `lake env`; last output line must be `checked <n> declarations`, n ≥ 1 unless `closure[m].has_commands` is False; union of `replaying <x>` lines equals the closure; `dupskip: skipped identical duplicate <name>` names collected, equal to `expected_dupskips` when set.

**Tests:** spec Testing C10 list (import-only 0 passes, declaring module 0 fails, an earlier forged `checked` line ignored, short replay set fails, dupskip mismatch fails); C9 without its line fails; C7 parses both forms.

### Task 9: C11 solution export and C12 comparator

```yaml-task
id: 9
description: Implement C11 and C12 inside the wrapper with the generated config and count cross-check (R11 solution half, R15)
role: executor
model: sonnet
tdd: required
requirements: [R11, R15]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [8]
```

**Interfaces — produces:** `check_c11` (writable `exports/solution` only; lean4export with the comparator's targets; `export_stats`; every pinned theorem with a value; `axiom` records only the three; `attest`); `comparator_config(cmp, v436_bin: str) -> dict` (pinned config plus `external_kernels` for Lean paranoid, nanoda, con-leche, con-ron using `/home/audit/.elan/toolchains/leanprover--lean4---v4.36.0/bin/` paths; copy the shape from `<scratch>/probe-d4/Beal.cmp.json`); `check_c12` (challenge export SHA-256 equals C3's before starting; `lake comparator --inadvisably-no-sandbox --challenge-from-export … --solution-from-export …` with cwd `/w/cmp`, `tunables=False`; requires the five `… kernel accepts the solution` lines, `Your solution is okay!`, exit 0; con-leche and con-ron `accepted <n> declarations` equal each other and `thm+def+inductive+opaque+axiom` of the C11 export; comparator exit 2 → `error`; one `kernels` entry per kernel).

**Tests:** fake comparator output from `<scratch>/probe-d4/c14.log` passes with count 125664 against matching stats; a missing kernel line, unequal counts, a challenge hash changed after C3 (fails before the comparator runs), exit 2 → `error`.

### Task 10: C13, runner, verdicts and `results.json`

```yaml-task
id: 10
description: Implement C13, the check sequence, --checks closure, timeouts, error/fail verdicts, exit codes and progressive results.json (R1, R9, R17, R18, R25)
role: executor
model: sonnet
tdd: required
requirements: [R1, R9, R17, R18, R25]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [9]
```

**Interfaces — produces:** `check_c13`; `CHECKS` (ordered ids S0, C1–C7, C9–C13); `plan_checks(requested: set[str] | None) -> list[str]` (S0 and C1–C4 always first; C5 for C7/C9/C10/C11, C11 for C12, C5 for C13); `timeout_for(ctx, cid) -> float` (3 or `--timeout-scale` × last recorded pass seconds × its workers ÷ this run's, else 6 h; from the newest `docs/audits/<family>/runs/*/results.json` with `verdict: pass`); `verdict(results, partial) -> str`; `write_results(ctx, verdict)` atomically (temp file + `os.replace`) after every check, with the spec's Evidence fields plus `inputs` (git blob SHAs via `git hash-object`) and `tree_clean`; S0, C1 or C2 not `pass` stops the run; `main` flags `--family`, `--checks`, `--jobs`, `--timeout-scale`; exit 0/1/2/3 per R1.

**Tests:** spec Testing verdict list; `--checks C12` runs S0, C1–C5, C11, C12 in order; `results.json` shows `running` mid-run; timeout scaling arithmetic; a timeout → `error` and exit 3; a fail and an error → `fail`.

### Task 11: `--pins` and `--record`

```yaml-task
id: 11
description: Implement audit-pins on a partial config with draft targets, and audit-record with input attestation and redaction (R20, R22)
role: executor
model: sonnet
tdd: required
requirements: [R20, R22]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/audit_external.py tests/test_audit_external.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/audit_external.py, tests/test_audit_external.py]
depends_on: [10]
```

**Interfaces — produces:** `pins(ctx) -> int` (S0, fetch, closure only; prints `closure: <n>` and per comparator `<name> config_sha256 <hex>` / `challenge_sha256 <hex>`; writes `audits/<family>/<name>.targets.txt.draft` when the comparator has no `targets`: `theorem_names`, `propext Classical.choice Quot.sound`, and v4.36.0's `builtinTargets` and `primitiveTargets` names, read from `~/.elan/toolchains/leanprover--lean4---v4.36.0/src/lean/lake/Lake/CLI/Check.lean`); `record(run_dir: Path, repo: Path) -> int` implementing R20 exactly: refusals (`running`, `partial`, `tree_clean` false, any `inputs` blob ≠ `git rev-parse origin/master:<path>`, existing target), the 1 MiB cap, `$HOME` → `~`, run dir → `<run>`, hostname → `<host>` with `(?<![\w/-])<host>(?![\w-])`, and the omissions and substitutions R20 lists (C12 vocabulary regexes exactly as R20).

**Tests:** spec Testing recording list; the recorded run has no `logs/C5.log`, `C7`, `C9`, `C10` or `C11` log and those checks' `log` field in the recorded `results.json` is `null` (N7); `/tmp/claude-1000` untouched by the hostname scrub; partial config with placeholders accepted by `pins`; draft targets contains `Nat.add` and the theorem name.

### Task 12: Site renderer and `gh-pages` publish

```yaml-task
id: 12
description: Render recorded runs to escaped static HTML and publish gh-pages via commit-tree and update-ref (R21)
role: executor
model: sonnet
tdd: required
requirements: [R21, R24]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: pyright scripts/render_audit_site.py tests/test_render_audit_site.py
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_render_audit_site.py'
    exit_code: 0
max_retries: 3
files_touched: [scripts/render_audit_site.py, tests/test_render_audit_site.py, tests/ci_shards.json]
depends_on: [11]
```

**Interfaces — produces:** `render(audits_dir: Path, out: Path, blob_of: Callable[[str], str | None]) -> None` (`index.html` one row per family; a family page per spec Site; every string through `html.escape`; `.nojekyll`; labels "Mathlib unattested", "could not complete", "inputs not reviewed"; explains the sandbox warning); `publish(repo: Path, remote: str = "origin") -> int` (`git archive origin/master docs/audits` into a temp dir, `render`, `git hash-object -w`/`mktree` or a temp index with `GIT_INDEX_FILE` to build the tree, `git commit-tree` with the current `refs/heads/gh-pages` as parent when it exists, `git update-ref refs/heads/gh-pages <sha>`, `git push <remote> <sha>:refs/heads/gh-pages`); `main` with subcommands `render` and `publish`.

**Tests:** `<script>` in every field is escaped; `.nojekyll` written; labels appear; `publish` against a temporary repo with a local bare remote creates `gh-pages` with the rendered tree and a second publish has the first as parent; nothing is checked out.

### Task 13: Make targets, stage 1, CLAUDE.md and `Sanity.lean`

```yaml-task
id: 13
description: Add make audit targets, the stage-1 Sanity.lean exemption, CLAUDE.md layout lines, and write and check audits/beal-385/Sanity.lean (R10, R23)
role: executor
model: sonnet
tdd: required
requirements: [R10, R23]
acceptance:
  - cmd: make lint
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_check_project_readmes.py'
    exit_code: 0
  - cmd: python3 -m unittest discover -s tests -p 'test_audit*.py'
    exit_code: 0
  - cmd: python3 scripts/check_project_readmes.py
    exit_code: 0
max_retries: 3
files_touched: [Makefile, scripts/check_project_readmes.py, tests/test_check_project_readmes.py, CLAUDE.md, audits/beal-385/Sanity.lean, audits/beal-385/audit.json]
depends_on: [12]
```

**Files:**

- `Makefile`: `audit` (`python3 scripts/audit_external.py --family $(FAMILY)`), `audit-pins`, `audit-record RUN=`, `audit-site`, `audit-prune` (keep newest three per family under `~/.cache/math-proofs/audit/runs/`), all `$(NOGIT)`, added to `.PHONY`.
- `check_project_readmes.py`: orphan exemption for paths matching `audits/*/Sanity.lean` (glob via `fnmatch`), with a test that `audits/x/Sanity.lean` is exempt and `audits/x/Other.lean` is not.
- `CLAUDE.md` layout: `audits/`, the two scripts (stay under 30,000 bytes).
- `Sanity.lean`: read `~/.claude/standards/lean.md` first. Imports `ComparatorChallenges.Beal`, `ComparatorChallenges.FermatLastTheorem` and Mathlib; holds every theorem R10 lists, named, no `example`, `sorry`, `native_decide` or `axiom`, then one `#print axioms` per theorem; write the hand copy of `bealConjecture` ourselves, as a restatement of the definition read from `<scratch>/oai/src/lean/ComparatorChallenges/Beal.lean` (no file or block of the audited repo is copied into the tree, N1). Fill `sanity_theorems` in `audit.json` with the declared names.

**Check `Sanity.lean` for real (orchestrator-visible step):** `python3 scripts/audit_external.py --family beal-385 --checks C4` in the background; read `results.json`: S0 and C1 to C4 must be `pass` (verdict `partial`, exit 1 is expected). Iterate on the proofs until C4 passes.

## Orchestrator steps after Task 13

- [ ] `make test` (paste `Ran N tests ... OK`).
- [ ] `make audit-pins FAMILY=beal-385`: closure 925 and the four hashes equal `audit.json`.
- [ ] Open the draft PR (`gh pr create --draft`), watch CI to green.
- [ ] Run `make audit FAMILY=beal-385` in the background; on `pass`, run V2's controls in scratch copies and record their verdicts in the PR body; show the operator the `dupskip:` set (V3) and add the approved set as `expected_dupskips`.
- [ ] `make audit-record` after merge (it requires the inputs on `origin/master`), then `make audit-site`; the operator enables Pages (V4).
- [ ] Phase 3 (`finishing-a-development-branch`), then `gh pr ready`.

## Non-goal check

Reviewer (fresh subagent, `nongoal-check.md`), 2026-12-17: CLEAR 5, CONFLICT 0, UNCLEAR 2.

- **N1 UNCLEAR:** "Task 13 says to 'copy the hand copy of `bealConjecture` from `<scratch>/oai/src/lean/ComparatorChallenges/Beal.lean`' into the tracked `Sanity.lean` … if N1 also bans audited Lean content, it is a CONFLICT." Resolution: plan revised. Before: "copy the hand copy of `bealConjecture` from `<scratch>/oai/src/lean/ComparatorChallenges/Beal.lean`." After: "write the hand copy of `bealConjecture` ourselves, as a restatement of the definition read from `<scratch>/oai/src/lean/ComparatorChallenges/Beal.lean` (no file or block of the audited repo is copied into the tree, N1)."
- **N7 UNCLEAR:** "The plan never says that the logs of C5, C7, C9, C10 and C11 are dropped. Task 11 should name that omission and test it." Resolution: plan revised. Before: "**Tests:** spec Testing recording list;" After: "**Tests:** spec Testing recording list; the recorded run has no `logs/C5.log`, `C7`, `C9`, `C10` or `C11` log and those checks' `log` field in the recorded `results.json` is `null` (N7);"
- N2 to N6: CLEAR.
