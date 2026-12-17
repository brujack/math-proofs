# External proof audit: re-checking a published Lean proof on our own machine

- **Date:** 2026-12-16
- **Status:** Draft
- **Related:** ADR-0004 (the proof-integrity gate), ADR-0005 (the statement-fidelity gate), ADR-0003 (no workflow holds a write token), memory `math-proofs-axiom-check-needs-replay-and-out-of-band-collection`

## Problem

On 2026-12-14 OpenAI published a Lean proof of Beal's conjecture, with Fermat's Last Theorem deduced from it, in `openai/math` (family 385, commit `d8a83e95f2784780115951f4e26343f0de305676`). Andrew Sutherland (MIT) ran a suite of independent checks on a 192-core AWS machine and published the results at `https://math.mit.edu/~drew/beal/`. OpenAI has published other families in the same format (abc, the extended Riemann hypothesis and others), each with a comparator challenge, and more are expected.

The operator wants to re-run that suite on our own machine, `claude` (Threadripper 3960X, 48 threads, 247 GiB), add our own statement checks, and publish the results. The operator's decisions (2026-12-16):

- A reusable audit tool, with Beal as its first run (not a one-off record, and not a mode of `make fidelity` or `make check-proofs`).
- The write-up lives in the repo and as a static site on GitHub Pages, served from a `gh-pages` branch that a stdlib renderer fills; no workflow deploys it.
- Checker tools: the binaries bundled with the Lean v4.36.0 toolchain where they exist, the rest built from pinned commits.
- Each family carries operator-reviewed sanity and hypothesis-counterexample theorems against its challenge.

## Measurements (2026-12-16, one-off run in a scratch workspace on `claude`)

All on `openai/math@d8a83e9`, Lean v4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

| What                                                                    | Result                                                                                                                                               | Population                                                                                                                   |
| ----------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------- |
| Import closure of `OAI.NumberTheory.Beal.{GCD,FermatLastTheorem,Main}`  | 925 modules, 176,218 lines; external imports only `Mathlib` (681) and `Lean` (7)                                                                     | the three solution modules' transitive OAI imports, by a header regex; Sutherland's page reports the same 925 and 176,218    |
| Revisions after `lake update` of a Mathlib-only `lakefile.toml`         | Mathlib and its 8 dependencies equal the revs in OpenAI's `lake-manifest.json`                                                                       | our workspace's manifest against theirs                                                                                      |
| `lake build --wfail` of the 925 modules, inside bwrap with no network   | pass, 0 warnings, 5 min 40 s wall                                                                                                                    | this machine, Mathlib from the cache, other sessions idle-ish                                                                |
| `#print axioms` from a separate file importing the two solution modules | both theorems: `[propext, Classical.choice, Quot.sound]`                                                                                             | `BealConjecture.beal_conjecture`, `OAI.NumberTheory.Beal.fermatLastTheorem`                                                  |
| `leanchecker --fresh OAI.NumberTheory.Beal.FermatLastTheorem`           | exit 0, 22 min 24 s, single-threaded, about 5.6 GiB resident at 7 min                                                                                | one module, which imports `GCD`, so it covers both theorems; Sutherland's comparable single replay took 12 min 39 s on Zen 5 |
| Source scan of the closure                                              | no `native_decide`, `implemented_by`, `extern`, `axiom`, `sorry`, `ofReduceBool`, `skipKernelTC`; 24 `decide +kernel`; one `admit` hit, in a comment | the 925 copied files                                                                                                         |
| `/usr/bin/time -v` around `bwrap`                                       | reported 7.7 MB peak RSS                                                                                                                             | the bwrap process, not the checker: the figure is wrong, so `time` must run inside the sandbox                               |

Two facts found on the way shape the design:

- OpenAI's `lean/lakefile.lean` contains a `run_cmd` that runs `git clone` and `git apply` while Lake elaborates the configuration, before any target is chosen. Any `lake` command in their checkout runs it, `lake exe cache get` included. The audit never runs their lakefile; it builds a copy of the closure under a generated `lakefile.toml`.
- Lake v4.34.1 refuses a module imported by a library root when no library's globs cover it, so the generated library globs `OAI.+` over the copied closure.

## Design

### Units

| Unit                                                        | Does                                                             | Depends on                                                          |
| ----------------------------------------------------------- | ---------------------------------------------------------------- | ------------------------------------------------------------------- |
| `scripts/audit_external.py`                                 | runs one family's audit: workspace, checks, evidence             | `audits/<family>/audit.json`, `audits/tools.json`, bwrap, elan, git |
| `scripts/render_audit_site.py`                              | turns every `results.json` under `docs/audits/` into static HTML | the evidence directories only                                       |
| `audits/<family>/audit.json`, `audits/<family>/Sanity.lean` | the reviewed inputs of one family                                | nothing                                                             |
| `audits/tools.json`                                         | pins of the tools built from source                              | nothing                                                             |
| `make audit FAMILY=<f>`, `make audit-site`                  | entry points                                                     | the two scripts                                                     |

Both scripts are Python stdlib only, like `worker/`.

### Config

`audits/<family>/audit.json`:

```json
{
  "family": "beal-385",
  "repo": "https://github.com/openai/math.git",
  "sha": "d8a83e95f2784780115951f4e26343f0de305676",
  "subdir": "lean",
  "toolchain": "leanprover/lean4:v4.34.1",
  "mathlib_rev": "d13f23b723b8a846827a245b89c10fc7d3f11612",
  "lean_options": { "autoImplicit": false },
  "solution_modules": [
    "OAI.NumberTheory.Beal.GCD",
    "OAI.NumberTheory.Beal.FermatLastTheorem"
  ],
  "comparator_configs": [
    "ComparatorChallenges/Beal.json",
    "ComparatorChallenges/FermatLastTheorem.json"
  ],
  "sanity": "audits/beal-385/Sanity.lean"
}
```

`toolchain` and `mathlib_rev` are assertions: the run fails if their `lean-toolchain` or `lake-manifest.json` differs. `lean_options` replaces their `lakefile.lean` options, which are code and never evaluated; a change to it, or to `Sanity.lean`, is a reviewed change like a challenge.

`Sanity.lean` imports only the challenge modules and Mathlib, and holds named theorems, never `example`s. For Beal: `2^3 + 2^3 = 2^4` satisfies the hypotheses and has gcd 2; and one counterexample per hypothesis class: with an exponent of 2, `3^2 + 4^2 = 5^2` has gcd 1; with a zero base, `0^3 + 1^3 = 1^3` has gcd 1. Each counterexample is stated as the negation of `bealConjecture` with that hypothesis dropped.

`audits/tools.json` pins `lean4export`, `comparator` and `lean4lean`: repository URL, 40-hex commit, and the toolchain to build with.

### Workspace

`~/.cache/math-proofs/audit/<family>-<sha12>/`, outside the repo.

1. **Fetch.** `git clone --filter=blob:none --no-checkout`, sparse checkout of `<subdir>`, checkout of `sha`; fail unless `git rev-parse HEAD` equals `sha`. Only git runs.
2. **Closure.** Parse the import header of each solution module (lines before the first non-import, non-comment command) and follow `OAI.*` imports transitively. Fail if any import's top-level name is not `OAI`, `Mathlib`, `Init`, `Std` or `Lean`. Copy every closure file byte for byte, and write `manifest.txt`: one `<sha256>  <path>` line per file, sorted.
3. **Lake files.** Copy their `lean-toolchain`. Generate `lakefile.toml`: one `mathlib` require at `mathlib_rev`, `leanOptions` from `lean_options`, library `AuditSolution` with `globs = ["OAI.+"]`, library `AuditChallenge` over the challenge modules named in the comparator configs, and library `AuditSanity` over `Sanity.lean`.
4. **Dependencies.** `lake update` and the Mathlib cache download, with network, outside the sandbox: they run only Mathlib's code, which the repo already trusts. Then every package in our `lake-manifest.json` must have the same rev as theirs, and `git status --porcelain` must be empty in every `.lake/packages/*` checkout.

### Sandbox

One wrapper runs every step that executes code from the audited repo: `bwrap --ro-bind / / --tmpfs /tmp --tmpfs $HOME --ro-bind $HOME/.elan $HOME/.elan --bind <workspace> <workspace> --dev /dev --proc /proc --unshare-net --unshare-pid --die-with-parent`, with the four `GIT_*` variables unset and `GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1` (OpenAI's README). The tools directory is bound read-only too. Each run starts by running a network probe inside the wrapper; a probe that connects aborts the run. Each check's command runs as `/usr/bin/time -v <cmd>` inside the wrapper, so the peak RSS recorded is the checker's.

### Checks

Run in this order. C8 to C15 run one at a time: running the export checks together exhausted memory on Sutherland's machine.

| Id  | Check                                                                                                                                               | Pass                                                                                                                   |
| --- | --------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------- |
| C1  | `lake build --wfail AuditSolution` (audited toolchain)                                                                                              | exit 0, and the set of built `.olean` modules equals the closure                                                       |
| C2  | source scan for `axiom`, `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `ofReduceBool`, `skipKernelTC`, `run_cmd`, `decide +kernel` | information only, counts per token                                                                                     |
| C3  | a generated file importing the solution modules, `#print axioms` for each comparator theorem                                                        | each theorem's axioms are a subset of `{propext, Classical.choice, Quot.sound}` and of the config's `permitted_axioms` |
| C4  | `leanchecker <module>` for every closure module, 24 in parallel                                                                                     | every module exits 0                                                                                                   |
| C5  | `leanchecker --fresh <module>` for each solution module                                                                                             | exit 0                                                                                                                 |
| C6  | lean4lean replay of every closure module                                                                                                            | every module accepted                                                                                                  |
| C7  | lean4export of the challenge and of the solution, per comparator config                                                                             | both files written; SHA-256 of each recorded                                                                           |
| C8  | nanoda on each solution export                                                                                                                      | exit 0                                                                                                                 |
| C9  | con-leche on each solution export                                                                                                                   | exit 0                                                                                                                 |
| C10 | con-ron on each solution export                                                                                                                     | exit 0                                                                                                                 |
| C11 | v4.36.0 `leanchecker --from-export` on each solution export                                                                                         | exit 0                                                                                                                 |
| C12 | `leanchecker-paranoid` on each solution export                                                                                                      | exit 0                                                                                                                 |
| C13 | con-leche `--compare` and con-ron `--compare`, challenge export against solution export                                                             | exit 0 each                                                                                                            |
| C14 | `lake comparator` (v4.36.0) per comparator config, with paranoid, nanoda, con-leche and con-ron as external kernels                                 | output contains `Your solution is okay!` and exit 0                                                                    |
| C15 | standalone comparator from `tools.json`, run with OpenAI's own config file                                                                          | output contains `Your solution is okay!` and exit 0                                                                    |
| C16 | `lake build --wfail AuditSanity` with no OAI module on the import path                                                                              | exit 0                                                                                                                 |

A check whose tool is missing or cannot start is FAIL, never skipped. The verdict is PASS only when every check except C2 passes.

### Evidence

Each run appends `docs/audits/<family>/runs/<UTC timestamp, %Y%m%dT%H%M%SZ>/`; nothing in an earlier run directory is rewritten. It holds:

- `results.json`: `family`, `repo`, `sha`, `toolchain`, `mathlib_rev`, `machine` (CPU model, threads, `MemTotal`, kernel release), `tools` (name, version, path, SHA-256 of each binary), `started`, `finished`, `checks` (each: `id`, `name`, `status` of `pass`/`fail`/`info`, `seconds`, `peak_rss_kb`, `log`, `detail`), `verdict`.
- `manifest.txt` and `exports.sha256`.
- `logs/<id>.log`. A log over 5 MB keeps its first and last 2,000 lines with the line `[... <n> lines cut ...]` between them.

Exports are not committed. The latest run of a family is the greatest directory name.

### Site

`render_audit_site.py <out-dir>` writes `index.html` (one row per family: latest verdict, date, machine, total time) and `<family>.html` (the check table with times, peak memory and log links, the statements, the manifest and export hashes, the run history), and copies the logs. Every value from a `results.json` passes through `html.escape`. `make audit-site` renders into a temporary directory and commits the output to the `gh-pages` branch through a separate worktree; the agent pushes `gh-pages`, never `master`. The operator enables Pages once (Settings, Pages, branch `gh-pages`).

### Tool builds

`audit_external.py --build-tools` clones each `tools.json` entry at its commit into `~/.cache/math-proofs/audit-tools/<toolchain>/<name>/`, runs `lake build` with network (dependency fetch), and records the binary path and SHA-256. A built tool whose recorded commit differs from `tools.json` is rebuilt.

### Errors

Every failure prints `audit: <family>: <check id or step>: <reason>` to stderr. A setup failure (fetch, closure, revisions, network probe) writes a run directory with `verdict: fail` and the failing step, and runs no checks. Exit codes: 0 PASS, 1 FAIL, 2 bad config.

### Repo integration

- Stage 1's orphan rule exempts `audits/*/Sanity.lean`, the way it exempts `tests/fixtures/`.
- `tests/test_audit_external.py` and `tests/test_render_audit_site.py` join the `tooling-scripts` shard.
- CLAUDE.md's layout gains `audits/` and the two scripts; the audit itself never runs in CI.

## Testing

Unit tests with fake tool binaries on `PATH` (shell scripts printing fixed output and exiting with a set code), no Lean:

- header parsing: imports across lines, an `import` inside a comment ignored, an `import Foo` refused;
- revision mismatch and a dirty package checkout each fail setup;
- each check maps exit 0 to pass and non-zero, a missing binary and a missing `Your solution is okay!` to fail;
- verdict: one failing check gives FAIL, an `info` check never does;
- a fake `curl` that connects aborts the run before C1;
- log truncation at the 5 MB boundary;
- the renderer escapes `<script>` in every field.

## Requirements

- **R1.** `scripts/audit_external.py` exits 0 when every check C1 and C3 to C16 passes, 1 when any fails, and 2 on an invalid `audit.json`.
- **R2.** The audit never executes the audited repo's `lakefile.lean`: the workspace's only Lake configuration is a generated `lakefile.toml` with a single `mathlib` require at the config's `mathlib_rev`.
- **R3.** Setup fails when the audited `lean-toolchain` differs from the config's `toolchain`, when any package rev in the workspace manifest differs from the audited `lake-manifest.json`, or when any `.lake/packages/*` checkout has a non-empty `git status --porcelain`.
- **R4.** Setup fails when the import closure of the solution modules reaches a top-level module name other than `OAI`, `Mathlib`, `Init`, `Std` or `Lean`.
- **R5.** Every check that runs code from the audited repo runs inside bwrap with `--unshare-net`, `$HOME` replaced by a tmpfs and `~/.elan` bound read-only, and a run aborts before C1 when a network probe inside the sandbox connects.
- **R6.** Peak RSS for each check is measured by `/usr/bin/time -v` running inside the sandbox.
- **R7.** C3 passes only when each comparator theorem's axioms, printed from a generated file outside the audited sources, are a subset of `{propext, Classical.choice, Quot.sound}` and of the config's `permitted_axioms`.
- **R8.** C8 to C15 run sequentially, never two at once.
- **R9.** A check whose tool is missing or cannot start is recorded as `fail`, never as skipped.
- **R10.** Each run writes a new directory `docs/audits/<family>/runs/<%Y%m%dT%H%M%SZ>/` containing `results.json`, `manifest.txt`, `exports.sha256` and `logs/`, and modifies no earlier run directory.
- **R11.** A log over 5 MB is kept as its first and last 2,000 lines joined by the line `[... <n> lines cut ...]`.
- **R12.** `scripts/render_audit_site.py` passes every value read from a `results.json` through `html.escape`.
- **R13.** `make audit-site` commits the rendered site to the `gh-pages` branch only; no workflow file is added or changed.
- **R14.** Stage 1's orphan rule exempts files matching `audits/*/Sanity.lean`.
- **R15.** `audits/beal-385/Sanity.lean` holds named theorems (no `example`) for `2^3 + 2^3 = 2^4` with gcd 2, and for the failure of the conclusion when an exponent is 2 (`3^2 + 4^2 = 5^2`) and when a base is 0 (`0^3 + 1^3 = 1^3`).
- **R16.** Both scripts import only the Python standard library.
- **V1.** A full Beal run (`make audit FAMILY=beal-385`) on `claude` ends PASS, its run directory is committed, and its times are recorded.
- **V2.** In a scratch copy of the Beal workspace, one closure module made to use `axiom cheat : False`: C3 fails and C14 and C15 refuse.
- **V3.** After the operator enables Pages, `https://brujack.github.io/math-proofs/` shows the Beal page.
- **N1.** No `.lean` file from the audited repo is tracked in this repo.
- **N2.** No GitHub workflow runs the audit or deploys the site.
- **N3.** The audit does not change `lakefile.toml`, `lake-manifest.json` or `lean-toolchain` of this repo.
- **N4.** No export file (`*.ndjson`, `*.ndjson.zst`) is committed.

## Multi-Lens Review

Reviewed at commit: `5038a55` (spec as first committed; round 1, four independent reviewers)

### Goal-Fit

Finding: Worth building; premises verified (closure 924/925 modules, external imports only Mathlib and Lean; `run_cmd` at `lakefile.lean:307`; 428 of 457 OpenAI comparator configs have Mathlib-only closures, the other 29 import `PrimeNumberTheoremAnd` or `StrongPNT` and are refused by R4). Defects: (1) the design drops Sutherland's independence checks (pristine Mathlib, byte-identity, `con-leche --olean --compare`), and R3's porcelain check is blind to Mathlib's gitignored `.lake/build`, which C1's sandbox can write; (2) C16 likely always fails, since `Sanity.lean` imports challenge modules containing `sorry` under `--wfail`; (3) C3, C4, C6, C7 pass on empty output; Sutherland's four export SHA-256s are a pinnable reproduction check; (4) C8-C12 duplicate C14's external kernels, about 2.8 h extra here; (5) the run-history column changes no decision.
Assumption: `lake build --wfail AuditSanity` passes although it imports challenge modules that log `sorry` warnings; settle by building a two-file challenge plus trivial `Sanity.lean` against Mathlib `d13f23b` with `--wfail`, cold and warm.
Disposition:

### Ergonomics

Finding: (1) Blocker, measured: `lake comparator` starts its own bwrap and nested bwrap fails on `claude` (`apparmor_restrict_unprivileged_userns=1`, "No permissions to create a new namespace"), so C14 and probably C15 always FAIL; `scripts/fidelity.sh` runs comparator unwrapped; C14 also needs `--challenge-from-export`/`--solution-from-export`, else v4.36 Lake rebuilds a v4.34.1 workspace. (2) No resume or re-run rule for a multi-hour suite; existing workspace behaviour unspecified. (3) Evidence written into whichever checkout runs it; failed runs need hand cleanup; 5 MB threshold inconsistent with the truncated output size; renderer reads the working tree, not master. (4) C4's fixed 24-way parallelism ignores `tests/lean_pool.py` sizing on a shared box. (5) `OAI` hard-coded; `tools.json` one toolchain per tool; state why lean4lean and lean4export are built from source although v4.36.0 bundles them. (6) Empty-output passes in C3, C4, C6, C7.
Assumption: v4.36.0's bundled checkers accept a v4.34.1 lean4export export; settle by exporting a core-only module with the pinned lean4export and running v4.36 `leanchecker --from-export` and `nanoda_bin` on it (Sutherland's page reports this combination passing).
Disposition:

### Risk

Finding: (1) Critical, verified by probe: the sandbox does not contain the audited code. `--ro-bind / /` leaves unix sockets connectable (`/run/docker.sock` writable, operator in group `docker`; ssh-agent, dbus, gnupg sockets) and the environment is inherited (`SSH_AUTH_SOCK`, `CLAUDE_CODE_MESSAGING_TOKEN`, `ANSIBLE_VAULT_PASSWORD_FILE`); the IP-only probe passes. Fix: `--clearenv`, bind only `/usr`, `/lib*`, `/etc`, tmpfs `/run`, `--new-session`, probe `docker.sock`, sandbox `--build-tools`. (2) High: the writable workspace lets C1's elaborators rewrite challenge, configs, `Sanity.lean`, `lakefile.toml` and Mathlib before later checks; Lake prefers a planted `lakefile.lean` over `lakefile.toml` (v4.34.1 `Lake/Load/Package.lean:112-115`); a reused workspace then runs `lake update` outside the sandbox on tampered files. (3) High: empty-output passes in C3-C12. (4) Medium: 918 of 925 files start with `module` and use `public import`, `meta import`, `import all`; the specified header rule stops at `module`. (5) Medium: `/usr/bin/time -v` and absolute tool paths put `/home/bruce` into committed public logs. (6) Low: push `gh-pages` with a literal refspec.
Assumption: lean4export, lean4lean and leanchecker load proof bodies from `.olean.private` for module-system files (918 of 925); if only the public level loads, every replay checks statements only. Settle by counting `OAI.*` theorem records with values in one export, and a negative control with a private axiom in a `module` file.
Disposition:

### Adversarial Spec Review (comparison/judge design)

Finding: (1) Load-bearing: C1 runs audited build-time code in a writable workspace before C13-C15 compare statements, reversing the repo's rule that fidelity runs before build; a rewritten challenge (`bealConjecture := True`) passes every check. Fix: build and export the challenge in a separate read-only tree first, re-check hashes after every sandboxed step, add a V-test whose `elab` writes the challenge. (2) The challenge is trusted as fetched: no pinned hash, no operator review, no import rule. (3) C16 is decorative (no theorem mentions `bealConjecture`) and per-hypothesis coverage is wrong: one counterexample per hypothesis, each breaking only that one (x=2: `7^2+2^5=3^4`; y=2: `2^5+7^2=3^4`; z=2: `1^3+2^3=3^2`; A=0: `0^3+1^3=1^3`; B=0: `1^3+0^3=1^3`; `C ≠ 0` is redundant); tie them to the challenge with `bealConjecture ↔ <hand copy> := Iff.rfl`; FLT has none. (4) Empty-output passes in C1 (circular), C3-C13, C16; network probe fails open when the probe binary is missing. (5) Header parser stops at `module`. (6) C3 is in-band (a macro can redefine `#print axioms`); use `CheckProofs.lean`'s axioms mode or label C3 corroboration only. Not covered by design: Mathlib cache oleans never checked against source.
Assumption: same as Risk: checkers see private proof bodies of module-system files; settle by counting valued `OAI.*` theorem records and non-permitted axioms in the C7 export.
Disposition:
