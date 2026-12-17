# External proof audit: re-checking a published Lean proof on our own machine

- **Date:** 2026-12-16
- **Status:** Draft (revised after round 1)
- **Related:** ADR-0004 (the proof-integrity gate), ADR-0005 (the statement-fidelity gate), ADR-0003 (no workflow holds a write token), memory `math-proofs-axiom-check-needs-replay-and-out-of-band-collection`

## Problem

On 2026-12-14 OpenAI published a Lean proof of Beal's conjecture, with Fermat's Last Theorem deduced from it, in `openai/math` (family 385, commit `d8a83e95f2784780115951f4e26343f0de305676`). Andrew Sutherland (MIT) ran a suite of independent checks on a 192-core AWS machine and published the results at `https://math.mit.edu/~drew/beal/`. OpenAI publishes other families in the same format, each with a comparator challenge: 457 comparator configs at that commit.

The operator wants to re-run that suite on our own machine, `claude` (Threadripper 3960X, 48 threads, 247 GiB), add our own statement checks, and publish the results. The operator's decisions (2026-12-16):

- A reusable audit tool, with Beal as its first run (not a one-off record, and not a mode of `make fidelity` or `make check-proofs`).
- The write-up lives in the repo and as a static site on GitHub Pages, served from a `gh-pages` branch that a stdlib renderer fills; no workflow deploys it.
- Checker tools: the binaries bundled with the Lean v4.36.0 toolchain where they exist, the rest built from pinned commits.
- Each family carries operator-reviewed sanity and hypothesis-counterexample theorems against its challenge.
- Round 1: Sutherland's separate per-kernel export checks are dropped; each kernel's verdict is read from the comparator run that already uses them as external kernels.

## Measurements (2026-12-16, scratch workspace on `claude`)

All on `openai/math@d8a83e9`, Lean v4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

| What                                                                                                                                                                    | Result                                                                                                                                                                                                                                                                      | Population                                                                                                                                             |
| ----------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------ |
| Import closure of `OAI.NumberTheory.Beal.{GCD,FermatLastTheorem,Main}`                                                                                                  | 925 modules, 176,218 lines; external imports only `Mathlib` and `Lean`                                                                                                                                                                                                      | the solution modules' transitive OAI imports; Sutherland reports 924 for `GCD` and 925 for `FermatLastTheorem`                                         |
| Module-system use in the closure                                                                                                                                        | 918 of 925 files start with `module`; import forms `public import` 1786, `import` 841, `public meta import` 9, `import all` 7, `meta import` 3                                                                                                                              | the 925 copied files                                                                                                                                   |
| Families a Mathlib-only closure covers                                                                                                                                  | 428 of 457 comparator configs; the other 29 import `PrimeNumberTheoremAnd` (17), `StrongPNT` (9) or others                                                                                                                                                                  | every comparator config at `d8a83e9` (round-1 Goal-fit lens)                                                                                           |
| Revisions after `lake update` of a Mathlib-only `lakefile.toml`                                                                                                         | Mathlib and its 8 dependencies equal the revs in OpenAI's `lake-manifest.json`                                                                                                                                                                                              | our workspace's manifest against theirs                                                                                                                |
| `lake build --wfail` of the 925 modules                                                                                                                                 | pass, 0 warnings, 5 min 40 s wall                                                                                                                                                                                                                                           | this machine, Mathlib from the cache                                                                                                                   |
| `leanchecker --fresh OAI.NumberTheory.Beal.FermatLastTheorem`                                                                                                           | exit 0, 22 min 24 s, single-threaded, about 5.6 GiB resident                                                                                                                                                                                                                | one module covering both theorems; Sutherland's comparable single replay took 12 min 39 s                                                              |
| lean4export `v4.34.0` (`076e8e57707e813375e8f9da8bf989799ace9680`) built with v4.34.1, export of `OAI.NumberTheory.Beal.GCD` targeting `BealConjecture.beal_conjecture` | 1,317,734,445 bytes in 1 min 20 s, 5.4 GiB peak; format `3.1.0`; 100,340 theorems, of which 12,833 named `OAI.*` or `BealConjecture.*`, all 12,833 with a value; exactly 3 axioms: `propext`, `Classical.choice`, `Quot.sound`                                              | one export, one target; Sutherland's solution export is 1,318 MB with a longer target list, so the hashes differ (`bb900b6d…` against his `b9e4094e…`) |
| `importModules` default level in v4.34.1                                                                                                                                | `level := OLeanLevel.private` (`Lean/Environment.lean:2440`)                                                                                                                                                                                                                | the toolchain source                                                                                                                                   |
| Compile-time code in the closure                                                                                                                                        | 13 sites (`elab`, `elab_rules`, `local elab`, `local macro`, one `positivity` extension), all pure MetaM/TacticM/CoreM; zero `IO`, `EIO`, `BaseIO`, `unsafe*IO`, `FilePath`, `IO.Process`, `getEnv`, `#eval`, `run_cmd`, `initialize`, `extern`, `implemented_by`, `unsafe` | the 925 files, read by an independent agent                                                                                                            |
| bwrap `--ro-bind / /` with `--unshare-net`                                                                                                                              | unix sockets stay connectable (`/run/docker.sock` writable, operator in group `docker`; ssh-agent, dbus); environment inherited (`SSH_AUTH_SOCK`, `CLAUDE_CODE_MESSAGING_TOKEN`, `ANSIBLE_VAULT_PASSWORD_FILE`)                                                             | the first sandbox wrapper (round-1 Risk lens probe)                                                                                                    |
| Hardened wrapper (Sandbox section)                                                                                                                                      | environment holds only `HOME`, `PATH`, `LANG`, `GLIBC_TUNABLES`, `PWD`; `/run` empty; DNS fails (`curl: (6)`), `docker.sock` absent; the same `curl` outside returns 200                                                                                                    | the wrapper below, one probe                                                                                                                           |
| Nested bwrap                                                                                                                                                            | `bwrap ... bwrap ... true` fails: `No permissions to create a new namespace` (`apparmor_restrict_unprivileged_userns=1`)                                                                                                                                                    | this machine (round-1 Ergonomics lens)                                                                                                                 |
| `/usr/bin/time -v` outside the sandbox                                                                                                                                  | reports the bwrap process (7.7 MB), not the checker                                                                                                                                                                                                                         | the first wrapper                                                                                                                                      |

Facts that shape the design:

- OpenAI's `lean/lakefile.lean` contains a `run_cmd` (line 307) that runs `git clone` and `git apply` while Lake elaborates the configuration. The audit never runs any Lake configuration from the audited repo.
- Lake prefers `lakefile.lean` over `lakefile.toml` when both exist (v4.34.1 `Lake/Load/Package.lean:112-115`), so every Lake call names its file with `-f`.
- Lake v4.34.1 refuses a module imported by a library root when no library's globs cover it, so the solution library globs `<prefix>.+`.
- `lake comparator` starts its own bwrap, which cannot nest inside ours; `scripts/fidelity.sh` already runs it unwrapped.

## Design

### Units

| Unit                                                                      | Does                                                                                                             | Depends on                                                          |
| ------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------- |
| `scripts/audit_external.py`                                               | runs one family's audit into a run directory under the cache, and `--record` copies a finished run into the repo | `audits/<family>/audit.json`, `audits/tools.json`, bwrap, elan, git |
| `scripts/render_audit_site.py`                                            | turns recorded runs into static HTML                                                                             | a directory of recorded runs                                        |
| `audits/<family>/audit.json`, `audits/<family>/Sanity.lean`               | the reviewed inputs of one family                                                                                | nothing                                                             |
| `audits/tools.json`                                                       | pins of the tools built from source, per audited toolchain                                                       | nothing                                                             |
| `make audit FAMILY=<f>`, `make audit-record RUN=<dir>`, `make audit-site` | entry points                                                                                                     | the two scripts                                                     |

Both scripts are Python stdlib only, like `worker/`.

### Config

`audits/<family>/audit.json`, a reviewed file like a challenge:

```json
{
  "family": "beal-385",
  "repo": "https://github.com/openai/math.git",
  "sha": "d8a83e95f2784780115951f4e26343f0de305676",
  "subdir": "lean",
  "module_prefix": "OAI",
  "toolchain": "leanprover/lean4:v4.34.1",
  "mathlib_rev": "d13f23b723b8a846827a245b89c10fc7d3f11612",
  "lean_options": { "autoImplicit": false },
  "expected_modules": 925,
  "comparators": [
    {
      "config": "ComparatorChallenges/Beal.json",
      "config_sha256": "<64 hex>",
      "challenge": "ComparatorChallenges/Beal.lean",
      "challenge_sha256": "<64 hex>",
      "theorem_names": ["BealConjecture.beal_conjecture"],
      "solution_module": "OAI.NumberTheory.Beal.GCD",
      "reference_solution_export_sha256": "b9e4094e62b206f789effa8c2a3a107f9eb1ebe6e44747bee0fe480480b0ac85",
      "reference_challenge_export_sha256": "069d854b015e734eb57e9eb2bf24cc6dacb49819f247e54cc638c59dbb95ed24"
    }
  ],
  "export_targets": "audits/beal-385/targets.txt",
  "sanity": "audits/beal-385/Sanity.lean"
}
```

- The operator's review of a PR adding or changing `audit.json` is the sign-off on the challenge: the pinned `challenge_sha256` and `theorem_names` are what the audit compares, never whatever the audited repo serves at run time.
- `toolchain` and `mathlib_rev` are assertions against the audited `lean-toolchain` and `lake-manifest.json`.
- `lean_options` stands in for the audited `lakefile.lean` options, which are code and never evaluated.
- `export_targets` is the target list for lean4export (Sutherland's published list for Beal), so the export hashes can be compared with the reference hashes. The reference fields are optional; a family without them records the comparison as not available.
- `expected_modules` pins the closure size; a closure of any other size fails the run.

`audits/tools.json` maps each audited toolchain to pins of `lean4export`, `comparator` and `lean4lean` (repository URL, 40-hex commit) and, if the standalone comparator needs it, `landrun`. These are built from source because they read `.olean` files, which only a build with the audited toolchain can read; the v4.36.0 bundled kernels read lean4export's NDJSON (format `3.1.0`) instead.

### Sanity theorems

`audits/<family>/Sanity.lean` imports only the challenge modules and Mathlib, holds named theorems and no `example`, and is reviewed with `audit.json`. It ties itself to the challenge, then tests the statement:

- **Link:** `theorem beal_unfold : BealConjecture.bealConjecture ↔ <hand copy> := Iff.rfl`, so every later theorem about the hand copy is about the challenge's definition.
- **Satisfiable:** `2^3 + 2^3 = 2^4` meets every hypothesis and `1 < Finset.gcd {2, 2, 2} id`.
- **One counterexample per hypothesis**, each breaking only that hypothesis, stated as the negation of the hand copy with that hypothesis removed:
  - `2 < x`: `7^2 + 2^5 = 3^4`, gcd 1;
  - `2 < y`: `2^5 + 7^2 = 3^4`, gcd 1;
  - `2 < z`: `1^3 + 2^3 = 3^2`, gcd 1;
  - `A ≠ 0`: `0^3 + 1^3 = 1^3`, gcd 1;
  - `B ≠ 0`: `1^3 + 0^3 = 1^3`, gcd 1;
  - `C ≠ 0` has no counterexample: `A ≠ 0` forces `C^z ≥ 1`. A theorem states the hand copy without `C ≠ 0` is equivalent to the hand copy, recording the redundancy.
- **Fermat's Last Theorem:** `FermatLastTheorem ↔ ∀ n ≥ 3, FermatLastTheoremFor n := Iff.rfl`, and `3^2 + 4^2 = 5^2` shows `n ≥ 3` is needed.

### Workspace

Each run gets a fresh directory `~/.cache/math-proofs/audit/runs/<family>/<UTC %Y%m%dT%H%M%SZ>/`, with three trees:

- `src/`: blobless sparse clone of the audited repo at `sha` (git only; fails unless `HEAD` equals `sha`).
- `pristine/`: a Lake project of our own with one `mathlib` require at `mathlib_rev`, the challenge files copied from `src/` and `Sanity.lean`. `lake -f lakefile.toml update` and `lake exe cache get` run here with network, outside the sandbox: they run only Mathlib's code, which the repo already trusts. No file from the solution closure is ever in this tree.
- `sol/`: the solution closure copied byte for byte from `src/`, a generated `lakefile.toml` (one `mathlib` require at `mathlib_rev`, `leanOptions` from `lean_options`, library `AuditSolution` with `globs = ["<prefix>.+"]`), and `.lake/packages` bound read-only from `pristine/.lake/packages` during every sandboxed step.

The import closure is computed from each file's header: an optional `module` line, then any mix of comments and `import`, `public import`, `meta import`, `public meta import` and `import all` lines, ending at the first other command. Any top-level imported name other than `module_prefix`, `Mathlib`, `Init`, `Std` or `Lean` fails setup.

### Sandbox

One wrapper runs every step that executes code or reads artifacts from the audited repo:

```
bwrap --unshare-all --new-session --die-with-parent --clearenv
  --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/sbin /sbin
  --symlink usr/lib /lib --symlink usr/lib64 /lib64 --ro-bind /etc /etc
  --proc /proc --dev /dev --tmpfs /tmp --tmpfs /run --tmpfs /var
  --dir $HOME --ro-bind $HOME/.elan $HOME/.elan --ro-bind <tools> <tools>
  <tree> bound read-only, with only <tree>/.lake/build (and the export output directory) writable
  --setenv HOME $HOME --setenv PATH $HOME/.elan/bin:/usr/bin:/bin --setenv LANG C.UTF-8
  --setenv GLIBC_TUNABLES glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1
```

- Every Lake call is `lake -f lakefile.toml`.
- Each check's command runs as `/usr/bin/time -v <cmd>` inside the wrapper, so the recorded peak RSS is the checker's.
- **Self-test (S0)** runs first: outside the wrapper the probe `curl -sS -m5 https://github.com` must connect (a positive control); inside it must fail with `Could not resolve host`, `/run/docker.sock` must not exist, and `env` must list exactly the five variables above. A probe binary that is missing, or any other outcome, fails the run.
- The tool builds use the same wrapper: their sources and dependencies are fetched outside with network, then built inside without.
- C14 and C15 run outside the wrapper because the comparator sandboxes itself and bwrap cannot nest here; they read only exports and the pinned configs.

### Checks

Order matters: everything about the challenge (S0 to C4) runs before any code from the solution closure. C5 onward runs solution code or reads its build output.

| Id  | Check                                                                                                             | Pass                                                                                                                                                                                                                                                             |
| --- | ----------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| S0  | sandbox self-test                                                                                                 | as in Sandbox                                                                                                                                                                                                                                                    |
| C1  | challenge pins and rules                                                                                          | each fetched config and challenge file hashes to its `audit.json` pin, is a regular file, and imports only `Init`, `Std`, `Lean` and Mathlib; each config's `theorem_names` equals the pinned list                                                               |
| C2  | pristine Mathlib                                                                                                  | every package rev in `pristine/lake-manifest.json` equals the audited manifest's; `git status --porcelain` empty in every package; the size-and-mtime listing of `pristine/.lake/packages/*/.lake/build` taken now equals the listing taken after the last check |
| C3  | challenge build and export, in `pristine/`                                                                        | `lake build` of the challenge modules exits 0 with warnings only `declaration uses 'sorry'`, one per pinned theorem name; lean4export writes the challenge export, its declaration count is above 0 and it contains every pinned theorem name                    |
| C4  | sanity theorems                                                                                                   | `lean Sanity.lean` (through `lake env`, in `pristine/`) exits 0 and prints nothing                                                                                                                                                                               |
| C5  | solution build                                                                                                    | `lake build --wfail AuditSolution` exits 0, and the built module set equals the closure, whose size equals `expected_modules`                                                                                                                                    |
| C6  | source scan                                                                                                       | information only: counts of `axiom`, `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `ofReduceBool`, `skipKernelTC`, `run_cmd`, `initialize`, `IO.`, `unsafe`, `decide +kernel`                                                                   |
| C7  | `#print axioms` (in-band corroboration)                                                                           | one `depends on axioms` line per pinned theorem, each a subset of `{propext, Classical.choice, Quot.sound}` and of the config's `permitted_axioms`; the result page labels it corroboration, since the out-of-band axiom checks are C12 to C15                   |
| C8  | `leanchecker` per closure module, in parallel                                                                     | exit 0 for each, and the count of modules checked equals `expected_modules`                                                                                                                                                                                      |
| C9  | `leanchecker --fresh` per solution module                                                                         | exit 0                                                                                                                                                                                                                                                           |
| C10 | lean4lean per closure module                                                                                      | each accepted, and the count equals `expected_modules`                                                                                                                                                                                                           |
| C11 | solution export per comparator                                                                                    | declaration count above 0; every pinned theorem name present with a value; every `axiom` record is `propext`, `Classical.choice` or `Quot.sound`; SHA-256 recorded and compared with the reference hash (match, mismatch or not available, information only)     |
| C12 | con-leche `--compare` and con-ron `--compare`, challenge export against solution export                           | exit 0 each                                                                                                                                                                                                                                                      |
| C13 | con-leche `--olean --compare`, challenge read through `pristine/` Mathlib only                                    | exit 0 and one justified theorem per pinned name                                                                                                                                                                                                                 |
| C14 | `lake comparator` (v4.36.0) from the C3 and C11 exports, external kernels paranoid, nanoda, con-leche and con-ron | `Your solution is okay!`, exit 0, and a pass line for each of the four external kernels and the default kernel; each kernel's verdict is recorded separately                                                                                                     |
| C15 | standalone comparator from `tools.json`, with the audited repo's own config file                                  | `Your solution is okay!` and exit 0                                                                                                                                                                                                                              |

- C11 to C15 run one at a time: running the export checks together exhausted memory on Sutherland's machine.
- C8's parallelism follows the rule of `tests/lean_pool.py`: workers = min(usable CPUs, MemAvailable ÷ 8 GiB), at least 1.
- A check whose tool is missing or cannot start is `fail`, never skipped.
- The verdict is `pass` only when S0 and every check except C6 passed in this run.
- `--checks <ids>` runs a subset in a fresh run for diagnosis; such a run's verdict is `partial`, never `pass`.

### Evidence

A run directory holds:

- `results.json`: `family`, `repo`, `sha`, `toolchain`, `mathlib_rev`, `audit_json_sha256`, `machine` (CPU model, threads, `MemTotal`), `tools` (name, version, commit, SHA-256 of each binary, no path), `started`, `finished`, `checks` (each: `id`, `name`, `status` of `pass`/`fail`/`info`, `seconds`, `peak_rss_kb`, `counts`, `log`, `detail`), `verdict` of `pass`/`fail`/`partial`.
- `manifest.txt` (closure files and SHA-256s), `exports.sha256`, `logs/<id>.log`.

`make audit-record RUN=<dir>` copies a finished run into `docs/audits/<family>/runs/<timestamp>/` with every log capped at 1 MiB (first 512 KiB, the line `[... <n> bytes cut ...]`, last 512 KiB) and every occurrence of `$HOME` replaced by `~` and of the run directory by `<run>`. A recorded run directory is never modified afterwards. Exports are never recorded. Recording is a docs-only commit to master.

### Site

`make audit-site` extracts `docs/audits/` from `origin/master` with `git archive` into a temporary directory, runs `render_audit_site.py` over it, and commits the output to `gh-pages` through a separate worktree, pushed with the literal refspec `HEAD:refs/heads/gh-pages`. The site has `index.html` (one row per family: latest verdict, date, machine, total time) and one page per family (the checks with times, peak memory and per-kernel verdicts, the pinned statements, the sanity theorems, the manifest and export hashes with the reference comparison, and links to the logs). Every value from a `results.json` passes through `html.escape`. The operator enables Pages once (Settings, Pages, branch `gh-pages`).

### Errors

Every failure prints `audit: <family>: <check id>: <reason>` to stderr and records the reason in `results.json`. A failure in S0, C1 or C2 stops the run with `verdict: fail`. Exit codes: 0 pass, 1 fail or partial, 2 invalid `audit.json`.

### Repo integration

- Stage 1's orphan rule exempts `audits/*/Sanity.lean`, the way it exempts `tests/fixtures/`.
- `tests/test_audit_external.py` and `tests/test_render_audit_site.py` join the `tooling-scripts` shard.
- CLAUDE.md's layout gains `audits/` and the two scripts. The audit never runs in CI.

## Testing

Unit tests with fake tool binaries on `PATH`, no Lean:

- header parsing: `module`, each of the five import forms, imports spread over lines, an `import` inside a comment ignored, a foreign top-level name refused;
- S0: a probe that connects inside, a missing probe binary, an extra environment variable and a present `docker.sock` each fail;
- C1: a changed challenge byte, a symlinked challenge, an `OAI` import in a challenge and a changed `theorem_names` each fail;
- C2: a rev mismatch, a dirty package and a changed build listing each fail;
- empty output: C3 with no challenge export, C5 with a closure of 924, C7 with no axioms line, C8 and C10 with 0 modules, C11 with 0 declarations or a missing theorem, C13 with 0 justified theorems and C14 missing one kernel's pass line each fail;
- verdict: one failing check gives `fail`, C6 never does, a `--checks` run gives `partial`;
- recording: the 1 MiB cap, the `$HOME` scrub, refusal to overwrite a recorded run;
- the renderer escapes `<script>` in every field.

## Requirements

- **R1.** `scripts/audit_external.py` exits 0 when S0 and every check C1 to C5 and C7 to C15 pass in the run, 1 when any fails or the run is a `--checks` subset, and 2 on an invalid `audit.json`.
- **R2.** No Lake configuration from the audited repo is ever loaded: every Lake call is `lake -f lakefile.toml` on a `lakefile.toml` the tool generated.
- **R3.** C1 fails unless each fetched comparator config and challenge file has the SHA-256 pinned in `audit.json`, is a regular file, imports only `Init`, `Std`, `Lean` and Mathlib, and each config's `theorem_names` equals the pinned list.
- **R4.** Setup fails when the solution closure reaches a top-level module name other than the config's `module_prefix`, `Mathlib`, `Init`, `Std` or `Lean`, and C5 fails when the closure size differs from `expected_modules`.
- **R5.** The import parser accepts an optional `module` line and the forms `import`, `public import`, `meta import`, `public meta import` and `import all`.
- **R6.** Every step that runs code or reads artifacts from the audited repo, except C14 and C15, runs under bwrap with `--unshare-all --new-session --clearenv`, only `/usr`, `/etc`, `~/.elan` and the tools directory bound read-only from the host, `/run`, `/tmp` and `/var` as tmpfs, and the audited tree read-only except its `.lake/build` and the export output directory.
- **R7.** S0 fails the run unless the probe connects outside the sandbox, fails with `Could not resolve host` inside it, `/run/docker.sock` is absent inside it, and the inside environment holds exactly `HOME`, `PATH`, `LANG`, `GLIBC_TUNABLES` and `PWD`.
- **R8.** C1 to C4 (the challenge, pristine Mathlib and sanity checks) complete before any file of the solution closure is built or loaded, and no solution-closure file is ever placed in `pristine/`.
- **R9.** C2 fails when any package rev in `pristine/lake-manifest.json` differs from the audited manifest, when any package checkout has a non-empty `git status --porcelain`, or when the size-and-mtime listing of `pristine/.lake/packages/*/.lake/build` differs between the start and the end of the run.
- **R10.** C4 passes only when `lean Sanity.lean` exits 0 with no output; `audits/beal-385/Sanity.lean` holds `Iff.rfl` link theorems for `BealConjecture.bealConjecture` and `FermatLastTheorem`, the satisfiable instance `2^3 + 2^3 = 2^4`, counterexamples `7^2 + 2^5 = 3^4`, `2^5 + 7^2 = 3^4`, `1^3 + 2^3 = 3^2`, `0^3 + 1^3 = 1^3`, `1^3 + 0^3 = 1^3` and `3^2 + 4^2 = 5^2`, and the `C ≠ 0` redundancy theorem, all as named theorems.
- **R11.** C7 passes only with exactly one parsed `depends on axioms` line per pinned theorem, each a subset of `{propext, Classical.choice, Quot.sound}` and of the config's `permitted_axioms`.
- **R12.** C8 and C10 pass only when the number of modules checked equals `expected_modules`; C11 passes only when the export's declaration count is above 0, every pinned theorem is present with a value, and every `axiom` record is `propext`, `Classical.choice` or `Quot.sound`.
- **R13.** C14 runs `lake comparator` from the C3 and C11 exports and passes only with `Your solution is okay!`, exit 0, and a pass line for each of paranoid, nanoda, con-leche, con-ron and the default kernel; each kernel's verdict is a separate entry in `results.json`.
- **R14.** C11 to C15 run one at a time, and C8's worker count is min(usable CPUs, MemAvailable ÷ 8 GiB), at least 1.
- **R15.** A check whose tool is missing or cannot start is recorded as `fail`, never skipped; a `--checks` run's verdict is `partial`.
- **R16.** `/usr/bin/time -v` runs inside the sandbox for every sandboxed check, and `results.json` records each check's `peak_rss_kb`.
- **R17.** Runs are written under `~/.cache/math-proofs/audit/runs/`; `make audit-record` copies one into `docs/audits/<family>/runs/<timestamp>/` with logs capped at 1 MiB as the first and last 512 KiB joined by `[... <n> bytes cut ...]`, `$HOME` replaced by `~`, the run directory replaced by `<run>`, no export file, and refuses to overwrite an existing recorded run.
- **R18.** `make audit-site` renders from `origin/master`'s `docs/audits/` via `git archive`, passes every `results.json` value through `html.escape`, and commits only to `gh-pages`, pushed as `HEAD:refs/heads/gh-pages`.
- **R19.** Stage 1's orphan rule exempts files matching `audits/*/Sanity.lean`.
- **R20.** Both scripts import only the Python standard library.
- **V1.** A full Beal run (`make audit FAMILY=beal-385`) on `claude` ends `pass` and is recorded, with its times and the reference export comparison.
- **V2.** Negative controls in scratch copies, each turning the run to `fail`: a closure module using `axiom cheat : False` (C7, C11, C14, C15); a closure module whose `elab` writes to a path in `pristine/` (the write fails or C2 fails); a solution that redefines `bealConjecture` with a different body (C12 to C15).
- **V3.** The standalone comparator (C15) runs on `claude` without nested bwrap; record what sandbox it uses.
- **V4.** After the operator enables Pages, `https://brujack.github.io/math-proofs/` shows the Beal page.
- **N1.** No `.lean` file from the audited repo is tracked in this repo.
- **N2.** No GitHub workflow runs the audit or deploys the site.
- **N3.** The audit does not change this repo's `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`.
- **N4.** No export file (`*.ndjson`, `*.ndjson.zst`) is committed.
- **N5.** No recorded file contains the operator's home path or hostname.

## Multi-Lens Review

Reviewed at commit: `5038a55` (spec as first committed; round 1, four independent reviewers)

### Goal-Fit

Finding: Worth building; premises verified (closure 924/925 modules, external imports only Mathlib and Lean; `run_cmd` at `lakefile.lean:307`; 428 of 457 OpenAI comparator configs have Mathlib-only closures, the other 29 import `PrimeNumberTheoremAnd` or `StrongPNT` and are refused by R4). Defects: (1) the design drops Sutherland's independence checks (pristine Mathlib, byte-identity, `con-leche --olean --compare`), and R3's porcelain check is blind to Mathlib's gitignored `.lake/build`, which C1's sandbox can write; (2) C16 likely always fails, since `Sanity.lean` imports challenge modules containing `sorry` under `--wfail`; (3) C3, C4, C6, C7 pass on empty output; Sutherland's four export SHA-256s are a pinnable reproduction check; (4) C8-C12 duplicate C14's external kernels, about 2.8 h extra here; (5) the run-history column changes no decision.
Assumption: `lake build --wfail AuditSanity` passes although it imports challenge modules that log `sorry` warnings; settle by building a two-file challenge plus trivial `Sanity.lean` against Mathlib `d13f23b` with `--wfail`, cold and warm.
Disposition: Addressed (operator, 2026-12-16) — design revised at round-1 commit below; see Design, Checks and Requirements R1-R20, V1-V4.

### Ergonomics

Finding: (1) Blocker, measured: `lake comparator` starts its own bwrap and nested bwrap fails on `claude` (`apparmor_restrict_unprivileged_userns=1`, "No permissions to create a new namespace"), so C14 and probably C15 always FAIL; `scripts/fidelity.sh` runs comparator unwrapped; C14 also needs `--challenge-from-export`/`--solution-from-export`, else v4.36 Lake rebuilds a v4.34.1 workspace. (2) No resume or re-run rule for a multi-hour suite; existing workspace behaviour unspecified. (3) Evidence written into whichever checkout runs it; failed runs need hand cleanup; 5 MB threshold inconsistent with the truncated output size; renderer reads the working tree, not master. (4) C4's fixed 24-way parallelism ignores `tests/lean_pool.py` sizing on a shared box. (5) `OAI` hard-coded; `tools.json` one toolchain per tool; state why lean4lean and lean4export are built from source although v4.36.0 bundles them. (6) Empty-output passes in C3, C4, C6, C7.
Assumption: v4.36.0's bundled checkers accept a v4.34.1 lean4export export; settle by exporting a core-only module with the pinned lean4export and running v4.36 `leanchecker --from-export` and `nanoda_bin` on it (Sutherland's page reports this combination passing).
Disposition: Addressed (operator, 2026-12-16) — design revised at round-1 commit below; see Design, Checks and Requirements R1-R20, V1-V4.

### Risk

Finding: (1) Critical, verified by probe: the sandbox does not contain the audited code. `--ro-bind / /` leaves unix sockets connectable (`/run/docker.sock` writable, operator in group `docker`; ssh-agent, dbus, gnupg sockets) and the environment is inherited (`SSH_AUTH_SOCK`, `CLAUDE_CODE_MESSAGING_TOKEN`, `ANSIBLE_VAULT_PASSWORD_FILE`); the IP-only probe passes. Fix: `--clearenv`, bind only `/usr`, `/lib*`, `/etc`, tmpfs `/run`, `--new-session`, probe `docker.sock`, sandbox `--build-tools`. (2) High: the writable workspace lets C1's elaborators rewrite challenge, configs, `Sanity.lean`, `lakefile.toml` and Mathlib before later checks; Lake prefers a planted `lakefile.lean` over `lakefile.toml` (v4.34.1 `Lake/Load/Package.lean:112-115`); a reused workspace then runs `lake update` outside the sandbox on tampered files. (3) High: empty-output passes in C3-C12. (4) Medium: 918 of 925 files start with `module` and use `public import`, `meta import`, `import all`; the specified header rule stops at `module`. (5) Medium: `/usr/bin/time -v` and absolute tool paths put `/home/bruce` into committed public logs. (6) Low: push `gh-pages` with a literal refspec.
Assumption: lean4export, lean4lean and leanchecker load proof bodies from `.olean.private` for module-system files (918 of 925); if only the public level loads, every replay checks statements only. Settle by counting `OAI.*` theorem records with values in one export, and a negative control with a private axiom in a `module` file.
Disposition: Addressed (operator, 2026-12-16) — design revised at round-1 commit below; see Design, Checks and Requirements R1-R20, V1-V4.

### Adversarial Spec Review (comparison/judge design)

Finding: (1) Load-bearing: C1 runs audited build-time code in a writable workspace before C13-C15 compare statements, reversing the repo's rule that fidelity runs before build; a rewritten challenge (`bealConjecture := True`) passes every check. Fix: build and export the challenge in a separate read-only tree first, re-check hashes after every sandboxed step, add a V-test whose `elab` writes the challenge. (2) The challenge is trusted as fetched: no pinned hash, no operator review, no import rule. (3) C16 is decorative (no theorem mentions `bealConjecture`) and per-hypothesis coverage is wrong: one counterexample per hypothesis, each breaking only that one (x=2: `7^2+2^5=3^4`; y=2: `2^5+7^2=3^4`; z=2: `1^3+2^3=3^2`; A=0: `0^3+1^3=1^3`; B=0: `1^3+0^3=1^3`; `C ≠ 0` is redundant); tie them to the challenge with `bealConjecture ↔ <hand copy> := Iff.rfl`; FLT has none. (4) Empty-output passes in C1 (circular), C3-C13, C16; network probe fails open when the probe binary is missing. (5) Header parser stops at `module`. (6) C3 is in-band (a macro can redefine `#print axioms`); use `CheckProofs.lean`'s axioms mode or label C3 corroboration only. Not covered by design: Mathlib cache oleans never checked against source.
Assumption: same as Risk: checkers see private proof bodies of module-system files; settle by counting valued `OAI.*` theorem records and non-permitted axioms in the C7 export.
Disposition: Addressed (operator, 2026-12-16) — design revised at round-1 commit below; see Design, Checks and Requirements R1-R20, V1-V4.

Operator decisions on round 1 (2026-12-16): "A, drop. B probe, c yes." and "Addressed". A: the per-kernel export checks are dropped in favour of C14's external-kernel verdicts. B: the private-olean premise was probed (export count in Measurements: 12,833 of 12,833 `OAI.*`/`BealConjecture.*` theorems carry a value, 3 axioms). C: the 13 compile-time sites were read; none reaches IO (Measurements).
