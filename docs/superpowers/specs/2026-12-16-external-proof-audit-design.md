# External proof audit: re-checking a published Lean proof on our own machine

- **Date:** 2026-12-16
- **Status:** Draft (revised after round 2)
- **Related:** ADR-0004 (the proof-integrity gate), ADR-0005 (the statement-fidelity gate), ADR-0003 (no workflow holds a write token), memory `math-proofs-axiom-check-needs-replay-and-out-of-band-collection`

## Problem

On 2026-12-14 OpenAI published a Lean proof of Beal's conjecture, with Fermat's Last Theorem deduced from it, in `openai/math` (family 385, commit `d8a83e95f2784780115951f4e26343f0de305676`). Andrew Sutherland (MIT) ran a suite of independent checks on a 192-core AWS machine and published the results at `https://math.mit.edu/~drew/beal/`. OpenAI publishes other families in the same format, each with comparator challenges: 457 comparator configs at that commit.

The operator wants to re-run that suite on our own machine, `claude` (Threadripper 3960X, 48 threads, 247 GiB), add our own statement checks, and publish the results. The operator's decisions (2026-12-16 and 2026-12-17):

- A reusable audit tool, with Beal as its first run (not a one-off record, and not a mode of `make fidelity` or `make check-proofs`).
- The write-up lives in the repo and as a static site on GitHub Pages, served from a `gh-pages` branch that a stdlib renderer fills; no workflow deploys it.
- Checker tools: the binaries bundled with Lean v4.36.0 where they exist, the rest built from pinned commits.
- Each family carries operator-reviewed sanity and hypothesis-counterexample theorems against its challenge.
- Round 1: the separate per-kernel export checks are dropped; each kernel's verdict comes from the comparator run that uses them as external kernels.
- Round 2: the `con-leche --compare` and `--olean --compare` checks are dropped (Sutherland used an unpublished `con-leche-compare` build); the standalone comparator is dropped (it builds the solution itself under landrun, which has a sandbox escape on this kernel); lean4lean runs with our own reviewed duplicate-skip patch (option a).

## Measurements (2026-12-16 and 2026-12-17, scratch workspace on `claude`)

All on `openai/math@d8a83e9`, Lean v4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

| What                                                                                                                                                                                                             | Result                                                                                                                                                                                                                            | Population                                                                                               |
| ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------- |
| Import closure of `OAI.NumberTheory.Beal.GCD` alone / with `OAI.NumberTheory.Beal.FermatLastTheorem`                                                                                                             | 924 / 925 modules, 176,218 lines for 925; external imports only `Mathlib` and `Lean`                                                                                                                                              | header parse of the sparse clone; Sutherland reports 924 and 925                                         |
| Module-system use in the closure                                                                                                                                                                                 | 918 of 925 files start with `module`; import forms `public import` 1786, `import` 841, `public meta import` 9, `import all` 7, `meta import` 3                                                                                    | the 925 copied files                                                                                     |
| Families a Mathlib-only closure covers                                                                                                                                                                           | 428 of 457 comparator configs; 29 import other packages (`PrimeNumberTheoremAnd` 17, `StrongPNT` 9, others); 7 configs have a non-empty `definition_names`                                                                        | every comparator config at `d8a83e9`                                                                     |
| `lake build --wfail` of the 925 modules                                                                                                                                                                          | pass, 0 warnings, 5 min 40 s wall                                                                                                                                                                                                 | Mathlib from the cache                                                                                   |
| `leanchecker --fresh OAI.NumberTheory.Beal.FermatLastTheorem`                                                                                                                                                    | exit 0, 22 min 24 s, about 5.6 GiB resident                                                                                                                                                                                       | one module covering both theorems                                                                        |
| lean4export `v4.34.0` (`076e8e57707e813375e8f9da8bf989799ace9680`) built with v4.34.1, with Sutherland's 34-name `Beal.targets.txt`                                                                              | challenge export 3,554,184 bytes, SHA-256 `069d854b…`; solution export 1,317,659,173 bytes, SHA-256 `b9e4094e…`; **both byte-identical to Sutherland's published hashes**; solution export 72 s, 5.4 GiB peak                     | Beal only; FLT not yet exported                                                                          |
| Content of a one-target solution export of `OAI.NumberTheory.Beal.GCD`                                                                                                                                           | 100,340 theorems; 12,833 named `OAI.*` or `BealConjecture.*`, all with a value; exactly 3 axioms: `propext`, `Classical.choice`, `Quot.sound`                                                                                     | one export; `importModules` defaults to `level := .private` (v4.34.1 `Lean/Environment.lean:2440`)       |
| v4.36.0 `lake comparator` from the two Beal exports, config with `external_kernels` (Lean paranoid, nanoda, con-leche, con-ron), no `--paranoid`, `COMPARATOR_BWRAP` shim adding `--tmpfs /run --hostname audit` | `Lean paranoid`, `con-leche`, `con-ron`, `nanoda` and `Lean default` each print `… kernel accepts the solution`; `Your solution is okay!`, exit 0; 1 h 33 min 40 s at nice 10                                                     | Beal only; Sutherland's run took 47 min 54 s                                                             |
| Stock lean4lean at `0048ed71e784ecb5344de3c056cc415e8564f016` (its v4.34.0 bump) built with v4.34.1, per closure module, 16 in parallel                                                                          | 906 of 925 pass in 719 s; all 19 failures are `(kernel) constant has already been declared` on auxiliary constants such as `…SweepData.labels.congr_simp`                                                                         | the 925 modules                                                                                          |
| The same lean4lean with the duplicate-skip patch (Tools section)                                                                                                                                                 | the 19 modules pass, each skipping 1 to 3 identical duplicates                                                                                                                                                                    | the 19 failing modules; the 906 not yet re-run with the patched build                                    |
| Compile-time code in the closure                                                                                                                                                                                 | 13 sites, all pure MetaM/TacticM/CoreM; zero `IO`, `EIO`, `BaseIO`, `unsafe*IO`, `FilePath`, `IO.Process`, `getEnv`, `#eval`, `run_cmd`, `initialize`, `extern`, `implemented_by`, `unsafe`                                       | the 925 files, read by an independent agent                                                              |
| bwrap `--ro-bind / /` with `--unshare-net`                                                                                                                                                                       | unix sockets connectable (`/run/docker.sock`, operator in group `docker`), environment inherited                                                                                                                                  | the first wrapper; Lake's own comparator sandbox (`Lake/CLI/Check.lean:170-178`) has the same `/run` gap |
| Hardened wrapper (Sandbox section)                                                                                                                                                                               | environment holds only `HOME`, `PATH`, `LANG`, `GLIBC_TUNABLES`, `PWD`; `/run` empty; DNS fails (`curl: (6)`); abstract-socket connect refused; `~/.elan` and `/etc` read-only; `uname -n` still `claude` (fixed by `--hostname`) | probes on the wrapper                                                                                    |
| Lake writes during `lake build`                                                                                                                                                                                  | `.hash` files under `.lake/packages/*` that `cache get` left missing (4 in the scratch build), and `.lake/config/` at the workspace root (`Load/Config.lean:83`)                                                                  | Lake v4.34.1 source and the scratch workspace                                                            |
| Nested bwrap                                                                                                                                                                                                     | fails: `No permissions to create a new namespace` (`apparmor_restrict_unprivileged_userns=1`)                                                                                                                                     | this machine                                                                                             |

Facts that shape the design:

- OpenAI's `lean/lakefile.lean` contains a `run_cmd` (line 307) that runs `git clone` and `git apply` while Lake elaborates it. The audit never loads any Lake configuration from the audited repo, and every Lake call names its file with `-f`, because Lake prefers `lakefile.lean` over `lakefile.toml` (`Lake/Load/Package.lean:112-115`).
- `lake comparator --challenge-from-export` does not check that the export matches the challenge, so the audit protects the challenge export itself.
- `--paranoid` adds the bundled lean4lean, which cannot read v4.34 exports; C12 never passes it.

## Design

### Units

| Unit                                                                                                    | Does                                                                                                                                        | Depends on                                                              |
| ------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------- |
| `scripts/audit_external.py`                                                                             | runs one family's audit into a run directory; `--pins` prints the values `audit.json` needs; `--record` copies a finished run into the repo | `audits/<family>/`, `audits/tools.json`, bwrap 0.11 or later, elan, git |
| `scripts/render_audit_site.py`                                                                          | turns recorded runs into static HTML                                                                                                        | a directory of recorded runs                                            |
| `audits/<family>/audit.json`, `audits/<family>/Sanity.lean`, `audits/<family>/<comparator>.targets.txt` | the reviewed inputs of one family                                                                                                           | nothing                                                                 |
| `audits/tools.json`, `audits/patches/lean4lean-dupskip.patch`                                           | tool pins per audited toolchain, and our reviewed lean4lean patch                                                                           | nothing                                                                 |
| `make audit FAMILY=<f>`, `make audit-pins FAMILY=<f>`, `make audit-record RUN=<dir>`, `make audit-site` | entry points                                                                                                                                | the two scripts                                                         |

Both scripts are Python stdlib only, like `worker/`.

### Config

`audits/<family>/audit.json` is a reviewed file like a challenge: the operator's review of the PR that adds or changes it is the sign-off on the statements the audit compares.

```json
{
  "family": "beal-385",
  "repo": "https://github.com/openai/math.git",
  "sha": "d8a83e95f2784780115951f4e26343f0de305676",
  "subdir": "lean",
  "module_prefix": "OAI",
  "toolchain": "leanprover/lean4:v4.34.1",
  "mathlib_rev": "d13f23b723b8a846827a245b89c10fc7d3f11612",
  "mathlib_packages": 9,
  "lean_options": { "autoImplicit": false },
  "closure_roots": [
    "OAI.NumberTheory.Beal.GCD",
    "OAI.NumberTheory.Beal.FermatLastTheorem"
  ],
  "expected_modules": 925,
  "comparators": [
    {
      "name": "Beal",
      "config": "ComparatorChallenges/Beal.json",
      "config_sha256": "<64 hex>",
      "challenge": "ComparatorChallenges/Beal.lean",
      "challenge_sha256": "<64 hex>",
      "challenge_module": "ComparatorChallenges.Beal",
      "solution_module": "OAI.NumberTheory.Beal.GCD",
      "theorem_names": ["BealConjecture.beal_conjecture"],
      "targets": "audits/beal-385/Beal.targets.txt",
      "reference_challenge_export_sha256": "069d854b015e734eb57e9eb2bf24cc6dacb49819f247e54cc638c59dbb95ed24",
      "reference_solution_export_sha256": "b9e4094e62b206f789effa8c2a3a107f9eb1ebe6e44747bee0fe480480b0ac85"
    },
    {
      "name": "FermatLastTheorem",
      "config": "ComparatorChallenges/FermatLastTheorem.json",
      "config_sha256": "<64 hex>",
      "challenge": "ComparatorChallenges/FermatLastTheorem.lean",
      "challenge_sha256": "<64 hex>",
      "challenge_module": "ComparatorChallenges.FermatLastTheorem",
      "solution_module": "OAI.NumberTheory.Beal.FermatLastTheorem",
      "theorem_names": ["OAI.NumberTheory.Beal.fermatLastTheorem"],
      "targets": "audits/beal-385/FermatLastTheorem.targets.txt",
      "reference_challenge_export_sha256": "cc06f4cb26e97de652d2eed8ae5b5ca278946b0c4b53a5d35682f52d2bb4497d",
      "reference_solution_export_sha256": "5f1e6f05da1a521df8d139884c595243f3b5095ba95ff9b37433f0da27d9e287"
    }
  ],
  "sanity": "audits/beal-385/Sanity.lean",
  "sanity_theorems": ["<every named theorem in Sanity.lean>"]
}
```

- `toolchain`, `mathlib_rev` and `mathlib_packages` are assertions against the audited `lean-toolchain` and `lake-manifest.json`.
- `lean_options` stands in for the audited `lakefile.lean` options, which are never evaluated.
- `closure_roots` names the modules whose transitive imports form the solution closure; `expected_modules` pins its size.
- A comparator's `targets` file lists lean4export targets: the pinned theorem names, the three permitted axioms, and the comparator's primitive and builtin names (`primitiveTargets` in v4.36.0 `Lake/CLI/Check.lean`). For Beal and FLT these are Sutherland's published lists, which reproduce his hashes. The reference hash fields are optional.
- `make audit-pins FAMILY=<f>` runs S0, the fetch and the closure computation only, runs no audited code, and prints the closure size and the four SHA-256s per comparator, for the operator to review into `audit.json`.

`audits/tools.json` maps each audited toolchain to pins of `lean4export` and `lean4lean` (repository URL, 40-hex commit), and for lean4lean the patch `audits/patches/lean4lean-dupskip.patch` with its SHA-256. These two are built from source because they read `.olean` files, which only a build with the audited toolchain can read; the v4.36.0 bundled kernels read lean4export's NDJSON (format `3.1.0`) instead.

### Sanity theorems

`audits/<family>/Sanity.lean` imports only the challenge modules and Mathlib, holds named theorems and no `example`, and ends with one `#print axioms` per name in `sanity_theorems`. For Beal:

- **Link:** `theorem beal_unfold : BealConjecture.bealConjecture ↔ <hand copy> := Iff.rfl`, so every later theorem about the hand copy is about the challenge's definition.
- **Satisfiable:** `2^3 + 2^3 = 2^4` meets every hypothesis, with `1 < Finset.gcd {2, 2, 2} id`.
- **One counterexample per hypothesis**, each breaking only that hypothesis, stated as the negation of the hand copy with that hypothesis removed: `2 < x` by `7^2 + 2^5 = 3^4`; `2 < y` by `2^5 + 7^2 = 3^4`; `2 < z` by `1^3 + 2^3 = 3^2`; `A ≠ 0` by `0^3 + 1^3 = 1^3`; `B ≠ 0` by `1^3 + 0^3 = 1^3`; each has gcd 1.
- **Redundancy:** `C ≠ 0` has no counterexample, since `A ≠ 0` forces `C^z ≥ 1`; a theorem states the hand copy without `C ≠ 0` is equivalent to the hand copy.
- **Fermat's Last Theorem:** `theorem flt_unfold : FermatLastTheorem ↔ ∀ n ≥ 3, ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a^n + b^n ≠ c^n`, proved by unfolding; `theorem flt_type : type_of% @OAI.NumberTheory.Beal.fermatLastTheorem = FermatLastTheorem := rfl` against the challenge's declaration; counterexamples `3^2 + 4^2 = 5^2` for `n ≥ 3` and `0^3 + 1^3 = 1^3` for `a ≠ 0`, `1^3 + 0^3 = 1^3` for `b ≠ 0`; and a redundancy theorem for `c ≠ 0`.

### Workspace

Each run gets a fresh directory `~/.cache/math-proofs/audit/runs/<family>/<UTC %Y%m%dT%H%M%SZ>/`:

- `src/`: blobless sparse clone at `sha`, with `GIT_LFS_SKIP_SMUDGE=1`; fails unless `HEAD` equals `sha`.
- `pristine/`: our own Lake project (one `mathlib` require at `mathlib_rev`), the pinned challenge files copied from `src/`, and `Sanity.lean`. `lake -f lakefile.toml update` and `lake exe cache get` run here with network, outside the sandbox: they run only Mathlib's code. No solution-closure file is ever placed here.
- `sol/`: the solution closure copied byte for byte from `src/`, pristine's `lake-manifest.json` copied in, and a generated `lakefile.toml` (one `mathlib` require, `leanOptions` from `lean_options`, library `AuditSolution` with `globs = ["<prefix>.+"]`). Sandboxed steps see `pristine/.lake/packages` as `sol/.lake/packages` through `--overlay-src pristine/.lake/packages --tmp-overlay sol/.lake/packages`, so Lake's hash writes land in a tmpfs and the host packages never change.
- `exports/challenge/` and `exports/solution/`: separate directories, each writable only during its own export step.

The closure is computed from each file's header: an optional `module` line, then any mix of comments and `import`, `public import`, `meta import`, `public meta import` and `import all` lines, ending at the first other command. Every module-name component must be a plain ASCII identifier, and every top-level name must be `module_prefix`, `Mathlib`, `Init`, `Std` or `Lean`; anything else fails setup.

### Sandbox

One wrapper runs every step that executes code or reads artifacts from the audited repo, except C12:

```
nice -n 10 bwrap --unshare-all --new-session --die-with-parent --clearenv --hostname audit
  --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/sbin /sbin
  --symlink usr/lib /lib --symlink usr/lib64 /lib64
  --ro-bind /etc/ld.so.cache /etc/ld.so.cache --ro-bind /etc/ssl /etc/ssl
  --proc /proc --dev /dev --tmpfs /tmp --tmpfs /run --tmpfs /var
  --dir $HOME --ro-bind $HOME/.elan $HOME/.elan --ro-bind <tools> <tools>
  <tree> read-only; <tree>/.lake/build, <tree>/.lake/config and the step's own export directory writable;
  sol/.lake/packages as a tmp-overlay of pristine/.lake/packages
  --setenv HOME $HOME --setenv PATH $HOME/.elan/bin:/usr/bin:/bin --setenv LANG C.UTF-8
  --setenv GLIBC_TUNABLES glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1
```

- Every Lake call is `lake -f lakefile.toml`; each check runs as `/usr/bin/time -v <cmd>` inside the wrapper.
- **S0** runs first: outside the wrapper `curl -sS -m5 https://github.com` must connect (positive control); inside it must fail with `Could not resolve host`, `/run/docker.sock` must be absent, an abstract unix socket connect must be refused, `uname -n` must print `audit`, and `env` must list exactly `HOME`, `PATH`, `LANG`, `GLIBC_TUNABLES` and `PWD`. A missing probe binary or any other outcome fails the run.
- **Tool builds:** sources and dependencies are fetched outside with network at pinned commits, the patch is applied and its SHA-256 checked, then the build runs inside the wrapper with no network. Built binaries are cached under `~/.cache/math-proofs/audit-tools/<toolchain>/<name>-<commit>-<patch sha12>/` and reused while that key matches.
- **C12** runs `lake comparator` outside our wrapper (bwrap cannot nest here) with `COMPARATOR_BWRAP` set to `scripts/audit_bwrap_shim.sh`, which inserts `--tmpfs /run --hostname audit` before Lake's `--` separator. It reads only the two exports and a generated config. S0 also runs the shim on a probe command and requires `/run` empty and hostname `audit`.

### Checks

Everything about the challenge (S0 to C4) runs before any file of the solution closure is built or loaded.

| Id  | Check                                                    | Pass                                                                                                                                                                                                                                                                                                                                                                                                            |
| --- | -------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| S0  | sandbox self-test                                        | as in Sandbox                                                                                                                                                                                                                                                                                                                                                                                                   |
| C1  | challenge pins and rules                                 | per comparator: the fetched config and challenge hash to their pins and are regular files; the challenge imports only `Init`, `Std`, `Lean` and Mathlib; the config's `theorem_names` equals the pin, `definition_names` is empty, `permitted_axioms` ⊆ `{propext, Classical.choice, Quot.sound}`, and it has no `external_kernels` and no `enable_nanoda: true`                                                |
| C2  | pristine Mathlib                                         | exactly `mathlib_packages` packages; each rev equals the audited manifest's; `git -C <pkg> status --porcelain` exits 0 with empty output in each; a size-and-mtime listing of every `pristine/.lake/packages/*/.lake/build` is taken and is non-empty                                                                                                                                                           |
| C3  | challenge build and export, in `pristine/`               | `lake build` of the challenge modules exits 0 with warnings only ``declaration uses `sorry` ``, one per pinned theorem name; per comparator, lean4export with the comparator's targets writes `exports/challenge/<name>.ndjson` with a declaration count above 0 and every pinned theorem present; its SHA-256 is recorded and compared with the reference (match, mismatch or not available, information only) |
| C4  | sanity theorems                                          | `lake env lean Sanity.lean` in `pristine/` exits 0 and prints exactly one `depends on axioms` line per name in `sanity_theorems`, each a subset of `{propext, Classical.choice, Quot.sound}`, and nothing else                                                                                                                                                                                                  |
| C5  | solution build                                           | `lake build --wfail AuditSolution` exits 0; the built module set equals the closure; its size equals `expected_modules`                                                                                                                                                                                                                                                                                         |
| C6  | source scan                                              | information only: counts of `axiom`, `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `ofReduceBool`, `skipKernelTC`, `run_cmd`, `initialize`, `IO.`, `unsafe`, `decide +kernel`                                                                                                                                                                                                                  |
| C7  | `#print axioms` (in-band corroboration)                  | one `depends on axioms` line per pinned theorem across all comparators, each a subset of the three axioms; the site labels it corroboration, since the out-of-band axiom checks are C11 and C12                                                                                                                                                                                                                 |
| C8  | `leanchecker` per closure module                         | exit 0 for each; modules checked equals `expected_modules`                                                                                                                                                                                                                                                                                                                                                      |
| C9  | `leanchecker --fresh` per comparator's `solution_module` | exit 0 for each; modules checked equals the number of comparators                                                                                                                                                                                                                                                                                                                                               |
| C10 | patched lean4lean per closure module, selected exactly   | exit 0 and a `checked <n> declarations` line for each; modules checked equals `expected_modules`; every `dupskip:` line recorded with its constant name                                                                                                                                                                                                                                                         |
| C11 | solution export per comparator                           | `exports/solution/<name>.ndjson` has a declaration count above 0; every pinned theorem is present with a value; every `axiom` record is one of the three; SHA-256 recorded and compared with the reference (information only)                                                                                                                                                                                   |
| C12 | `lake comparator` (v4.36.0) per comparator               | the challenge export's SHA-256 equals its C3 value; generated config = the pinned config plus `external_kernels` for Lean paranoid, nanoda, con-leche and con-ron, never `--paranoid`; output has `… kernel accepts the solution` for those four and `Lean default`, then `Your solution is okay!`, exit 0; each kernel's verdict is a separate entry                                                           |
| C13 | end-of-run integrity                                     | the pristine build listing equals C2's; every challenge export still has its C3 SHA-256; `manifest.txt` re-hashes equal                                                                                                                                                                                                                                                                                         |

- C11 and C12 run one at a time.
- C8 and C10 run min(usable CPUs, MemAvailable ÷ 8 GiB, `--jobs`) workers, at least 1.
- Every check has a timeout (`--timeout-scale`, default 3 × the recorded time of the last recorded pass, else 6 h); a timeout is `fail`.
- A check whose tool is missing or cannot start is `fail`, never skipped.
- The verdict is `pass` only when S0 and every check except C6 passed in this run.
- `--checks <ids>` runs a subset plus the setup and the checks it needs (C5 for C7 to C11, C3 and C11 for C12, C2 for C13); its verdict is `partial`.
- `results.json` is rewritten after each check with `verdict: running` until the end.

### Evidence

A run directory holds `results.json` (`family`, `repo`, `sha`, `toolchain`, `mathlib_rev`, `audit_json_sha256`, `sanity_sha256`, `machine` with CPU model, threads and `MemTotal`, `tools` with name, commit, patch SHA-256 and binary SHA-256 but no path, `started`, `finished`, `checks` each with `id`, `name`, `status`, `seconds`, `peak_rss_kb`, `counts`, `log`, `detail` and per-kernel entries for C12, and `verdict` of `running`/`pass`/`fail`/`partial`), `manifest.txt`, `exports.sha256` and `logs/<id>.log`.

`make audit-record RUN=<dir>` copies a finished run into `docs/audits/<family>/runs/<timestamp>/`:

- logs capped at 1 MiB (first 512 KiB, the line `[... <n> bytes cut ...]`, last 512 KiB);
- `$HOME` replaced by `~`, the run directory by `<run>`, and the hostname by `<host>`;
- when C6 counts any `IO.`, `initialize` or `run_cmd`, the logs of C5 to C11 are replaced by their parsed counts, since audited code could have written them;
- exports never recorded; an existing recorded run never overwritten.

Recording is a docs-only commit to master. Runs older than the newest three per family are deleted from the cache by `make audit-prune`.

### Site

`make audit-site` extracts `docs/audits/` from `origin/master` with `git archive` into a temporary directory, renders it with `render_audit_site.py`, writes `.nojekyll`, and commits the output to `gh-pages` through a separate worktree, pushed as `HEAD:refs/heads/gh-pages`. `index.html` has one row per family (latest verdict, date, machine, total time); each family page has the checks with times, peak memory and per-kernel verdicts, the pinned statements, the sanity theorems, the manifest and export hashes with the reference comparison, and the logs. Every rendered string passes through `html.escape`. The operator enables Pages once (Settings, Pages, branch `gh-pages`).

### Errors

Every failure prints `audit: <family>: <check id>: <reason>` to stderr and records the reason in `results.json`. A failure in S0, C1 or C2 stops the run. Exit codes: 0 pass, 1 fail or partial, 2 invalid `audit.json`.

### Repo integration

- Stage 1's orphan rule exempts `audits/*/Sanity.lean`.
- `tests/test_audit_external.py` and `tests/test_render_audit_site.py` join the `tooling-scripts` shard.
- CLAUDE.md's layout gains `audits/`, the two scripts and the shim. The audit never runs in CI.
- A Backlog row: `make fidelity`'s `lake comparator` sandbox leaves `/run` (and `docker.sock`) reachable; the same shim would close it.

## Testing

Unit tests with fake tool binaries on `PATH`, no Lean:

- header parsing: `module`, each of the five import forms, imports over several lines, an `import` inside a comment ignored, a foreign top-level name and a non-identifier component refused;
- S0: a probe that connects inside, a missing probe binary, an extra environment variable, a present `docker.sock`, a hostname other than `audit` and a shim that leaves `/run` populated each fail;
- C1: a changed challenge byte, a symlinked challenge, an `OAI` import in a challenge, a changed `theorem_names`, a non-empty `definition_names`, an extra permitted axiom and an `external_kernels` key each fail;
- C2: 8 packages, a rev mismatch, a dirty package, a failing `git status` and an empty listing each fail;
- empty output: C3 with no export or 0 declarations, C4 with one `depends on axioms` line missing or one listing `sorryAx`, C5 with 924 modules, C7 with no axioms line, C8 and C10 with 0 modules, C9 with fewer modules than comparators, C10 with a module lacking `checked`, C11 with 0 declarations or a missing theorem, and C12 missing one kernel's line each fail;
- C12: a challenge export whose hash changed after C3 fails before the comparator starts;
- verdict: one failing check gives `fail`, C6 never does, a `--checks` run gives `partial`, a timeout gives `fail`;
- recording: the 1 MiB cap, the `$HOME` and hostname scrubs, the C6-triggered log replacement, refusal to overwrite;
- the shim inserts its arguments before the first `--` only;
- the renderer escapes `<script>` in every field, and writes `.nojekyll`.

## Requirements

- **R1.** `scripts/audit_external.py` exits 0 when S0 and every check C1 to C5 and C7 to C13 pass in the run, 1 when any fails or the run is a `--checks` subset, and 2 on an invalid `audit.json`.
- **R2.** No Lake configuration from the audited repo is ever loaded: every Lake call is `lake -f lakefile.toml` on a `lakefile.toml` the tool generated.
- **R3.** C1 fails unless, per comparator, the fetched config and challenge have the SHA-256s pinned in `audit.json` and are regular files, the challenge imports only `Init`, `Std`, `Lean` and Mathlib, and the config's `theorem_names` equals the pin, its `definition_names` is empty, its `permitted_axioms` is a subset of `{propext, Classical.choice, Quot.sound}`, and it has no `external_kernels` key and no `enable_nanoda: true`.
- **R4.** The solution closure is the transitive import closure of `closure_roots`; setup fails when it reaches a top-level name other than `module_prefix`, `Mathlib`, `Init`, `Std` or `Lean` or a module-name component that is not a plain ASCII identifier, and C5 fails when its size differs from `expected_modules`.
- **R5.** The import parser accepts an optional `module` line and the forms `import`, `public import`, `meta import`, `public meta import` and `import all`.
- **R6.** Every step that runs code or reads artifacts from the audited repo, except C12, runs under `nice -n 10 bwrap` with `--unshare-all --new-session --clearenv --hostname audit`, only `/usr`, `/etc/ld.so.cache`, `/etc/ssl`, `~/.elan` and the tools directory bound read-only from the host, `/run`, `/tmp` and `/var` as tmpfs, the audited tree read-only except `.lake/build`, `.lake/config` and the step's own export directory, and `sol/.lake/packages` as `--tmp-overlay` of `pristine/.lake/packages`.
- **R7.** S0 fails the run unless the probe connects outside the sandbox and fails with `Could not resolve host` inside it, `/run/docker.sock` is absent and an abstract unix socket connect is refused inside it, `uname -n` prints `audit`, the inside environment holds exactly `HOME`, `PATH`, `LANG`, `GLIBC_TUNABLES` and `PWD`, and the comparator shim yields an empty `/run` and hostname `audit`.
- **R8.** C1 to C4 complete before any file of the solution closure is built or loaded, and no solution-closure file is ever placed in `pristine/`.
- **R9.** C2 fails unless `pristine/` has exactly `mathlib_packages` packages, each rev equals the audited manifest's, `git status --porcelain` exits 0 with empty output in each, and the build listing is non-empty; C13 fails unless the build listing equals C2's, each challenge export still has its C3 SHA-256, and `manifest.txt` re-hashes equal.
- **R10.** C4 passes only when `lake env lean Sanity.lean` exits 0 and prints exactly one `depends on axioms` line per name in `sanity_theorems`, each a subset of `{propext, Classical.choice, Quot.sound}`; `audits/beal-385/Sanity.lean` holds named theorems for the `Iff.rfl` link to `BealConjecture.bealConjecture`, the instance `2^3 + 2^3 = 2^4`, counterexamples `7^2 + 2^5 = 3^4`, `2^5 + 7^2 = 3^4`, `1^3 + 2^3 = 3^2`, `0^3 + 1^3 = 1^3` and `1^3 + 0^3 = 1^3`, the `C ≠ 0` redundancy, the unfolded link to `FermatLastTheorem`, `type_of% @OAI.NumberTheory.Beal.fermatLastTheorem = FermatLastTheorem`, counterexamples `3^2 + 4^2 = 5^2`, `0^3 + 1^3 = 1^3` and `1^3 + 0^3 = 1^3` for FLT, and the FLT `c ≠ 0` redundancy.
- **R11.** C3 passes only when the challenge build's only warnings are ``declaration uses `sorry` ``, one per pinned theorem, and each challenge export has a declaration count above 0 and every pinned theorem; C11 passes only when each solution export has a declaration count above 0, every pinned theorem with a value, and only `propext`, `Classical.choice` and `Quot.sound` as `axiom` records.
- **R12.** C7 passes only with exactly one parsed `depends on axioms` line per pinned theorem, each a subset of `{propext, Classical.choice, Quot.sound}`.
- **R13.** C8 and C10 pass only when the modules checked equal `expected_modules`, C9 only when they equal the number of comparators, and C10 only when every module prints `checked <n> declarations`.
- **R14.** lean4lean is built from the `tools.json` commit with `audits/patches/lean4lean-dupskip.patch` applied after its SHA-256 is checked; the patch skips a constant already in the environment only when both are definitions or both theorems with equal name, universe parameters, type and value (and safety for definitions), prints `dupskip: skipped identical duplicate <name>`, and otherwise leaves the replay unchanged.
- **R15.** C12 first checks each challenge export against its C3 SHA-256, then runs v4.36.0 `lake comparator --challenge-from-export --solution-from-export` with a generated config whose `external_kernels` are Lean paranoid, nanoda, con-leche and con-ron, never `--paranoid`, with `COMPARATOR_BWRAP` set to `scripts/audit_bwrap_shim.sh`, and passes only with `… kernel accepts the solution` for those four and `Lean default`, `Your solution is okay!`, and exit 0.
- **R16.** `scripts/audit_bwrap_shim.sh` inserts `--tmpfs /run --hostname audit` immediately before the first `--` argument and passes every other argument unchanged.
- **R17.** C11 and C12 run one at a time; C8 and C10 run min(usable CPUs, MemAvailable ÷ 8 GiB, `--jobs`) workers, at least 1.
- **R18.** A check whose tool is missing, cannot start or exceeds its timeout is `fail`; a `--checks` run's verdict is `partial`; `results.json` is rewritten after every check.
- **R19.** `/usr/bin/time -v` runs inside the sandbox for every sandboxed check, and `results.json` records each check's `peak_rss_kb`.
- **R20.** `make audit-record` copies a run into `docs/audits/<family>/runs/<timestamp>/` with logs capped at 1 MiB as the first and last 512 KiB joined by `[... <n> bytes cut ...]`, `$HOME`, the run directory and the hostname replaced by `~`, `<run>` and `<host>`, the C5 to C11 logs replaced by parsed counts when C6 counts any `IO.`, `initialize` or `run_cmd`, no export file, and refuses to overwrite a recorded run.
- **R21.** `make audit-site` renders from `origin/master`'s `docs/audits/` via `git archive`, passes every rendered string through `html.escape`, writes `.nojekyll`, and commits only to `gh-pages`, pushed as `HEAD:refs/heads/gh-pages`.
- **R22.** `make audit-pins` runs S0, the fetch and the closure computation only, builds and loads no audited module, and prints the closure size and each comparator's config and challenge SHA-256.
- **R23.** Stage 1's orphan rule exempts files matching `audits/*/Sanity.lean`.
- **R24.** Both scripts import only the Python standard library.
- **V1.** A full Beal run on `claude` ends `pass` and is recorded, with times, peak memory, the per-kernel C12 verdicts and the four reference-hash comparisons.
- **V2.** Negative controls in scratch copies, each turning the run to `fail`: a closure module using `axiom cheat : False` (C7, C11, C12); a solution redefining `bealConjecture` with a different body (C12); a closure module whose `elab` writes into `exports/challenge/` (the write fails, or C12's hash check or C13 fails); a lean4lean replay with a same-named duplicate whose value differs (C10).
- **V3.** The patched lean4lean passes all 925 Beal closure modules, and its `dupskip` lines name only auxiliary constants.
- **V4.** After the operator enables Pages, `https://brujack.github.io/math-proofs/` shows the Beal page.
- **N1.** No `.lean` file from the audited repo is tracked in this repo.
- **N2.** No GitHub workflow runs the audit or deploys the site.
- **N3.** The audit does not change this repo's `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`.
- **N4.** No export file (`*.ndjson`, `*.ndjson.zst`) is committed.
- **N5.** No recorded file contains the operator's home path or the machine's hostname.
- **N6.** The audit never runs the standalone comparator, landrun or `lake comparator --paranoid`.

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

## Multi-Lens Review, round 2

Reviewed at commit: `bdd8b8a` (body revised after round 1; four independent reviewers, round-1 section framed as history)

### Goal-Fit

Finding: (1) the example `audit.json` omitted the FLT comparator, so the closure from `GCD` alone is 924 against `expected_modules: 925`, FLT was never compared, and a per-family target list could not reproduce Sutherland's per-challenge hashes; (2) C15's standalone comparator builds the solution itself under landrun (its README: landrun escape fixed only in Linux 7.1; this host runs 7.0), so the claim that it reads only exports was false; (3) C14 under `--paranoid` adds the bundled lean4lean, which cannot read v4.34 exports; (4) C4 passed on an empty `Sanity.lean` and no `sanity_sha256` was recorded; (5) C12 exit-only; (6) C2's timing contradicted itself.
Assumption: C14 fits in memory on `claude`; settled by the D4 probe (1 h 33 min, passes; Measurements).
Disposition: Addressed (operator, 2026-12-17) — FLT comparator, `closure_roots`, per-comparator targets; C15 dropped (D2); generated `external_kernels`, never `--paranoid` (R15, N6); C4 counts `#print axioms` lines, `sanity_sha256` recorded; C2 split into C2 and C13.

### Ergonomics

Finding: (1) blocker: a read-only `.lake/packages` breaks `lake build` (Lake writes `.hash` files under packages and `.lake/config` at the root; `sol/` had no manifest); fix with `--overlay-src`/`--tmp-overlay`; (2) vacuous passes in C2 (0 packages, empty listings), C4, C9, C12; (3) C3's export targets unspecified, and the comparator needs its primitives; (4) no `--checks` dependency closure, no per-check timeout, `results.json` only at the end, no retention (about 12 GB a run); (5) no `nice` or `--jobs` on the shared box; (6) no discovery mode for a second family's pins; (7) tool-build cache undefined.
Assumption: C10's wall time keeps a one-run verdict workable; settled by the D3 probe (925 modules in 719 s, 16 in parallel).
Disposition: Addressed (operator, 2026-12-17) — overlay and writable `.lake/config`, manifest copied; package count, git exit code, non-empty listing; per-comparator targets; `--checks` closure, timeouts, progressive `results.json`, `make audit-prune`; `nice -n 10` and `--jobs`; `make audit-pins`; tool cache key.

### Risk

Finding: (1) C15 runs audited build code outside the wrapper; (2) Lake's comparator sandbox (`Lake/CLI/Check.lean:170-178`) leaves `/run/docker.sock` reachable; fix with a `COMPARATOR_BWRAP` shim adding `--tmpfs /run`; (3) audited code can read `/etc` (machine-id, ssh host keys, hosts) and `uname -n` returns the hostname; logs recorded verbatim; (4) C1 pinned the config hash but not `definition_names` (7 configs non-empty), `permitted_axioms` or `external_kernels`; (5) the site escaped only `results.json` values, no `.nojekyll`, no identifier rule on module names; (6) C9 exit-only, and C14's required lines omitted lean4lean. Probed and sound: abstract-socket connect refused, no `docker.sock`, `~/.elan` and `/etc` read-only, `/proc` private.
Assumption: the standalone comparator only judges exports; refuted by its README (it builds under landrun); C15 dropped.
Disposition: Addressed (operator, 2026-12-17) — C15 dropped (D2); shim `scripts/audit_bwrap_shim.sh` (R16), probed in S0; minimal `/etc`, `--hostname audit`, hostname scrub and C6-triggered log replacement (R20); C1 semantic pins (R3); escape every string, `.nojekyll`, identifier rule (R4, R21); C9 count; Backlog row for `make fidelity`'s `/run` gap.

### Adversarial Spec Review (comparison/judge design)

Finding: (1) blocker: the bundled v4.36.0 `con-leche` and `con-ron` have no `--compare` or `--olean` mode (`strings`), so C12 and C13 could never pass; Sutherland used an unpublished `con-leche-compare` build; (2) FLT outside the comparator scope (as Goal-fit 1); (3) PASS bias: solution code could overwrite the challenge export before the comparator reads it, and `--challenge-from-export` does not check the export; (4) vacuous passes in C2, C4 (a sanity theorem through the imported sorried challenge uses `sorryAx` silently), C9, C12; (5) the Mathlib cache is never checked against source; (6) C14's kernel selection, working directory and primitive targets unspecified; (7) the FLT link was Mathlib's own body and FLT's `a, b ≠ 0` lacked counterexamples (every Beal counterexample checked correct); (8) the `sorry` warning uses backticks.
Assumption: v4.36 `lake comparator` accepts v4.34.1 exports and prints a line per kernel; settled by the D4 probe.
Disposition: Addressed (operator, 2026-12-17) — C12/C13 dropped (D1); separate export directories, hash check before the comparator and in C13; C4 axioms lines; C9 count; Sutherland's targets reproduce his challenge export hash, independent evidence on the Mathlib cache (Measurements); generated config, no project needed; unfolded FLT link, `type_of%` link and FLT counterexamples; backtick string pinned.

Operator decisions on round 2 (2026-12-17): "D1 drop, d2 drop, d3 probe, d4 probe, rest addressed." and, after the D3 probe, "A" (our own duplicate-skip patch for lean4lean). Probe results are in Measurements: D4 passes with all five kernel lines; D3 906 of 925 stock, the 19 failures all duplicate declarations, all 19 passing with the patch.
