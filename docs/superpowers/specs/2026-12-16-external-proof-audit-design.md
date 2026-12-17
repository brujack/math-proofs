# External proof audit: re-checking a published Lean proof on our own machine

- **Date:** 2026-12-16
- **Status:** Approved (operator, 2026-12-17: "Spec good. Dispositions accepted")
- **Approved:** 2026-12-17, operator: "Spec good. Dispositions accepted"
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
- Round 3: per-module `leanchecker` is dropped (`--fresh` replays every closure constant with the same kernel); a pinned reference export hash that does not match fails the run, and a comparator without one is shown as "Mathlib unattested"; `lake comparator` runs inside our own wrapper with `--inadvisably-no-sandbox`; `gh-pages` is published with `git commit-tree` and `update-ref`; the logs of C5 to C11 are never published.

## Measurements (2026-12-16 and 2026-12-17, scratch workspace on `claude`)

All on `openai/math@d8a83e9`, Lean v4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

| What                                                                                                                                                                                                             | Result                                                                                                                                                                                                                            | Population                                                                                               |
| ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------- |
| Import closure of `OAI.NumberTheory.Beal.GCD` alone / with `OAI.NumberTheory.Beal.FermatLastTheorem`                                                                                                             | 924 / 925 modules, 176,218 lines for 925; external imports only `Mathlib` and `Lean`                                                                                                                                              | header parse of the sparse clone; Sutherland reports 924 and 925                                         |
| Module-system use in the closure                                                                                                                                                                                 | 918 of 925 files start with `module`; import forms `public import` 1786, `import` 841, `public meta import` 9, `import all` 7, `meta import` 3                                                                                    | the 925 copied files                                                                                     |
| Families a Mathlib-only closure covers                                                                                                                                                                           | 428 of 457 comparator configs; 29 import other packages (`PrimeNumberTheoremAnd` 17, `StrongPNT` 9, others); 7 configs have a non-empty `definition_names`                                                                        | every comparator config at `d8a83e9`                                                                     |
| `lake build --wfail` of the 925 modules                                                                                                                                                                          | pass, 0 warnings, 5 min 40 s wall                                                                                                                                                                                                 | Mathlib from the cache                                                                                   |
| `leanchecker --fresh OAI.NumberTheory.Beal.FermatLastTheorem`                                                                                                                                                    | exit 0, 22 min 24 s, about 5.6 GiB resident                                                                                                                                                                                       | one module covering both theorems                                                                        |
| lean4export `v4.34.0` (`076e8e57707e813375e8f9da8bf989799ace9680`) built with v4.34.1, with Sutherland's `Beal.targets.txt` (34 names) and `FermatLastTheorem.targets.txt` | Beal challenge 3,554,184 bytes, SHA-256 `069d854b…`; Beal solution 1,317,659,173 bytes, `b9e4094e…`; FLT challenge `cc06f4cb…`, FLT solution `5f1e6f05…`; **all four byte-identical to Sutherland's published hashes**; solution export 72 s, 5.4 GiB peak | Beal and FLT, both from the same Mathlib cache |
| Content of a one-target solution export of `OAI.NumberTheory.Beal.GCD`                                                                                                                                           | 100,340 theorems; 12,833 named `OAI.*` or `BealConjecture.*`, all with a value; exactly 3 axioms: `propext`, `Classical.choice`, `Quot.sound`                                                                                     | one export; `importModules` defaults to `level := .private` (v4.34.1 `Lean/Environment.lean:2440`)       |
| v4.36.0 `lake comparator` from the exports, config with `external_kernels` (Lean paranoid, nanoda, con-leche, con-ron), no `--paranoid`, a `COMPARATOR_BWRAP` shim adding `--tmpfs /run --hostname audit` | Beal and FLT: `Lean paranoid`, `con-leche`, `con-ron`, `nanoda` and `Lean default` each print `… kernel accepts the solution`; `Your solution is okay!`, exit 0; Beal 1 h 33 min 40 s, FLT 1 h 26 min 31 s, at nice 10; con-leche and con-ron each print `accepted 125664 declarations` (Beal) and `accepted 125666 declarations` (FLT), equal to the export's `thm`, `def`, `inductive`, `opaque` and `axiom` records (`quot` records excluded) | Beal and FLT, one run each; Sutherland's Beal run took 47 min 54 s |
| Stock lean4lean at `0048ed71e784ecb5344de3c056cc415e8564f016` (its v4.34.0 bump) built with v4.34.1, per closure module, 16 in parallel                                                                          | 906 of 925 pass in 719 s; all 19 failures are `(kernel) constant has already been declared` on auxiliary constants such as `…SweepData.labels.congr_simp`                                                                         | the 925 modules                                                                                          |
| The same lean4lean with the duplicate-skip patch (Tools section)                                                                                                                                                 | the 19 modules pass, each skipping 1 to 3 identical duplicates                                                                                                                                                                    | the 19 failing modules; the 906 not yet re-run with the patched build                                    |
| Compile-time code in the closure                                                                                                                                                                                 | 13 sites, all pure MetaM/TacticM/CoreM; zero `IO`, `EIO`, `BaseIO`, `unsafe*IO`, `FilePath`, `IO.Process`, `getEnv`, `#eval`, `run_cmd`, `initialize`, `extern`, `implemented_by`, `unsafe`                                       | the 925 files, read by an independent agent                                                              |
| bwrap `--ro-bind / /` with `--unshare-net` | unix sockets connectable (`/run/docker.sock`, operator in group `docker`), environment inherited | the first wrapper only. v4.36.0 Lake passes `--tmpfs /run --tmpfs /var` (`forbiddenPaths`, `Lake/CLI/Check.lean:329`) to its build, export and kernel spawns; only `safeResolveWorkspace` and `safeResolveDeps` (lines 282 and 324) leave `/run` reachable |
| A hardened wrapper (`--unshare-all --clearenv`, `/run` tmpfs, `~/.elan` read-only) | environment holds only `HOME`, `PATH`, `LANG`, `GLIBC_TUNABLES`, `PWD`; `/run` empty; abstract connect to a non-existent name refused; `uname -n` `audit` with `--hostname`; with only `ld.so.cache` and `ssl` under `/etc`, `curl https://github.com` fails `(6)` **even with the network shared**, while `curl http://1.1.1.1/` exits 0 shared and 7 unshared; a `--tmp-overlay` write never reaches the lower layer; Lake's git calls (`rev-parse`, `diff --exit-code`, `remote get-url`) succeed | probes on the scratch wrapper with the whole workspace writable; the R6 line itself has not yet run a build |
| Lake writes outside `.lake/build` | `.hash` files under `.lake/packages/*` that `cache get` left missing (4 in the scratch tree, 3 more written by `lake env` alone), by an unguarded `IO.FS.writeFile` (`Lake/Build/Common.lean:401-408`); `.lake/config/<idx>/lakefile.olean` per dependency with a `lakefile.lean`, reused whenever its trace (idx, name, config hash, platform, Lean hash) matches, then imported with initializers enabled (`Lake/Load/Lean/Elab.lean:38,115,264-281`) | Lake v4.34.1 source and the scratch workspace |
| Module selection by `leanchecker` (without `--fresh`) and lean4lean | both select every module with the target as a name prefix (`target.isPrefixOf m`); 18 of the 925 closure modules are prefixes of others, so 925 invocations replay 1,090 modules; `-v` prints one `replaying <m>` line per module; lean4lean prints one `checked <n> declarations` total per invocation | v4.34.1 `LeanChecker.lean`, lean4lean `Main.lean`, the 925 module names |
| `#print axioms` output | two forms: `'<n>' depends on axioms: [...]` and `'<n>' does not depend on any axioms` (v4.34.1 `Lean/Elab/Print.lean:243-245`) | Lean source |
| Toolchain selection | `elan` has no default toolchain here; `lake` in a tree without `lean-toolchain` fails `no default toolchain configured`; lean4export's pinned commit names v4.34.0, which is not installed | this machine |
| Nested bwrap                                                                                                                                                                                                     | fails: `No permissions to create a new namespace` (`apparmor_restrict_unprivileged_userns=1`)                                                                                                                                     | this machine                                                                                             |

Facts that shape the design:

- OpenAI's `lean/lakefile.lean` contains a `run_cmd` (line 307) that runs `git clone` and `git apply` while Lake elaborates it. The audit never loads any Lake configuration from the audited repo, and every Lake call names its file with `-f`, because Lake prefers `lakefile.lean` over `lakefile.toml` (`Lake/Load/Package.lean:112-115`).
- `lake comparator --challenge-from-export` does not check that the export matches the challenge, so the audit protects the challenge export itself.
- `--paranoid` adds the bundled lean4lean, which cannot read v4.34 exports; C12 never passes it.
- A tampered Mathlib cache changes both exports identically, so C12's comparison cannot see it. For Beal and FLT the byte-identical match with Sutherland's exports, built from his own Mathlib, is the evidence that the cache is clean; a comparator without a reference hash has no such evidence.

## Design

### Units

| Unit                                                                                                    | Does                                                                                                                                        | Depends on                                                              |
| ------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------- |
| `scripts/audit_external.py`                                                                             | runs one family's audit into a run directory; `--pins` prints the values `audit.json` needs; `--record` copies a finished run into the repo | `audits/<family>/`, `audits/tools.json`, bwrap 0.11 or later, elan, git |
| `scripts/render_audit_site.py`                                                                          | turns recorded runs into static HTML                                                                                                        | a directory of recorded runs                                            |
| `audits/<family>/audit.json`, `audits/<family>/Sanity.lean`, `audits/<family>/<comparator>.targets.txt` | the reviewed inputs of one family                                                                                                           | nothing                                                                 |
| `audits/tools.json`, `audits/patches/<name>.patch`                                                       | tool pins per audited toolchain, and our reviewed lean4lean patch                                                                           | nothing                                                                 |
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

- `toolchain` and `mathlib_rev` are assertions against the audited `lean-toolchain` and `lake-manifest.json`. `mathlib_packages` is the package count of `pristine/` (Mathlib and its dependencies: 9 for Beal); each of those packages' rev must equal the audited manifest's entry of the same name (the audited manifest lists 59 packages, the other 50 are never fetched).
- `expected_dupskips` (optional) is the sorted list of constant names the patched lean4lean may skip as identical duplicates; when present, C10's set must equal it.
- `lean_options` stands in for the audited `lakefile.lean` options, which are never evaluated.
- `closure_roots` names the modules whose transitive imports form the solution closure; `expected_modules` pins its size.
- A comparator's `targets` file lists lean4export targets: the pinned theorem names, the three permitted axioms, and the comparator's primitive and builtin names (`primitiveTargets` in v4.36.0 `Lake/CLI/Check.lean`). The file is whitespace-separated names. For Beal and FLT these are Sutherland's published lists; the exports built from them are byte-identical to his (Measurements).
- The reference hash fields are optional. When present, a mismatch fails C3 or C11; when absent, the comparator's result and its site row say "Mathlib unattested".
- `make audit-pins FAMILY=<f>` runs S0, the fetch and the closure computation only, runs no audited code, and prints the closure size and each comparator's config and challenge SHA-256, for the operator to review into `audit.json`. It accepts a partial `audit.json`: only `family`, `repo`, `sha`, `subdir`, `module_prefix`, `closure_roots` and each comparator's `name`, `config` and `challenge` are required, and `<64 hex>` placeholders are allowed. For a comparator with no `targets` file it writes a draft one: the config's `theorem_names`, the three permitted axioms and v4.36.0's `primitiveTargets` names.

`audits/tools.json` maps each audited toolchain to pins of `lean4export` and `lean4lean` (repository URL, 40-hex commit, optional patch path and SHA-256); for v4.34.1 lean4lean names `audits/patches/lean4lean-dupskip.patch`. Patches hold no `lean-toolchain` hunk: the tool build writes the audited `toolchain` into each tool's `lean-toolchain` before building. These two are built from source because they read `.olean` files, which only a build with the audited toolchain can read; the v4.36.0 bundled kernels read lean4export's NDJSON (format `3.1.0`) instead.

### Sanity theorems

`audits/<family>/Sanity.lean` imports only the challenge modules and Mathlib, holds named theorems and no `example` or `axiom`, and ends with one `#print axioms` per name in `sanity_theorems`; the theorem names declared in the file equal `sanity_theorems`. For Beal:

- **Link:** `theorem beal_unfold : BealConjecture.bealConjecture ↔ <hand copy> := Iff.rfl`, so every later theorem about the hand copy is about the challenge's definition.
- **Satisfiable:** `2^3 + 2^3 = 2^4` meets every hypothesis, with `1 < Finset.gcd {2, 2, 2} id`.
- **One counterexample per hypothesis**, each breaking only that hypothesis, stated as the negation of the hand copy with that hypothesis removed: `2 < x` by `7^2 + 2^5 = 3^4`; `2 < y` by `2^5 + 7^2 = 3^4`; `2 < z` by `1^3 + 2^3 = 3^2`; `A ≠ 0` by `0^3 + 1^3 = 1^3`; `B ≠ 0` by `1^3 + 0^3 = 1^3`; each has gcd 1.
- **Redundancy:** `C ≠ 0` has no counterexample, since `A ≠ 0` forces `C^z ≥ 1`; a theorem states the hand copy without `C ≠ 0` is equivalent to the hand copy.
- **Fermat's Last Theorem:** `theorem flt_unfold : FermatLastTheorem ↔ ∀ n ≥ 3, ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a^n + b^n ≠ c^n`, proved by unfolding; `theorem flt_type : type_of% @OAI.NumberTheory.Beal.fermatLastTheorem = FermatLastTheorem := rfl` against the challenge's declaration; counterexamples `3^2 + 4^2 = 5^2` for `n ≥ 3` and `0^3 + 1^3 = 1^3` for `a ≠ 0`, `1^3 + 0^3 = 1^3` for `b ≠ 0`; and a redundancy theorem for `c ≠ 0`.

### Workspace

Each run gets a fresh directory `~/.cache/math-proofs/audit/runs/<family>/<UTC %Y%m%dT%H%M%SZ>/`:

- `src/`: blobless sparse clone at `sha`, with `GIT_LFS_SKIP_SMUDGE=1`; fails unless `HEAD` equals `sha`.
- `pristine/`: our own Lake project (one `mathlib` require at `mathlib_rev`, `leanOptions` from `lean_options`), the pinned challenge files copied from `src/`, and `Sanity.lean`. A generated `lean-toolchain` holds `toolchain`. `lake -f lakefile.toml update` and `lake exe cache get` run here with network, outside the sandbox: they run only Mathlib's code. No solution-closure file is ever placed here. Sandboxed steps in `pristine/` see its packages through `--overlay-src pristine/.lake/packages --tmp-overlay pristine/.lake/packages`, so Lake's `.hash` writes land in a tmpfs.
- `sol/`: the solution closure copied byte for byte from `src/`, pristine's `lake-manifest.json` copied in, a generated `lean-toolchain`, and a generated `lakefile.toml` (one `mathlib` require, `leanOptions` from `lean_options`, library `AuditSolution` with `globs = ["<prefix>.+"]`). Sandboxed steps see `pristine/.lake/packages` as `sol/.lake/packages` through `--overlay-src pristine/.lake/packages --tmp-overlay sol/.lake/packages`, so Lake's hash writes land in a tmpfs and the host packages never change.
- `exports/challenge/` and `exports/solution/`: separate directories, each writable only during its own export step. `exports.sha256` gets one line per export as it is written: two per comparator.
- `cmp/`: the generated comparator configs; C12's working directory.
- `manifest.txt`: written right after C5, the SHA-256 and path of every file under `sol/.lake/build`, sorted by path; it must list one `.olean` per closure module. C5 fails if any path under `sol/.lake/build` has a character outside `A-Z a-z 0-9 _ . / -`, so the file names audited code chooses cannot break the line format.

The closure is computed from each file's header: an optional `module` line, then any mix of comments and `import`, `public import`, `meta import`, `public meta import` and `import all` lines, ending at the first other command. Every module-name component must be a plain ASCII identifier, and every top-level name must be `module_prefix`, `Mathlib`, `Init`, `Std` or `Lean`; anything else fails setup.

### Sandbox

One wrapper runs every step that executes code or reads artifacts from the audited repo, C12 included:

```
nice -n 10 bwrap --unshare-all --new-session --die-with-parent --clearenv --hostname audit
  --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/sbin /sbin
  --symlink usr/lib /lib --symlink usr/lib64 /lib64
  --ro-bind /etc/ld.so.cache /etc/ld.so.cache --ro-bind /etc/ssl /etc/ssl
  --proc /proc --dev /dev --tmpfs /tmp --tmpfs /run --tmpfs /var
  --dir /home/audit --ro-bind $HOME/.elan /home/audit/.elan --ro-bind <tools> /tools
  the run directory at /w, read-only; the writable set of the step (below);
  /w/<tree>/.lake/packages as a tmp-overlay of <run>/pristine/.lake/packages
  --setenv HOME /home/audit --setenv PATH /home/audit/.elan/bin:/usr/bin:/bin --setenv LANG C.UTF-8
  --setenv GLIBC_TUNABLES glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1   (every step but C12)
```

- No host path is visible inside the sandbox: the run directory is `/w`, the tools `/tools`, `HOME` `/home/audit`. Audited code therefore cannot read the operator's home path or the run directory's host path to encode into its output. (Unmeasured: elan resolving toolchains under `/home/audit/.elan`; S0 checks it.)
- Every Lake call on `src/`, `pristine/` or `sol/` is `lake -f lakefile.toml`; each check runs as `/usr/bin/time -v <cmd>` inside the wrapper.
- Writable sets: C3 writes `pristine/.lake/build`, `pristine/.lake/config` and `exports/challenge/`; C4 writes `pristine/.lake/build` and `pristine/.lake/config`; a tool build writes only that tool's own build directory. In `sol/`, one trusted prep step, `lake -f lakefile.toml env true` before any closure module is built or loaded, may write `.lake/config`; C5 may write `.lake/build` only; C7, C9 and C10 write nothing; C11 writes only `exports/solution/`. `.lake/config` is read-only from C5 on, so code run during C5 cannot plant a dependency config that later `lake env` calls would import.
- Before each of C7 and C9 to C11, and in C13, `sol/.lake/build` must re-hash to `manifest.txt`.
- **S0** runs first:
  - `curl -sS -m5 -o /dev/null http://1.1.1.1/` must exit 0 outside the wrapper (positive control) and exit 7 inside it;
  - S0 listens on its own abstract unix socket `@math-proofs-audit-<pid>` outside; a connect from outside must succeed (positive control) and the same connect from inside must be refused;
  - inside, `lake --version` under the run's toolchain must exit 0, `/run/docker.sock` must be absent, `uname -n` must print `audit`, and `env` must list exactly `HOME`, `PATH`, `LANG`, `GLIBC_TUNABLES` and `PWD`;
  - a missing probe binary or any other outcome fails the run.
- **Tool builds:** sources and dependencies are fetched outside with network at pinned commits, the patch is applied and its SHA-256 checked, then the build runs inside the wrapper with no network. Built binaries are cached under `~/.cache/math-proofs/audit-tools/<toolchain>/<name>-<commit>-<patch sha12>/` and reused while that key matches.
- **C12** runs `/home/audit/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lake comparator --inadvisably-no-sandbox --challenge-from-export … --solution-from-export …` inside the wrapper, in `cmp/`, with both export directories read-only. bwrap cannot nest here, so Lake's own per-kernel sandbox is replaced by ours, which also contains Lake's parse of the exports and all five kernels. The binary is named by absolute path and `cmp/` holds no `lean-toolchain`, so no toolchain lookup is involved. C12 runs without `GLIBC_TUNABLES`, because Lake starts each kernel with 4 threads and the 1 h 34 min figure was measured without them. Lake prints `WARNING: Sandbox disabled, this run is not trustworthy.`; the site explains that our wrapper replaces Lake's sandbox.

### Checks

Everything about the challenge (S0 to C4) runs before any file of the solution closure is built or loaded.

| Id  | Check                                                    | Pass                                                                                                                                                                                                                                                                                                                                                                                                            |
| --- | -------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| S0  | sandbox self-test                                        | as in Sandbox                                                                                                                                                                                                                                                                                                                                                                                                   |
| C1  | challenge pins and rules                                 | per comparator: the fetched config and challenge hash to their pins and are regular files; the challenge imports only `Init`, `Std`, `Lean` and Mathlib; the config's `theorem_names` equals the pin, `definition_names` is empty, `permitted_axioms` ⊆ `{propext, Classical.choice, Quot.sound}`, and it has no `external_kernels` and no `enable_nanoda: true`                                                |
| C2  | pristine Mathlib                                         | exactly `mathlib_packages` packages; each rev equals the audited manifest's; `git -C <pkg> status --porcelain` exits 0 with empty output in each; a size-and-mtime listing of every `pristine/.lake/packages/*/.lake/build` is taken and is non-empty                                                                                                                                                           |
| C3  | challenge build and export, in `pristine/`               | `lake build` of the challenge modules exits 0 with warnings only ``declaration uses `sorry` ``, one per pinned theorem name; per comparator, lean4export with the comparator's targets writes `exports/challenge/<name>.ndjson` with a declaration count above 0 and every pinned theorem present; its SHA-256 is recorded; a pinned reference that differs fails, and none is "unattested" |
| C4  | sanity theorems                                          | `Sanity.lean` has no `example` or `axiom` and declares exactly `sanity_theorems`; `lake env lean Sanity.lean` in `pristine/` exits 0 and prints exactly one `#print axioms` result per name and nothing else, each `depends on axioms: [...]` with a subset of `{propext, Classical.choice, Quot.sound}` or `does not depend on any axioms` (the empty set)                                                                                                                                                                                                  |
| C5  | solution build                                           | after the prep step, `lake build --wfail AuditSolution` exits 0; the built module set equals the closure; its size equals `expected_modules`; `manifest.txt` is written                                                                                                                                                                                                                                                                                         |
| C6  | source scan                                              | information only: counts of `axiom`, `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `ofReduceBool`, `skipKernelTC`, `run_cmd`, `initialize`, `IO.`, `unsafe`, `decide +kernel`                                                                                                                                                                                                                  |
| C7  | `#print axioms` (in-band corroboration)                  | one `#print axioms` result per pinned theorem across all comparators, in either form, each a subset of the three axioms; the site labels it corroboration, since `lean` runs the closure's initializers and the out-of-band axiom checks are C11 and C12                                                                                                                                                                                                                 |
| C9  | `leanchecker --fresh` per comparator's `solution_module` | `leanchecker -v --fresh` exits 0 for each and prints `replaying <solution_module> with --fresh`                                                                                                                                                                                                                                                                                                                                               |
| C10 | patched lean4lean `-v` per closure module                | exit 0 for each invocation, and its last line `checked <n> declarations` with n ≥ 1, or n = 0 for a module whose header parse finds no command after its imports (2 in Beal: `ProbeCalculus.ProbeLaws`, `WindowPrice.LocalLaws`); the set of distinct `replaying <m>` names equals the closure (prefix selection replays some modules more than once); the `dupskip:` names recorded, and equal to `expected_dupskips` when it is present                                                                                                                                                                                                                                                         |
| C11 | solution export per comparator                           | `exports/solution/<name>.ndjson` has a declaration count above 0; every pinned theorem is present with a value; every `axiom` record is one of the three; SHA-256 recorded; a pinned reference that differs fails, and none is "unattested"                                                                                                                                                                                   |
| C12 | `lake comparator` (v4.36.0) per comparator               | the challenge export's SHA-256 equals its C3 value; generated config = the pinned config plus `external_kernels` for Lean paranoid, nanoda, con-leche and con-ron, never `--paranoid`; output has `… kernel accepts the solution` for those four and `Lean default`, then `Your solution is okay!`, exit 0; con-leche's and con-ron's `accepted <n> declarations` are equal and equal the C11 export's `thm`, `def`, `inductive`, `opaque` and `axiom` records; each kernel's verdict is a separate entry                                                           |
| C13 | end-of-run integrity                                     | the pristine build listing equals C2's; `exports.sha256` has two lines per comparator and every export still matches its line; `sol/.lake/build` re-hashes to a non-empty `manifest.txt`                                                                                                                                                                                                                                                                                         |

- C11 and C12 run one at a time.
- C8 is retired (round 3); ids are not reused.
- C10 runs min(usable CPUs, MemAvailable ÷ 8 GiB, `--jobs`) workers, at least 1.
- Every check has a timeout: 3 × the time of the last recorded pass × (that pass's workers ÷ this run's workers), else 6 h; `--timeout-scale` replaces the 3.
- `make audit` takes hours; run it in the background. `--die-with-parent` ends the sandbox with the session that started it.
- A check ends `pass`, `fail` or `error`. `fail` is a judgment against the artifact: a kernel, a count, a hash or a rule rejected it. `error` means the check could not reach a judgment: its tool is missing or cannot start, it timed out, it was killed by a signal (out of memory included), or Lake's comparator exited 2 (`cannotRun`). Nothing is skipped.
- The verdict is `pass` only when S0 and every check except C6 passed in this run; `fail` when any check failed; otherwise `error` when any check errored. The site shows `error` as "could not complete", never as a rejection.
- `--checks <ids>` always runs S0 and C1 to C4 first, then the subset plus the checks it needs (C5 for C7 and C9 to C11, C11 for C12, C5 for C13); its verdict is `partial`.
- `results.json` is rewritten after each check with `verdict: running` until the end.

### Evidence

A run directory holds `results.json` (`family`, `repo`, `sha`, `toolchain`, `mathlib_rev`, `inputs` with the git blob SHA of `scripts/audit_external.py`, `audit.json`, `Sanity.lean`, each targets file, `tools.json` and each patch, `tree_clean` (no tracked file of this repo differed from `HEAD` at start), `machine` with CPU model, threads and `MemTotal`, `tools` with name, commit, patch SHA-256 and binary SHA-256 but no path, `started`, `finished`, `checks` each with `id`, `name`, `status`, `seconds`, `peak_rss_kb`, `counts`, `log`, `detail` and per-kernel entries for C12, and `verdict` of `running`/`pass`/`fail`/`error`/`partial`), `manifest.txt`, `exports.sha256` and `logs/<id>.log`.

`make audit-record RUN=<dir>` refuses a run whose `verdict` is `running` or `partial`, whose `tree_clean` is false, or any of whose `inputs` differs from the blob at `origin/master`: a recorded result is always about reviewed inputs. Otherwise it copies the run into `docs/audits/<family>/runs/<timestamp>/`:

- logs capped at 1 MiB (first 512 KiB, the line `[... <n> bytes cut ...]`, last 512 KiB);
- `$HOME` replaced by `~`, the run directory by `<run>`, and the hostname by `<host>` only where it stands alone (not preceded by a word character, `/` or `-`, not followed by a word character or `-`), so `/tmp/claude-1000` stays intact;
- text audited code can choose is never recorded. That covers:
  - the logs of C5 to C11, of which `results.json` carries the parsed counts;
  - the `detail` of C5 to C11, replaced by a fixed reason code;
  - the `dupskip:` names, replaced by their count and the SHA-256 of the sorted list;
  - `manifest.txt`, replaced by its SHA-256 and line count;
  - every C12 log line outside Lake's fixed vocabulary (`Running <kernel> kernel on solution`, `<kernel> kernel accepts the solution`, `<kernel>: accepted <n> declarations (--verified)`, `Your solution is okay!`, the sandbox warning), replaced by a count of withheld lines.
  The raw files stay in the run directory;
- exports never recorded; an existing recorded run never overwritten.

Recording is a docs-only commit to master. Runs older than the newest three per family are deleted from the cache by `make audit-prune`.

### Site

`make audit-site` extracts `docs/audits/` from `origin/master` with `git archive` into a temporary directory, renders it with `render_audit_site.py`, writes `.nojekyll`, and builds a commit of it with `git commit-tree` (parent: the current `gh-pages` tip, if any) and `git update-ref refs/heads/gh-pages`, from a master-based worktree, and pushes it as `<sha>:refs/heads/gh-pages`. No checkout of `gh-pages` exists, so the repo's commit and push hooks need no exemption. `index.html` has one row per family (latest verdict, date, machine, total time); each family page has the checks with times, peak memory and per-kernel verdicts, the pinned statements, the sanity theorems, the manifest and export hashes with the reference comparison ("Mathlib unattested" where no reference is pinned), and the recorded logs. Every rendered string passes through `html.escape`. The renderer re-checks each run's `inputs` against the blobs in the rendered commit and marks a run whose inputs differ "inputs not reviewed". The operator enables Pages once (Settings, Pages, branch `gh-pages`).

### Errors

Every failure prints `audit: <family>: <check id>: <reason>` to stderr and records the reason in `results.json`. A failure in S0, C1 or C2 stops the run. Exit codes: 0 pass, 1 fail or partial, 2 invalid `audit.json`, 3 error.

### Repo integration

- Stage 1's orphan rule exempts `audits/*/Sanity.lean`.
- `tests/test_audit_external.py` and `tests/test_render_audit_site.py` join the `tooling-scripts` shard.
- CLAUDE.md's layout gains `audits/` and the two scripts. The audit never runs in CI.
- A Backlog row: `make fidelity`'s `lake comparator` resolve step (`safeResolveWorkspace`, `safeResolveDeps`) runs with network and without `--tmpfs /run`, so `/run/docker.sock` is reachable there.

## Testing

Unit tests with fake tool binaries on `PATH`, no Lean:

- header parsing: `module`, each of the five import forms, imports over several lines, an `import` inside a comment ignored, a foreign top-level name and a non-identifier component refused;
- S0: an IP connect that succeeds inside or fails outside, an abstract connect that fails outside or succeeds inside, a missing probe binary, an extra environment variable, a present `docker.sock` and a hostname other than `audit` each fail;
- C1: a changed challenge byte, a symlinked challenge, an `OAI` import in a challenge, a changed `theorem_names`, a non-empty `definition_names`, an extra permitted axiom and an `external_kernels` key each fail;
- C2: 8 packages, a rev mismatch, a dirty package, a failing `git status` and an empty listing each fail;
- C4 and C7 parse both `#print axioms` forms: `does not depend on any axioms` passes as the empty set; a missing result, one listing `sorryAx`, an `axiom` in `Sanity.lean` and a declared theorem missing from `sanity_theorems` each fail;
- empty output: C3 with no export or 0 declarations, C5 with 924 modules, C9 without its `replaying … with --fresh` line, C10 with `checked 0 declarations`, a missing `checked` line or a `replaying` set short of the closure, C11 with 0 declarations or a missing theorem, C12 missing one kernel's line or with unequal con-leche and con-ron counts, and C13 with an empty `manifest.txt` or `exports.sha256` each fail;
- a pinned reference hash that differs fails C3 and C11; an absent one gives "unattested";
- a `sol/.lake/build` file changed after C5 fails the next check's re-hash;
- timeout: scaled by the worker ratio;
- C12: a challenge export whose hash changed after C3 fails before the comparator starts;
- verdict: one failing check gives `fail`, C6 never does, a `--checks` run gives `partial`; a timeout, a missing tool, a signal kill or comparator exit 2 gives `error` (exit 3) when nothing failed, and `fail` wins over `error`;
- C10: an import-only module passes with `checked 0 declarations`, a module that declares something fails with it; a forged earlier `checked` line is ignored; a `dupskip` set different from `expected_dupskips` fails;
- C5: a build path with a newline or a space fails;
- recording: a changed `audit.json`, `Sanity.lean`, targets file, `tools.json`, patch or script blob, `tree_clean` false, and `running` or `partial` each refused; C12 lines outside the vocabulary withheld; the renderer marks a run with changed inputs;
- recording: the 1 MiB cap, the `$HOME` and stand-alone hostname scrubs (`/tmp/claude-1000` untouched), no C5 to C11 log recorded, refusal to overwrite;
- `audit-pins` on a partial `audit.json` with placeholders, and its draft targets file;
- the renderer escapes `<script>` in every field, and writes `.nojekyll`.

## Requirements

- **R1.** `scripts/audit_external.py` exits 0 when S0 and every check C1 to C5, C7 and C9 to C13 pass in the run, 1 when any fails or the run is a `--checks` subset, 2 on an invalid `audit.json`, and 3 when none fails but at least one errors (a missing or unstartable tool, a timeout, a signal kill, or comparator exit 2).
- **R2.** No Lake configuration from the audited repo is ever loaded: every Lake call in `src/`, `pristine/` or `sol/` is `lake -f lakefile.toml` on a `lakefile.toml` the tool generated.
- **R3.** C1 fails unless, per comparator, the fetched config and challenge have the SHA-256s pinned in `audit.json` and are regular files, the challenge imports only `Init`, `Std`, `Lean` and Mathlib, and the config's `theorem_names` equals the pin, its `definition_names` is empty, its `permitted_axioms` is a subset of `{propext, Classical.choice, Quot.sound}`, and it has no `external_kernels` key and no `enable_nanoda: true`.
- **R4.** The solution closure is the transitive import closure of `closure_roots`; setup fails when it reaches a top-level name other than `module_prefix`, `Mathlib`, `Init`, `Std` or `Lean` or a module-name component that is not a plain ASCII identifier, and C5 fails when its size differs from `expected_modules`.
- **R5.** The import parser accepts an optional `module` line and the forms `import`, `public import`, `meta import`, `public meta import` and `import all`.
- **R6.** Every step that runs code or reads artifacts from the audited repo, C12 included, runs under `nice -n 10 bwrap` with `--unshare-all --new-session --die-with-parent --clearenv --hostname audit`, only `/usr`, `/etc/ld.so.cache`, `/etc/ssl`, `~/.elan` and the tools directory bound read-only from the host, `/run`, `/tmp` and `/var` as tmpfs, the run directory at `/w`, the tools at `/tools` and `~/.elan` at `/home/audit/.elan` with `HOME=/home/audit`, and the tree's `.lake/packages` (in `pristine/` and in `sol/`) as `--tmp-overlay` of `pristine/.lake/packages`; the only writable binds are `pristine/.lake/build`, `pristine/.lake/config` and `exports/challenge/` for C3, `pristine/.lake/build` and `pristine/.lake/config` for C4, the tool's own build directory for a tool build, `sol/.lake/config` for the prep step, `sol/.lake/build` for C5, `exports/solution/` for C11, and none for C7, C9, C10 and C12.
- **R7.** S0 fails the run unless `curl -sS -m5 -o /dev/null http://1.1.1.1/` exits 0 outside the sandbox and 7 inside it, a connect to S0's own listening abstract socket `@math-proofs-audit-<pid>` succeeds outside and is refused inside, `lake --version` exits 0 inside, `/run/docker.sock` is absent inside, `uname -n` prints `audit` inside, and the inside environment holds exactly `HOME`, `PATH`, `LANG`, `GLIBC_TUNABLES` and `PWD`.
- **R8.** C1 to C4 complete before any file of the solution closure is built or loaded, and no solution-closure file is ever placed in `pristine/`.
- **R9.** C2 fails unless `pristine/` has exactly `mathlib_packages` packages, each rev equals the audited manifest's, `git status --porcelain` exits 0 with empty output in each, and the build listing is non-empty; C13 fails unless the build listing equals C2's, `exports.sha256` has two lines per comparator and every export still matches its line, and `sol/.lake/build` re-hashes to `manifest.txt`, which lists one `.olean` per closure module; each of C7 and C9 to C11 fails first if `sol/.lake/build` does not re-hash to `manifest.txt`.
- **R10.** C4 passes only when `Sanity.lean` contains no `example` or `axiom` command, its declared theorem names equal `sanity_theorems`, and `lake env lean Sanity.lean` exits 0 and prints exactly one `#print axioms` result per name and nothing else, each either `depends on axioms: [...]` with a subset of `{propext, Classical.choice, Quot.sound}` or `does not depend on any axioms`, read as the empty set; `audits/beal-385/Sanity.lean` holds named theorems for the `Iff.rfl` link to `BealConjecture.bealConjecture`, the instance `2^3 + 2^3 = 2^4`, counterexamples `7^2 + 2^5 = 3^4`, `2^5 + 7^2 = 3^4`, `1^3 + 2^3 = 3^2`, `0^3 + 1^3 = 1^3` and `1^3 + 0^3 = 1^3`, the `C ≠ 0` redundancy, the unfolded link to `FermatLastTheorem`, `type_of% @OAI.NumberTheory.Beal.fermatLastTheorem = FermatLastTheorem`, counterexamples `3^2 + 4^2 = 5^2`, `0^3 + 1^3 = 1^3` and `1^3 + 0^3 = 1^3` for FLT, and the FLT `c ≠ 0` redundancy.
- **R11.** C3 passes only when the challenge build's only warnings are ``declaration uses `sorry` ``, one per pinned theorem, and each challenge export has a declaration count above 0 and every pinned theorem; C11 passes only when each solution export has a declaration count above 0, every pinned theorem with a value, and only `propext`, `Classical.choice` and `Quot.sound` as `axiom` records; C3 and C11 fail when a comparator pins a reference export SHA-256 that differs from the export's, and record "unattested" when it pins none.
- **R12.** C7 passes only with exactly one parsed `#print axioms` result per pinned theorem, in either form, each a subset of `{propext, Classical.choice, Quot.sound}`.
- **R13.** C9 runs `leanchecker -v --fresh` per `solution_module` and passes only with exit 0 and the line `replaying <solution_module> with --fresh` for each; C10 runs patched lean4lean with `-v` per closure module and passes only when each invocation exits 0 and its last line is `checked <n> declarations` with n ≥ 1 (n = 0 allowed only for a module whose header parse finds no command after its imports), the set of distinct `replaying <m>` names equals the closure, and, when `audit.json` has `expected_dupskips`, the set of `dupskip:` names equals it.
- **R14.** lean4lean is built from the `tools.json` commit with `audits/patches/lean4lean-dupskip.patch` applied after its SHA-256 is checked, and with the audited `toolchain` written into its `lean-toolchain` (the patch has no `lean-toolchain` hunk); the patch skips a constant already in the environment only when both are definitions or both theorems with equal name, universe parameters, type and value (and safety for definitions), prints `dupskip: skipped identical duplicate <name>`, and otherwise leaves the replay unchanged.
- **R15.** C12 first checks each challenge export against its C3 SHA-256, then runs `/home/audit/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lake comparator --inadvisably-no-sandbox --challenge-from-export --solution-from-export` inside the R6 wrapper without `GLIBC_TUNABLES` in `cmp/`, with a generated config whose `external_kernels` are Lean paranoid, nanoda, con-leche and con-ron, never `--paranoid`, and passes only with `… kernel accepts the solution` for those four and `Lean default`, `Your solution is okay!`, exit 0, and con-leche's and con-ron's `accepted <n> declarations` equal to each other and to the count of `thm`, `def`, `inductive`, `opaque` and `axiom` records in the C11 export.
- **R16.** In `sol/`, `lake -f lakefile.toml env true` runs in the sandbox before any closure module is built or loaded and is the only step with `sol/.lake/config` writable; `manifest.txt` is written right after C5 with the SHA-256 and path of every file under `sol/.lake/build`, sorted by path.
- **R17.** C11 and C12 run one at a time; C10 runs min(usable CPUs, MemAvailable ÷ 8 GiB, `--jobs`) workers, at least 1.
- **R18.** A check whose tool is missing, cannot start, exceeds its timeout, is killed by a signal, or (C12) gets comparator exit 2 is `error`, never `pass` or skipped; a run verdict is `fail` if any check failed, else `error` if any errored; the timeout is 3 (or `--timeout-scale`) × the last recorded pass's time × that pass's workers ÷ this run's workers, else 6 h; a `--checks` run's verdict is `partial`; `results.json` is rewritten after every check.
- **R19.** `/usr/bin/time -v` runs inside the sandbox for every sandboxed check, and `results.json` records each check's `peak_rss_kb`.
- **R20.** `make audit-record` refuses a run whose `verdict` is `running` or `partial`, whose `tree_clean` is false, or whose `inputs` (git blob SHAs of `scripts/audit_external.py`, `audit.json`, `Sanity.lean`, each targets file, `tools.json` and each patch) differ from the blobs at `origin/master`, refuses to overwrite a recorded run, and otherwise copies the run into `docs/audits/<family>/runs/<timestamp>/` with logs capped at 1 MiB as the first and last 512 KiB joined by `[... <n> bytes cut ...]`, `$HOME` and the run directory replaced by `~` and `<run>`, the hostname replaced by `<host>` only where it is not preceded by a word character, `/` or `-` and not followed by a word character or `-`, and without: any export file; any log of C5, C7, C9, C10 or C11; the `detail` of C5 to C11 (a fixed reason code instead); the `dupskip:` names (their count and the SHA-256 of the sorted list instead); `manifest.txt` (its SHA-256 and line count instead); and any C12 log line other than `Running <kernel> kernel on solution`, `<kernel> kernel accepts the solution`, `<kernel>: accepted <n> declarations (--verified)`, `Your solution is okay!` and `WARNING: Sandbox disabled, this run is not trustworthy.` (a count of withheld lines instead).
- **R21.** `make audit-site` renders from `origin/master`'s `docs/audits/` via `git archive`, passes every rendered string through `html.escape`, writes `.nojekyll`, shows "Mathlib unattested" for a comparator with no reference hash, "could not complete" for an `error` verdict and "inputs not reviewed" for a run whose `inputs` differ from the rendered commit's blobs, builds the commit with `git commit-tree` and `git update-ref refs/heads/gh-pages`, never checks out `gh-pages`, and pushes `<sha>:refs/heads/gh-pages`.
- **R22.** `make audit-pins` runs S0, the fetch and the closure computation only, builds and loads no audited module, accepts an `audit.json` with `<64 hex>` placeholders and without `expected_modules`, `sanity`, `targets` or reference hashes, prints the closure size and each comparator's config and challenge SHA-256, and writes a draft targets file for a comparator without one.
- **R23.** Stage 1's orphan rule exempts files matching `audits/*/Sanity.lean`.
- **R24.** Both scripts import only the Python standard library.
- **R25.** `--checks` always runs S0 and C1 to C4 before any other check.
- **R26.** C5 fails when any path under `sol/.lake/build` contains a character outside `A-Z`, `a-z`, `0-9`, `_`, `.`, `/` and `-`.
- **V1.** A full Beal run on `claude` ends `pass` and is recorded, with times, peak memory, the per-kernel C12 verdicts and the four reference-hash comparisons, all four matching from the split `pristine/` and `sol/` layout (so far measured only from one combined workspace).
- **V2.** Negative controls in scratch copies, each turning the run to `fail`: a closure module using `axiom cheat : False` (C7, C11, C12); a solution redefining `bealConjecture` with a different body (C12); a closure module whose `elab` writes into `exports/challenge/` (the write fails, or C12's hash check or C13 fails); a closure module whose `elab` writes `sol/.lake/config/1/lakefile.olean` (the write fails); a `sol/.lake/build` file changed by hand between C5 and C7 (C7's re-hash fails); a lean4lean replay with a same-named duplicate whose value differs (C10); and `make audit-record` on a run made with one changed byte in `audit.json` (refused).
- **V3.** The patched lean4lean passes all 925 Beal closure modules; the operator reviews its `dupskip:` name set, which then becomes `expected_dupskips` in `audits/beal-385/audit.json`.
- **V4.** After the operator enables Pages, `https://brujack.github.io/math-proofs/` shows the Beal page.
- **N1.** No `.lean` file from the audited repo is tracked in this repo.
- **N2.** No GitHub workflow runs the audit or deploys the site.
- **N3.** The audit does not change this repo's `lakefile.toml`, `lake-manifest.json` or `lean-toolchain`.
- **N4.** No export file (`*.ndjson`, `*.ndjson.zst`) is committed.
- **N5.** No recorded file contains the operator's home path or the machine's hostname, and no host path is bound inside the sandbox under its host name.
- **N6.** The audit never runs the standalone comparator, landrun or `lake comparator --paranoid`.
- **N7.** No log of C5, C7, C9, C10 or C11 is committed.

## Amendments

- R19 -> Every sandboxed check runs in its own `systemd-run --user --scope -p MemoryAccounting=yes` unit; after bwrap exits, a host-side shell in that scope reads the scope's cgroup `memory.peak` and the `oom_kill` count from `memory.events`, and `results.json` records each check's `peak_rss_kb` from `memory.peak` (whole process tree, tmpfs included); `/usr/bin/time` is not used. — audited code can forge a figure measured inside the sandbox (it replaced `/tmp/time.txt` and turned 300 MB into 3 kB, 5 of 5 runs); a user scope's `memory.peak` read on the host measured 322,588,672 bytes for the same 300 MB child (operator, 2026-12-17)
- N5 -> No recorded file contains the operator's home path or the machine's hostname. — bwrap cannot hide bind sources in `/proc/self/mountinfo` without privilege, so host paths stay visible inside the sandbox; the guarantee is that no text audited code chooses is ever published (R20) (operator, 2026-12-17)
- R6 -> Every step that runs code or reads artifacts from the audited repo, C12 included, runs under `nice -n 10 bwrap` with `--unshare-all --new-session --die-with-parent --clearenv --hostname audit`, only `/usr`, `/etc/ld.so.cache`, `/etc/ssl`, `/etc/alternatives`, `~/.elan` and the tools directory bound read-only from the host, `/run`, `/tmp` and `/var` as tmpfs, the run directory at `/w`, the tools at `/tools` and `~/.elan` at `/home/audit/.elan` with `HOME=/home/audit`, and the tree's `.lake/packages` (in `pristine/` and in `sol/`) as `--tmp-overlay` of `pristine/.lake/packages`; the only writable binds are `pristine/.lake/build`, `pristine/.lake/config` and `exports/challenge/` for C3, `pristine/.lake/build` and `pristine/.lake/config` for C4, the tool's own build directory for a tool build, `sol/.lake/config` for the prep step, `sol/.lake/build` for C5, `exports/solution/` for C11, and none for C7, C9, C10 and C12. — v4.36.0 Lake's comparator finds `git` and each kernel by running `which`, and `/usr/bin/which` is a symlink into `/etc/alternatives`, so without it C12 stopped with exit 2 inside the sandbox (measured 2026-12-17); `/etc/alternatives` holds only symlinks into `/usr` (operator, 2026-12-17)
- R7 -> S0 fails the run unless `curl -sS -m5 -o /dev/null http://1.1.1.1/` exits 0 outside the sandbox and 7 inside it, a connect to S0's own listening abstract socket `@math-proofs-audit-<pid>` succeeds outside and is refused inside, `lake --version` exits 0 inside, `which git` exits 0 inside, `/run/docker.sock` is absent inside, `uname -n` prints `audit` inside, and the inside environment holds exactly `HOME`, `PATH`, `LANG`, `GLIBC_TUNABLES` and `PWD`. — S0 catches a missing alternatives link before C12 does (operator, 2026-12-17)
- R20 -> `make audit-record` refuses a run whose `verdict` is `running` or `partial`, whose `tree_clean` is false, or whose `inputs` (git blob SHAs of `scripts/audit_external.py`, `audit.json`, `Sanity.lean`, each targets file, `tools.json` and each patch) differ from the blobs at `origin/master`, refuses to overwrite a recorded run, and otherwise copies the run into `docs/audits/<family>/runs/<timestamp>/` with logs capped at 1 MiB as the first and last 512 KiB joined by `[... <n> bytes cut ...]`, `$HOME` and the run directory replaced by `~` and `<run>`, the hostname replaced by `<host>` only where it is not preceded by a word character, `/` or `-` and not followed by a word character or `-`, and without: any export file; any log of C5, C7, C9, C10 or C11; the `detail` of C5 to C11 (a fixed reason code instead); the `dupskip:` names (their count and the SHA-256 of the sorted list instead); `manifest.txt` (its SHA-256 and line count instead); and any C12 log line other than `Running <kernel> kernel on solution`, `<kernel> kernel accepts the solution`, `<kernel>: accepted <n> declarations (--verified)`, `Your solution is okay!`, `<kernel> kernel rejected the solution`, `Error while interacting with <kernel> kernel` and `WARNING: Sandbox disabled, this run is not trustworthy.`, where `<kernel>` is one of `Lean paranoid`, `con-leche`, `con-ron`, `nanoda` and `Lean default` (a count of withheld lines instead). — a failed or errored C12 should show which kernel rejected or broke; these lines carry only kernel names from our generated config, never audited text (operator, 2026-12-17)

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

Finding: (1) Critical, verified by probe: the sandbox does not contain the audited code. `--ro-bind / /` leaves unix sockets connectable (`/run/docker.sock` writable, operator in group `docker`; ssh-agent, dbus, gnupg sockets) and the environment is inherited (`SSH_AUTH_SOCK`, `CLAUDE_CODE_MESSAGING_TOKEN`, `ANSIBLE_VAULT_PASSWORD_FILE`); the IP-only probe passes. Fix: `--clearenv`, bind only `/usr`, `/lib*`, `/etc`, tmpfs `/run`, `--new-session`, probe `docker.sock`, sandbox `--build-tools`. (2) High: the writable workspace lets C1's elaborators rewrite challenge, configs, `Sanity.lean`, `lakefile.toml` and Mathlib before later checks; Lake prefers a planted `lakefile.lean` over `lakefile.toml` (v4.34.1 `Lake/Load/Package.lean:112-115`); a reused workspace then runs `lake update` outside the sandbox on tampered files. (3) High: empty-output passes in C3-C12. (4) Medium: 918 of 925 files start with `module` and use `public import`, `meta import`, `import all`; the specified header rule stops at `module`. (5) Medium: `/usr/bin/time -v` and absolute tool paths put the home path into committed public logs. (6) Low: push `gh-pages` with a literal refspec.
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

## Multi-Lens Review, round 3

Reviewed at commit: `c960495` (body revised after round 2; four independent reviewers, rounds 1 and 2 framed as history)

### Goal-Fit

Finding: (1) blocker, introduced in round 2: C4 and R10 require a `depends on axioms` line per sanity theorem, but Lean prints `'<n>' does not depend on any axioms` for an axiom-free theorem (v4.34.1 `Lean/Elab/Print.lean:243`), and `beal_unfold`, `flt_unfold` and `flt_type` are `rfl`/`Iff.rfl`, so C4 fails every correct run; (2) the FLT reference-hash claim was unmeasured; (3) C8 is a strict subset of C9's `--fresh` replay; (4) C13 can pass on an empty or undefined `manifest.txt` or `exports.sha256`; (5) nothing ties `sanity_theorems` to the theorems `Sanity.lean` declares.
Assumption: the FLT comparator passes C12 under the Beal setup; settled by the FLT probe (both FLT exports byte-identical to Sutherland's, all five kernels accept, 1 h 26 min 31 s; Measurements).
Disposition: Addressed (operator, 2026-12-17) — both `#print axioms` forms parsed (R10, R12); FLT measured; C8 retired (E1); `manifest.txt` and `exports.sha256` defined and required non-empty (R9, R16); `Sanity.lean` declarations must equal `sanity_theorems`, no `axiom` (R10).

### Ergonomics

Finding: (1) S0's DNS probe passes with the network shared, because the minimal `/etc` has no resolver (measured: `curl (6)` shared, `curl http://1.1.1.1/` exit 0 shared and 7 unshared); (2) the abstract-socket probe has no positive control; (3) C4 fails on a correct `Sanity.lean` (as Goal-Fit 1); (4) Lake writes `.hash` files into `pristine/.lake/packages`, read-only in R6 (fails) or listed by C2 (C13 fails); (5) the repo's own commit and push hooks refuse a `gh-pages` checkout; (6) no `lean-toolchain` in `pristine/` or `sol/`, elan has no default, C12's v4.36.0 selection unstated, lean4export's pin names an uninstalled toolchain, and the lean4lean patch bakes v4.34.1 in; (7) the timeout ignores the worker count on a shared box, with no resume; (8) `audit-pins` cannot read a placeholder config and emits no targets file; (9) about 12 GB a run.
Assumption: the writable set covers every write Lake makes in every sandboxed step; refuted for `pristine/` by the `.hash` writes, fixed by its own tmp-overlay.
Disposition: Addressed (operator, 2026-12-17) — IP-literal probe with positive control and an own-listener abstract probe (R7); `pristine/` packages tmp-overlay (R6); `gh-pages` by `commit-tree`/`update-ref` (E4, R21); generated `lean-toolchain` files, absolute v4.36.0 `lake`, toolchain written by the tool build, patch without a toolchain hunk (R14, R15); timeout scaled by workers, background run (R18); partial-config `audit-pins` and draft targets (R22). Disk use stays with `make audit-prune`.

### Risk

Finding: (1) C4 fails on correct input (as Goal-Fit 1); (2) R6's exact wrapper has never run a build, and read-only `pristine/.lake/packages` breaks C3 on `.hash` writes; (3) v4.36.0 Lake already passes `--tmpfs /run --tmpfs /var` to its build, export and kernel spawns (`Lake/CLI/Check.lean:329`), so the shim is redundant in C12 and the round-2 Backlog row is right only for the resolve step, while Lake's parse of both 1.3 GB exports runs unsandboxed; `lake comparator --inadvisably-no-sandbox` inside our wrapper contains it; (4) missing `lean-toolchain` files and unspecified C12 toolchain selection; (5) the C6 log-replacement trigger misses `logInfo`, `throwError`, `dbg_trace` and `println!`, and the hostname scrub mangles `/tmp/claude-1000`; (6) C10's "selected exactly" has no mechanism. Probed and sound: the dupskip patch, overlay containment, C12's exit code under a spoofed line.
Assumption: Lake can build and export inside R6's exact wrapper; refuted for read-only packages (Ergonomics 4); the R6 line itself is exercised first by V1.
Disposition: Addressed (operator, 2026-12-17) — `pristine/` tmp-overlay (R6); C12 inside our wrapper with `--inadvisably-no-sandbox`, shim dropped (E3, R15); Backlog row names the resolve step; C5 to C11 logs never published (E5, R20, N7); stand-alone hostname scrub (R20); C10 selection by `-v` `replaying` set (R13).

### Adversarial Spec Review (comparison/judge design)

Finding: a false theorem still cannot reach PASS: C12 compares against the hash-protected challenge export and replays the solution export with five kernels. (1) High: `sol/.lake/config` and `.lake/build` stay writable after C5; Lake reuses a cached `.lake/config/<idx>/lakefile.olean` whose trace an attacker can compute and imports it with initializers (`Lake/Load/Lean/Elab.lean:38,115,264-281`), and C7's `lean` runs initializers while `.lake/build` is writable, so the published C8 to C11 entries and the C11 export can be forged; `manifest.txt` is undefined; (2) a tampered Mathlib cache changes both exports identically and nothing gates on it; for Beal the byte-identical match with Sutherland's export is the evidence; (3) leanchecker without `--fresh` and lean4lean select by name prefix (18 prefix modules, 1,090 replays), C10 accepts n = 0, C9 passes on exit code, con-leche and con-ron counts unpinned; (4) both `#print axioms` forms (as Goal-Fit 1); (5) the `/run` measurement row overstated the gap; (6) `flt_type` restates the challenge. Every sanity theorem and counterexample checked correct, including `flt_unfold` against Mathlib's definition.
Assumption: every `rfl`/`Iff.rfl` sanity theorem prints `depends on axioms`; Goal-Fit, Ergonomics and Risk read the opposite from the source, so both forms are now parsed.
Disposition: Addressed (operator, 2026-12-17) — trusted prep step, `.lake/config` read-only from C5, `.lake/build` read-only after C5, `manifest.txt` defined and re-hashed before C7 and C9 to C11 and in C13, V2 config-plant control (R6, R9, R16, V2); a pinned reference hash that differs fails, none shows "Mathlib unattested" (E2, R11, R21); `-v` replay sets, n ≥ 1, C9 `replaying … with --fresh`, con-leche and con-ron counts equal to each other and to the C11 export's `thm`, `def`, `inductive`, `opaque` and `axiom` records (measured: 125,664 Beal, 125,666 FLT) (R13, R15); measurement row corrected.

Operator decisions on round 3 (2026-12-17): asked "E1–E5 as recommended, rest addressed, stop?", the operator answered "Yes". E1: C8 dropped. E2: a pinned reference hash that differs is `fail`; none is shown as "Mathlib unattested". E3: C12 runs inside our wrapper with `--inadvisably-no-sandbox`; the shim is gone. E4: `gh-pages` is published with `git commit-tree` and `update-ref` from a master-based worktree. E5: the C5 to C11 logs are never published. Step 8 ends here.

## External Review

### Round 1 (reviewed at `e7a7289afca5898e8e7625d16a9324a4570472ba`)

Report: [round1.md](2026-12-16-external-proof-audit-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | Confirmed: `probe-d4/l4l.tsv` has `checked 0 declarations` for `ProbeCalculus.ProbeLaws` and `WindowPrice.LocalLaws`, each `module` plus `public import` lines only. C10 and R13 allow n = 0 only for a module whose header parse finds no command after its imports; tests added. | unjudged | accepted (operator, 2026-12-17) |
| F1.2 | Fixed | `results.json` gains `inputs` (git blob SHAs of the script, `audit.json`, `Sanity.lean`, targets files, `tools.json`, patches) and `tree_clean`; `audit-record` refuses unless every blob equals `origin/master`'s and the tree was clean (R20); the renderer marks a mismatch "inputs not reviewed" (R21); test and V2 control added. | unjudged | accepted (operator, 2026-12-17) |
| F1.3 | Fixed | New `error` status and verdict, exit 3: missing or unstartable tool, timeout, signal kill, comparator exit 2; `fail` wins over `error`; site shows "could not complete" (R1, R18, R21, Checks notes, Testing). | unjudged | accepted (operator, 2026-12-17) |
| F1.4 | Fixed | Published record drops every audited-chosen text: C5 to C11 `detail` (reason code), `dupskip:` names (count and SHA-256), `manifest.txt` (SHA-256 and line count), C12 lines outside Lake's fixed vocabulary (count) (R20); C10 reads its count from the last line only (R13); C5 refuses build paths outside `A-Z a-z 0-9 _ . / -` (R26); no host path inside the sandbox: run directory `/w`, tools `/tools`, `HOME=/home/audit` (R6, N5), elan resolution under `/home/audit/.elan` probed by S0 (R7). | unjudged | accepted (operator, 2026-12-17) |
| F1.5 | Fixed | R2 scoped to Lake calls in `src/`, `pristine/` and `sol/`. | unjudged | accepted (operator, 2026-12-17) |
| F1.6 | Fixed | Writable sets split: C3 `pristine/.lake/build`, `.lake/config`, `exports/challenge/`; C4 `pristine/.lake/build`, `.lake/config`; a tool build only its own build directory (Sandbox, R6). | unjudged | accepted (operator, 2026-12-17) |
| F1.7 | Fixed | Confirmed 59 packages in the audited manifest. Config text now says `mathlib_packages` counts `pristine/`'s packages, each rev equal to the audited manifest's entry of the same name, as C2 does. | unjudged | accepted (operator, 2026-12-17) |
| F1.8 | Fixed | `--checks` always runs S0 and C1 to C4 first (Checks notes, R25). | unjudged | accepted (operator, 2026-12-17) |
| F1.9 | Fixed | `pristine/`'s generated lakefile takes `leanOptions` from `lean_options`; V1 now requires all four reference hashes to match from the split layout, which is stated as unmeasured. | unjudged | accepted (operator, 2026-12-17) |
| F1.10 | Fixed | V3: the operator reviews the `dupskip:` set from the first run, which becomes `expected_dupskips` in `audit.json`; C10 requires equality when present (Config, R13). | unjudged | accepted (operator, 2026-12-17) |
| F1.11 | Fixed | `audit-record` refuses `running` and `partial` (R20). | unjudged | accepted (operator, 2026-12-17) |
| F1.12 | Fixed | The sandbox warning line is kept in the C12 vocabulary and the site explains that our wrapper replaces Lake's sandbox (Sandbox). | unjudged | accepted (operator, 2026-12-17) |
| F1.13 | Fixed | C12 runs without `GLIBC_TUNABLES` (Sandbox, R15), matching the conditions of the measured 1 h 34 min and 1 h 27 min runs. | unjudged | accepted (operator, 2026-12-17) |

Stopped: reviewer recommended stopping in round 1
