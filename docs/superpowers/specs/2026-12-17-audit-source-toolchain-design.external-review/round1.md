Tools: Read, Bash, SubagentHandback

The spec's core is sound, so leave it alone. It pre-clones every external on the host and redirects the fetches with `insteadOf`, it binds libraries with `DT_RPATH` instead of `LD_LIBRARY_PATH`, it binds the source trees at a separate path and calls binaries by absolute path, and it checks tags with `ls-remote` before cloning. I measured the claim the bundling depends on. An executable's `DT_RPATH` serves a transitive dependency of a library that has no path of its own, and it beats `LD_LIBRARY_PATH`. A `DT_RUNPATH` does not. Probe output (gcc 15.2.0, glibc 2.43, Linux 7.0.0 x86_64): `rpath, LD_LIBRARY_PATH=evil: bundled` and `runpath, LD_LIBRARY_PATH=evil: evil`. The defects are in how C15 and C16 actually start, and in what C16's byte comparison compares.

## F1.1 C15 and C16 have no way to find modules, and the hidden fallback runs a release binary

**Defect.** R11 forbids `lake env` for C15 to C17, but `lake env` is the only thing that gives today's C9 and C3/C11 their `LEAN_PATH` and `LEAN_SYSROOT` (`scripts/audit_external.py` `_c9_one`: `["lake", "-f", LAKEFILE, "env", _leanchecker_path(ctx), ...]`; `_export_cmd`: the same through `lake env`). The spec names no replacement.

**Concrete failure.** `leanchecker` and the exporter both start with `initSearchPath (← findSysroot)` (v4.36.0 `src/LeanChecker.lean:93`, `src/LeanExport.lean:12`). `findSysroot` reads `LEAN_SYSROOT` and otherwise runs `lean --print-prefix` through `PATH` (`src/Lean/Util/Path.lean:207-214`). The sandbox `PATH` is `/home/audit/.elan/bin:/usr/bin:/bin`. So with no `lake env`, the source `leanchecker` does three things:

- It runs the release `lean` through the elan proxy. That breaks R11's rule "invoke only binaries under `/src-tc/`", and R10's `ldd` check never sees it.
- It loads `Init`, `Std` and `Lean` from the release sysroot.
- With no `LEAN_PATH` it cannot find the solution module, so it ends in `error`.

The planned argv test still passes, because it sees only the top-level argv, not the child process. The obvious repair is the source `lake env`, but that breaks other text. On Linux `lake env` always sets `LD_LIBRARY_PATH` (`src/lake/Lake/Config/Env.lean:319-321`). That contradicts R11's "sets no `LD_LIBRARY_PATH`", and it means R10's `ldd` runs in a different environment from the checks it vouches for. Measured by reading the code only; I did not execute it, because no Lean binary may run outside bwrap.

**Smallest fix.**

- Specify that C15 and C16 run `/src-tc/<tc>/bin/lake -f lakefile.toml env <absolute binary>`. That uses the source lake, so `LEAN_SYSROOT` and the front of `PATH` point at `/src-tc`.
- Amend R11 to "no release `lake`; `LD_LIBRARY_PATH` only as the source `lake env` sets it", which `DT_RPATH` already outranks.
- Amend R10 so `ldd` runs under that same environment.
- Add a test with a fake `lean` on `PATH` that fails if it is called during C15 or C16, plus an assertion that their `LEAN_SYSROOT` starts with `/src-tc/`.

The alternative is to set `LEAN_SYSROOT` and `LEAN_PATH` explicitly. That means rebuilding Lake's package path list by hand. This changes R10, R11 and Testing.

## F1.2 C16's byte identity depends on a githash the build does not guarantee

**Defect.** Every export's first line is a meta object that carries `Lean.versionString` and `Lean.githash` (v4.36.0 `src/LeanExport/Basic.lean:433-452`: `("version", versionString), ("githash", githash)`). I have not checked that the standalone `lean4export` at `076e8e57` writes the same line. A source build takes its githash from `get_git_head_revision` of the source directory, and gets `""` when there is no `.git` (`src/CMakeLists.txt:726-731`).

**Concrete failure.** Step 3 copies the clones into the writable mount. If that copy drops `.git`, or the HEAD does not resolve, the githash in every source export differs on line 1. C16 then fails on every family, and C17 never runs. V1 would find this, but the amendment it prescribes ("compare declarations") is the expensive fix for a cheap cause.

**Smallest fix.**

- R4: the copy keeps `.git` with HEAD at the pin.
- R6: inside the container, assert `<root>/bin/lean --githash` equals `source.commit`, and that `--version` gives the release's version string.
- Record both values in the manifest.

V1's `cmp` then becomes a confirmation, and "compare declarations" stays the fallback.

## F1.3 The release configuration being "repeated" is not the one built

**Defect.** Shipped releases are built and packed from stage 2 (`.github/workflows/ci.yml:444-446`: `(job["release"] && stamped) ? 2 : target_stage`), with `-DCHECK_OLEAN_VERSION=ON` (`build-template.yml:121-126`). Measurement rows 25 and 33 read `make -C build/$TARGET_STAGE` as stage 1. The spec builds an unstamped stage 1.

**Effect.** The design still works: an independent stage-1 build of the same commit is real diversity, and staying unstamped is what lets the source `leanchecker` load the release `.olean` files. But the Problem statement ("trusts that those release binaries were built from the source they claim") and R15's family page imply that C15 to C17 reproduce the release. They do not.

**Smallest fix.** Correct rows 25 and 33. Add one Design sentence and one R15 clause: "C15 to C17 check an independent, unstamped stage-1 build of the pinned commit, not a reproduction of the shipped stage-2 binaries."

## F1.4 Network is open for the whole build, so N5 is an assertion

**Defect.** The `docker run` keeps network so cargo can fetch crates. `insteadOf` covers only git URLs. Every build script, CMake step and `build.rs` therefore runs with internet access. "Network serves only cargo" and N5's "no prebuilt binary downloaded" are true today only because nobody adds a download. Lean's CMake already contains one: the `leantar` `file(DOWNLOAD)` at root `CMakeLists.txt:134`, avoided only by the `PATH` trick.

**Smallest fix.** Split the run in two:

1. A networked `cargo fetch --locked` per Cargo project (`nanoda`, `con-ron`, `leangz`) into the writable mount.
2. The build with `--network none` and `CARGO_NET_OFFLINE=true`.

Any download that was missed then fails loudly. Add a test that the build's `docker run` argv contains `--network none`. This changes R4 and N5.

## Smaller items

- **F1.5** `lean4export` is built inside the container "at its existing pin", but it is missing from R4's host clones and R6's commit check. Add it to both.
- **F1.6** R10's "each binary C15 to C17 invoke" should list the binaries, including the ones comparator spawns: `lake`, `leanchecker`, `lean4export`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`. The argv test cannot see child processes.
- **F1.7** `MANIFEST.json` is written by the build into the same user-writable cache as the tree, and nothing compares `results.json`'s `source_toolchains` hash with a reviewed value. It detects drift, not tampering. Either say so on the family page or ADR, or pin each manifest's SHA-256 in `tools.json` after V1.
- **F1.8** con-leche's compiler, the v4.33.0 tree, is checked at build time but invisible at audit time. Record the v4.33.0 manifest's SHA-256 inside the v4.36.0 manifest (R8).

No `## External Review` section exists yet, so there are no `Author response` rows to answer.

Fix F1.1 and F1.2 before the plan. F1.1 is a design gap: as written, C15 and C16 either cannot run or quietly run a release `lean`. F1.3 and F1.4 are cheap and belong in the same edit. All four fixes are narrow and testable, and a red test catches what is left (the fake `lean` on `PATH`, the githash assertion, `--network none` in the argv). A fifth prose round would cost more than it finds.

Recommend: stop
