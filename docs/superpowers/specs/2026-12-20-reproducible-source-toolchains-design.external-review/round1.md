Tools: Read, Bash, SubagentHandback

The core of the design is right, so leave it alone. Every claim on the reproducibility path is measured: the stamps, the `libLake.a` member order, the `readdir` cause, two-host equality at three versions, and a 2-CPU build. The patch is per toolchain, optional, and disclosed honestly, as a local patch rather than a backport. The site text depends on each run's own `tools.json`, which keeps the three recorded runs truthful. I checked the parts the design rests on against the code at 2ae0252. The inner driver passes the inherited environment through to cmake and make (`clean_env` drops only the `GIT_*` variables), so `-e SOURCE_DATE_EPOCH` reaches the build. The manifest loader is lenient, so the new fields need no loader change. v4.33.0's tree is pinned only indirectly, through `v4330_manifest_sha256` in v4.36.0's manifest. That is why R12 needs only two pins, and it is correct. `docker info --format '{{.Architecture}}'` prints `x86_64` here (Docker 29.10.2, Linux amd64).

## F1.1 The site promises reproduction on any linux/amd64 host, but both measured hosts are AMD

R11 publishes: "A toolchain built from these pins on a linux/amd64 host must reproduce them … a mismatch is a reproducibility failure". V1 measures only two AMD hosts, Zen 2 and Zen 4. Round 2's Ergonomics lens named "an Intel or CI-runner build" as an open assumption. The round 2 disposition settled the filesystem half (V3, tmpfs) and never answered the CPU half.

**How it fails:** suppose any compiled component picks flags from the host CPU: `-march=native`, a configure-time cpuid probe, or a crate `.cargo/config` with `target-cpu=native`. An Intel reader then gets a different `libleanrt.a` or kernel binary. The site has already told them that is a reproducibility failure. The two hosts would not catch this, because both have AVX2 and the flag sets may happen to agree.

**Measurement:** none; this is unmeasured. The Lean, mimalloc, cadical and crate sources are not in this clone.

**Smallest fix:** add a mechanical check to V1. Grep the V1 build logs and each `CMakeCache.txt` for `march=native`, `mtune=native` and `target-cpu=native`, and record a count of 0. Better still, add one build on an Intel host or a GitHub runner; 87 min at 2 CPUs fits the job limit. If neither is done, narrow R11's sentence to the hosts measured.

## F1.2 Design item 5 and V2 still say `JOBS`, but R8 now says `BUILD_JOBS`

The r4 fix renamed the variable in R8 only. Design item 5 still says "`make audit-toolchain JOBS=<n>` overrides it", and V2 still says "`JOBS=2`". R8 says `make audit`'s `JOBS` "is not read by the toolchain build".

**How it fails:** run V2 as written. `BUILD_JOBS` is unset, so the build falls back to `os.cpu_count()`. That returns the host's count and ignores `--cpuset-cpus`, as round 2 noted, so the log prints `jobs: 48` and V2 fails. Worse, an implementer may follow Design item 5 and wire `JOBS` into `audit-toolchain`, bringing back the clash round 3 removed.

**Smallest fix:** change `JOBS` to `BUILD_JOBS` in Design item 5 and in V2.

## F1.3 V5's third case is refused by the existing hash check, so it cannot test R7's new comparison

R7 adds a `lean_patch_sha256` comparison to the tree check. For v4.34.1 and v4.36.0, `_pin_reason` (scripts/audit_external.py:2351) already refuses a manifest whose hash differs from its pin, and the new field is part of that hash.

**How it fails:** V5's case is "a correct `tools.json` with a tree whose manifest records a different `lean_patch_sha256`". Against a pinned toolchain, that tree is refused on the hash before any new code runs. The case passes even if R7's comparison is never written. The only place the comparison does anything is `_require_v433_tree`, because v4.33.0 has no `manifest_sha256`.

**Smallest fix:** aim V5's third case at the v4.33.0 prerequisite check, `_require_v433_tree`, and expect R7's remedy text. Alternatively, give the fixture a `tools.json` whose pin equals the altered manifest's hash. Also make R7 require the key to be present: say "missing or differing" rather than only "differs", so a pre-change v4.33.0 tree with no `lean_patch_sha256` key is refused on that rule itself.

## Smaller items

- **F1.4 Cheaper route not considered.** An `LD_PRELOAD` shim that sorts `readdir` results, used only inside the build container, would fix the `libLake.a` member order without patching Lean. The audited `bin/lean` would then be literally the pinned source, and R10's disclosure would be unnecessary. The cost is a trusted piece of build-environment code, and it only works if stage0 Lake lists directories through glibc's `opendir`/`readdir`. I have not measured that. Do not switch now; record the alternative and why the patch was chosen.
- **F1.5 R2 cannot tell "wrong architecture" from "no daemon".** I measured this on Docker 29.10.2, Linux amd64. `DOCKER_HOST=unix:///nonexistent docker info --format '{{.Architecture}}'` exits 1 with empty stdout. R2 would then print "linux/amd64 only (the Docker daemon reports )". Check the exit status first and give a separate message when the daemon is unreachable.
- **F1.6 The Problem section overstates the pins.** It says "each tree's `MANIFEST.json` is pinned by hash in `audits/tools.json`", but v4.33.0 has no `manifest_sha256`. Say that v4.33.0 is pinned through `v4330_manifest_sha256` in v4.36.0's manifest.
- **F1.7 The default job count ignores the CPU limit.** It stays `os.cpu_count()`, which ignores a cpuset. A reader on a CPU-limited host gets `-j48` on 2 CPUs. The output is still equal, but memory use is not. `len(os.sched_getaffinity(0))` is a one-line fix.
- **F1.8 R10's switch is undefined for mixed runs.** It keys on whether "a run whose `tools.json` carries `lean_patch`". Once V7 lets a pin drop the patch, one run could use both patched and unpatched toolchains, and "plus one local runtime patch" would then claim it for all of them. Say whether the text applies per toolchain or when any toolchain carries the patch.

There is no previous `Author response` table, so I have no accepted or not-accepted lines to give.

Fix F1.1, F1.2 and F1.3 before the plan; each is one or two lines in V1, Design item 5, V2 or V5. The design itself has stopped moving: what remains is verification apparatus and wording, which the first red tests will find. Another review round is not worth running.

Recommend: stop
