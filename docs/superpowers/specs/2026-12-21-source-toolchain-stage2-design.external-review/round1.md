Tools: Read, Bash, SubagentHandback

The core design is sound and should not change. The premise checks out. Build stage2 for v4.36.0 only, and compare the whole `lib/lean` artifact set against an elan release that is pinned by digest. The checks before the build (release present, digest, allow paths) and the refusal that lists every offending path are both worth keeping. I re-measured the two figures the design depends on, on `claude` (Linux 7.0.0-48, `find` = bfs 4.1.1, GNU sort 9.12).

- The spec's digest command over elan's v4.36.0 `lib/lean` gives `15534` files and `dd99754c56e33dc1502ab428ac06ccd7e2e9b4e29b4a8ff1cd769b4d8eee5562`.
- Comparing the cached stage-1 tree with the release gives 12,950 differing artifact files. In byte order the first is `Init.ir`, and `Leanc.ilean` and `Leanc.olean` are both among them. That matches V4's `12948 paths refused`.
- Both `lib/lean` directories hold only the six artifact types plus 15 `.a` and 5 `.so` files, and no symlinks.

The two findings below are about what happens around the tree, not about the tree itself.

## F1.1 The public audit site and ADR-0007 will still say "stage-1" for Euclid, and no requirement changes that

`scripts/render_audit_site.py` lines 104-131 (`SOURCE_TRUST` and `_PATCHED_HEAD`/`_PATCHED_TAIL`) publish this sentence for every family: "C15 to C17 check an independent stage-1 build of the pinned commit … This is not a reproduction of the shipped stage-2 binaries." `tests/test_render_audit_site.py:902-903` pins that wording. ADR-0007 line 45 says the same: "The build is an independent, unstamped stage-1 build of the pinned commit".

`audits/euclid/audit.json` has `"toolchain": "leanprover/lean4:v4.36.0"`. So V2's Euclid run will be published with a trust paragraph that this change makes false. There is a second problem. Beal audits v4.34.1, which stays stage 1, but its C17 runs on the v4.36.0 tree, which becomes stage 2. One sentence covering every toolchain cannot be right for a run that mixes the two.

This is a public claim that is no longer measured, which is exactly what ADR-0008 forbids, and nothing in R1 to R7, V1 to V5 or N1 to N5 touches it.

Smallest fix: add a requirement R8. `_source_trust` reads `stage` for each toolchain from the run's recorded `tools.json`, which it already reads for the patch paths. A missing key means stage 1, so the recorded Beal runs render unchanged and N2 holds. A stage-2 toolchain is described as "a stage-2 build whose Lean library matches the release in every artifact except the allowed paths". Add an ADR-0007 amendment line. Extend V2 so the Euclid page is rendered and its trust paragraph says stage 2.

## F1.2 The rollout replaces both machines' live trees before V2, the one link nobody has measured

Design 3 builds into a scratch root, then "only then" rebuilds into the default cache root and changes the pin. V2 and V3 run after that. Two facts in the code make this order costly:

- `tree_dir(cache_root, toolchain)` holds one tree per toolchain.
- `_pin_reason` (audit_external.py) refuses any tree whose manifest differs from the pin.

From the default-root rebuild until merge, on both machines:

- any audit run from master or another worktree fails C15 to C17 on v4.36.0 (`manifest sha256 … differs from pin`), and that includes Beal, through C17;
- if V2 fails, the stage-1 tree is already gone on both hosts. The spec itself says export equality is unmeasured: "C16 on the rebuilt tree is that measurement". Recovery is a stage-1 rebuild on each host plus reverting the pin.

The tool already supports a cheaper order: `audit_external.py --cache-root <dir>` exists (line 5474). I did not measure an audit run in a scratch root. As I recall it would also have to rebuild that root's other `audit-tools` caches, so it costs time.

Smallest fix, changing Design 3 and V2/V3: run V2 and V3 with `python3 scripts/audit_external.py --family … --cache-root <scratch>`, with the branch's `tools.json` pin pointing at the scratch manifest. Replace the default-root trees only after both pass, ideally at merge. If that costs too much, record the master-pin breakage window and the rollback steps under Design 3.

## Smaller items

- F1.3 V1 says the v4.33.0 manifest "equals today's pin". `tools.json` has no v4.33.0 `manifest_sha256`. The reference is the v4.36.0 manifest's `v4330_manifest_sha256`, `e32429d57d85…`, which matches the cached v4.33.0 `MANIFEST.json` hash. Name that value.
- F1.4 V4 has no way to invoke it. The comparison lives inside the build's finish step, and nothing runs it on an existing tree. V4 also reads today's stage-1 tree in the default root, which the rollout destroys, so it can run once only. Name the entry point (the comparison function called from a test on the cache path, or a `parity` subcommand). State that V4 runs before rollout. Keep the refusal-line format under a fixture unit test, which stays repeatable.
- F1.5 R5 says "compares every file" without saying how to treat symlinks. A symlink in the built `lib/lean` that resolves to the release copy would compare identical. Compare regular files only, opened without following symlinks, and refuse any other entry type in the built `lib/lean`. I measured 0 symlinks on both sides today.
- F1.6 The exit code for a parity refusal is not specified. The CLI uses 1 for build failure and 3 for setup refusals. Say that the preflight refusals (R4) exit 3 and the comparison refusal after the build (R5) exits 1, so a caller can tell "release missing" from "build does not reproduce".
- F1.7 `release_parity.compared`, `identical` and `allowed` are read by nothing. R6 checks only that the key is present, and that presence check is the real proof of the stage. Either have the site display them (this fits F1.1) or record them in the PR body only.

No earlier External Review round exists, so there is no Author response table to answer.

F1.1 must be fixed before the plan, because without it the Euclid page publishes a false trust statement. F1.2 must be fixed or explicitly accepted before the first PR. The rest are verification apparatus and wording. Once F1.1 and F1.2 are dispositioned, another round is not worth running.

Recommend: stop
