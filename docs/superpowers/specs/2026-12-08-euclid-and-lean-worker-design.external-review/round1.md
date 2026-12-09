Tools: Read, Bash, SubagentHandback

Most of the spec is sound and should stay as it is. A `pass` covers only the target. Build and check run as separate bwrap processes with no writable binds, and only an allow-listed set of artifacts is unpacked. The citation ban walks the `.private` closure, and `forbidden-names` makes it fail closed when a Mathlib name is renamed. The worker is kept off the merge path, so any worker defect costs time and never lets a bad proof merge. Those choices are why every finding below is local. Premise check: the pinned Mathlib is at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and `Nat.exists_infinite_primes`, `Nat.not_bddAbove_setOfPred_prime` (Infinite.lean:35, :47) and `Nat.infinite_setOfPred_prime` (PrimeFin.lean:27) are where the Measurements table says. `Nat.Primes.infinite` (PrimeFin.lean:32) is an instance built on `infinite_setOfPred_prime`, so the closure catches it.

## F1.1 `-DwarningAsError=true` on every compile contradicts Decision 6: a sibling `sorry` fails every candidate

§3 passes `-DwarningAsError=true` to every compile ("the merge gate builds with `--wfail`"). Decision 6 and R21 say other theorems may still be `sorry` and the target still gets `closed`. "declaration uses 'sorry'" is a warning, and so is every core linter warning, such as an unused variable in a sibling's proof.

- **Failure.** Take a session proving `Euclid.infinite_primes` while `Euclid.exists_prime_gt` is still `sorry` in the same `Euclid/Basic.lean`. Every candidate is refused at `build`. That is the multiple-open-goals false negative that round 3 goal-fit (1) removed from `axioms`, brought back by round 3's own `--wfail` fix. It is also worse: when the `sorry` sits in an imported sibling module, that module produces no `.olean` and nothing downstream builds.
- **Measurement.** Not run; the brief forbids running the toolchain under the real home. The conclusion is composed from the repo's own measurements:
  - CLAUDE.md: plain `lake build` exits 0 on `sorry` and `--wfail` exits 1, so `sorry` is a warning.
  - The spec's own table: `lean` exits 0 on a warning and exits 1 with `-DwarningAsError=true`.
  - To check directly: `lean -DwarningAsError=true f.lean` on `theorem a : True := sorry` followed by `theorem b : True := trivial`.
- **Fix.**
  - Drop `-DwarningAsError` from request-module compiles.
  - Run the build with `--json` messages.
  - Refuse at `build` on any error anywhere, and on any warning whose position lies inside the target declaration.
  - This keeps R21's deprecated-alias and linter cases and makes the sibling-`sorry` case pass.
  - Requirements to change: Decision 6's third bullet becomes "no warning in the target declaration"; amend §3 and R16. R21's sibling-`sorry` case should also put the `sorry` in an imported sibling module, not only in the target's own file.

## F1.2 The bwrap root and `/dev` are writable tmpfs with no size cap: the disk caps can be bypassed and the R29 canary tests the wrong thing

R16 sizes `/home`, `/run` and `/tmp`, but bwrap's own root and the tmpfs that `--dev` creates are writable and have no size limit.

- **Failure 1: the caps.** Elaboration-time code (a Mathlib tactic, or a sibling the pre-pass missed; see F1.5) can write about 124 GB to `/x` or `/dev/shm`. That bypasses the 512 MiB `/tmp` cap and the "disk was uncapped" fix from round 2. The writes are RAM, charged to the unit, so the result is an OOM kill of the worker rather than a refusal.
- **Failure 2: the R29 canary.** R29 says the canary write "must fail inside the sandbox". If the implementer creates the parent directory, the write lands in the sandbox root and succeeds, so `sandbox_ok` is false forever and every request is refused. If not, the write fails with ENOENT whether or not containment works. Either way the oracle tests the wrong property.
- **Measurement.** bubblewrap 0.11.1, Linux 7.0.0-43, on `claude`, using R16's flags plus `--symlink usr/lib /lib --symlink usr/bin /bin`:

  | Probe                                                                  | Result                                                                                                                                   |
  | ---------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------- |
  | Mounts                                                                 | `tmpfs / tmpfs rw,...` (no `size=`); `/tmp` shows `size=524288k`                                                                         |
  | `mkdir -p /var/lib/lean-worker && echo x > .../canary`                 | `WROTE-ROOT rc=0`                                                                                                                        |
  | 12 × 100 MB written to `/big`                                          | `du` 1.2G; `df /` 124G total                                                                                                             |
  | 10 MB written to `/dev/shm`                                            | rc 0; `/dev` is 124G                                                                                                                     |
  | Add `--size 1048576 --tmpfs /dev/shm --remount-ro /dev --remount-ro /` | `mkdir: Read-only file system`; `/dev/shm` write gets `No space left on device`; `/tmp` and `/home` writes rc 0; `echo > /dev/null` rc 0 |

- **Fix.**
  - Append `--size <n> --tmpfs /dev/shm --remount-ro /dev --remount-ro /` to R16.
  - Change R29 and R21 so the oracle is "the canary is absent on the host after the sandboxed write". V5 already says this.
  - Add an R21 probe that writes past the cap to `/` and to `/dev/shm` and expects a refusal.

## F1.3 The deploy check cannot see the one deploy hazard the spec names (Mathlib cache files at mode 0600)

§4 step 4 says Mathlib's cache files arrive at mode 0600, so the service user's read access depends on a chmod that must be re-run after every `cache get`. Neither deploy assertion reads a Mathlib `.olean`:

- R12's `mathlib_rev` comes from the manifest text;
- R29's self-test is core-only;
- R31's `selftest` uses the core-only fixture.

- **Failure.** On a host where the chmod was skipped or not re-run after a bump, the deploy passes. Every real Euclid `/check` is then refused at `build` with exit 1, which looks like a bad proof rather than a broken host.
- **Measurement.** `stat -c '%a'` on the pinned cache shows 600 for `Mathlib/Data/Nat/Prime/Infinite.olean`, `.olean.private`, `.olean.server` and their `.hash` files.
- **Fix.** Have R31 `selftest` also send V3's candidate, the real `Euclid.exists_prime_gt` proof, from the deployed checkout and expect `pass`. That costs about 2 to 5 s of import. Alternatively, have R29 compile one Mathlib-importing module. Either way the per-deploy re-proof covers Mathlib, which §4's "Deploy check" claims and does not deliver. This changes R31 and §6.

## F1.4 No pre-flight of the posed bundle: request-level defects use up all 8 attempts and are logged as candidate refusals

Three request-level defects repeat identically for every candidate:

- `forbidden-names` sits in the per-candidate check step, and its "unknown constant" result reports as step `forbidden`, the same step as a real citation (R21).
- A sibling module that fails `build`, `syntax` or the pre-pass fails every candidate.
- F1.1, until it is fixed.

- **Failure.** A `forbidden.json` with a typo, or one broken sibling, costs up to 8 × (900 s model + 300 s check), about 2.7 h, at about 23 min per goal in practice. The log reads `refused:forbidden` eight times, which is the same signal as "the model cited Mathlib". This is two causes giving one outcome.
- **Fix.** Before the first model call (and once per `/check`):
  - build and check the request exactly as posed, with the target as `sorry`;
  - require that the only refusal is the target's `sorryAx` at `axioms`;
  - run `forbidden-names` there;
  - otherwise refuse at `request`, or at a new step `preflight`, with the failing step's detail.

  This changes R13, R14, R21 (move the `Nat.no_such_constant` case to this step) and §3's "once per request". A side benefit: the pre-flight records the target constant's type, which F1.5 needs.

## F1.5 Verdict integrity is never stated, and two parts of the current design weaken it (unmeasured)

The spec says "bwrap is the guarantee". bwrap guarantees containment, not that the verdict is correct. A forged verdict needs request-derived code to run inside a check process, or a forged target `.olean`.

- **Check processes run imported initializers.** `scripts/CheckProofs.lean` calls `enableInitializersExecution` before importing in `elaborateInput` (lines 202–203; used by `syntax`) and in `challenge` (line 664). The new `candidate` mode is likely to be modelled on `challenge`. `replay` already avoids this: line 122 imports with `loadExts := false` and does not enable initializers.
- **The pre-pass misses the attribute forms of metaprogramming.** It refuses commands and kinds (`metaKinds`, lines 280–286), but not `@[init f]`, `@[tactic k]`, `@[term_elab k]`, `@[command_elab k]` or `@[macro k]`. As I recall, these register run-time code without any refused kind.
- **Failure.** Request sibling A carries `@[init]` code that calls `IO.Process.exit 0`. The `syntax` check of every module importing A then exits 0, and so does `candidate` if it enables initializers, so a `sorry` target could pass. Separately, nothing compares the built target constant's type with the posed statement, so a forged `.olean` (from code that ran at build time) can carry a different statement.
- **Bounds.** The candidate itself is a single pre-passed term. Siblings come from the session's working tree. `pass` is advisory. So the cost is false `pass` results, not a bad merge.
- **To check:** a core-only file with `@[init]`-attributed code, imported by a second module, then run the `syntax` mode on the second module.
- **Fix.**
  - Add one sentence to ADR-0006 and §3: no check process runs request-derived code.
  - `candidate`, `forbidden` and `forbidden-names` import with initializers disabled, as `replay` does.
  - `candidate-pre` refuses the attribute forms above in every request module.
  - `candidate` compares the target's type with the type recorded by the F1.4 pre-flight.
  - Add one R21 probe: an `@[init]` sibling that exits 0 must not produce `pass`.

## Smaller items

- F1.6 The ban's input can be changed by whoever writes the proof. A PR can drop a name from `forbidden.json` and cite it in the same diff; R7's guard only checks the file equals `HEAD`. ADR-0005 Decision 2's list of paths that need review gains nothing from R7. Fix: add `forbidden.json` to that list, and have CI refuse a PR that removes an entry from `forbidden.json` (compared with the merge base) while also changing a solution `.lean` file.
- F1.7 R21's "sized by `lean_pool.workers`" names something defined nowhere in the spec or the repo. This is stale text.
- F1.8 R31's "fixture bundled in `worker/`" and R29's "built-in fixture module" are not in R11's list of `worker/` contents. R21's fixture lives in `tests/fixtures/worker-probes/`. Pick one location.
- F1.9 §6 says V3 and V4 run "through `selftest`", but `selftest` is core-only and does not touch Euclid. Round 2's disposition cites "Decision 7" for the V6 bar; it is Decision 9.
- F1.10 `LEAN_WORKER_BIND` defaults to `127.0.0.1:8082`, while §4 opens `:8082` to `claude`. R26 should require DEPLOY.md to set the bind address before co-location.
- F1.11 Group read access to `~/.elan` also needs traverse permission on the deploy user's home directory (Ubuntu's default home mode is 0750). Say so in §4 step 4.
- F1.12 R14 kills bwrap on disconnect but does not say what happens to an in-flight llama-server call (up to 900 s). The next prove then shares the KV cache with an orphaned generation. Say that the model request is closed too.
- F1.13 Data with no decision rule:
  - V1 records wall time and peak MemAvailable drop with no threshold and no consequence.
  - The bump trigger in §4 is enforced by instruction only. `/health` could report a hash of `scripts/CheckProofs.lean` and `scripts/forbidden_tokens.py` for the client to compare.
- F1.14 R15's `/check` lock wait equals the longest time a candidate can hold the lock, so a `/check` queued behind a candidate that runs to its timeout gets 503 at the boundary. Make the wait a little longer than `compile_timeout_s`.
- F1.15 Noted only, since it is an operator decision: the V6 bar ("one sibling closes") can be met by citing an already-proved sibling, which V3 already exercises.

There is no prior `Author response` table, so there are no accepted or not-accepted lines.

Fix F1.1 to F1.4 before the plan. F1.1 and F1.4 are design changes, and F1.2 and F1.3 are measured, one-line fixes. F1.5 can be fixed in PR1 alongside its R21 probe. The design's shape is stable and the remaining risk sits in testable mechanics, so a further round would cost more than the first red tests.

Recommend: stop
