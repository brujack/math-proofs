Tools: Read, Bash, SubagentHandback

The C10 redesign is right and should not change. The recorded runs show the submodule overlap the spec describes: beal-385 has 925 modules and 1,090 replays, fib has 2 and 3. The `OOMPolicy` premise also holds. I ran a wrapper with a 200 MiB child in a 60 MiB scope on `claude` (systemd 259.9-0ubuntu0.1). With `stop` the wrapper died with outer exit 143 and no report. With `continue` it reported `child -9` and `oom_kill 1`. Dropping the Lean-scoping comparison from C14, and saying on the page that the context was reviewed, is also sound. The defects are all in the moved-work and judging part (R22 to R29), which the last revision rewrote.

## F1.1 R29's grouping drops the failures it is meant to count

R29 judges only runs with the same attested inputs, commit, **export hashes and `manifest.txt`**, and then asks that "none of them holds a `fail`". The runs that matter most fall outside that group.

- **Failure before C11:** the run has no export hashes. `_export_entry` records `sha256: None`, and `_manifest_summary` returns `None` when there is no manifest (called on an empty run directory: `None {}`, Python 3.14.8, Linux). `RECORD_FINAL` accepts `fail`, so such a run can be recorded.
- **Different build on one machine:** a run whose `manifest.txt` or exports differ is the reproducibility finding ADR-0008 (2026-12-20) exists to catch. It forms its own group.

**Failure:** workstation fails C4, or builds different `.olean` files, and is recorded. A later workstation run passes. The family page says pass, although Design section 4 says "no failure can be replaced by a later pass". R30's "a `fail` beside two passes" test stays green if its fixture keeps equal hashes.

**Fix:** group by attested inputs and audited commit only. Within the group, any `fail`, and any two differing non-null export or manifest hashes, withhold the pass. Add both cases to R30. Also make R27 keep an unrecorded `fail` run: `audit-prune` deletes everything but the newest three, and nothing says a home `fail` must be recorded. Changes R27, R29 and R30.

## F1.2 The record does not hold what R29 needs to judge C10

R29 needs a pass per C10 module, and applies "every rule of a home run, `expected_dupskips` included" to a home run and the away modules together. The site renders from recorded files, and these do not carry that data:

- `C10.log` is not recorded. The fib run's recorded logs are C3, C4, C12 and C17.
- `_redact_check` replaces C10's detail with `C10: <status>`.
- `_dupskip_summary` keeps only a count and a hash, and only when C10's status is `pass`. A home C10 with `Frob` away is not `pass`, so it records `None`.

No requirement changes this. R12 writes the lists to the log, and R15 records only peaks and times.

There is a second gap in the same sentence. Read literally, "every planned check has a `pass` on two CPU models" can never hold for C10: both home runs leave it `away`, and the away results are for the module `Frob`, not for C10.

**Failure:** the PR5 implementer either cannot publish the family or infers module passes from the word `away`.

**Fix:** have `results.json` record, for C10, the away modules, any module without a pass, and the observed dupskip, dupproof and empty-module entries, whatever the status. Everything else in the closure is then a pass. State in R29 that C10 is judged per module plus the set rules, not by its check-level status. Changes R15 (or R22), R26 and R29.

## F1.3 The rehearsals V4 and V5 conflict with the memory rule, and skip the mode the paid run uses

R22 marks a job `away` only when its entry exceeds `MemTotal` minus 8 GiB. For a Fibonacci run on workstation (122 GiB) to mark C9, C15 and a module away, each entry must be at least 115 GiB. R24 limits each away job to its own entry. So V4 runs jobs with a limit of 115 GiB or more on the same 122 GiB machine, and V5 does so on a "small rented server".

This works only because R24 has no capacity check for a job run alone. That gap is a defect in itself. `Frob`, with its 290 GiB entry, would start on a server with less memory, run for hours, and then exhaust the machine instead of hitting its scope limit.

If the check is added, V4 (when less than the entry plus 8 GiB is available) and V5 become impossible as written. Either way, `TOGETHER=1` is refused in both rehearsals: three entries sum to at least 345 GiB. The recorded audit's C9 and C15 run is therefore the first real use of that mode, although Design section 4 says the server "rehearses the whole path".

**Fix:**
- R24 refuses any job whose limit exceeds `MemAvailable` minus 8 GiB, alone or together.
- `make audit-away` accepts a lower limit per job, recorded by R25 as the limit used. This is safe, because a lower limit can only produce `error`.
- V5 runs C9 and C15 with `TOGETHER=1`.

Changes R24, R28, V4 and V5.

## F1.4 Nothing ties the packaged checkers to the checkers the home runs used

`PACKAGE.json` hashes whatever is on disk when the package is made. R23 re-checks `manifest.txt`, the dependency list and the attested inputs, but not the packed toolchains, source-built tree or lean4lean binary. R26 compares inputs, commit, manifest and dependency hashes, and also omits them.

**Failure:** a damaged or rebuilt `lean4lean` or `leanchecker` in the cache is packed, matches its own list on both servers, and produces recorded passes. R28's corrupted-dependency test does not cover the checker.

**Fix:** use what home runs already record. `tools[].binary_sha256` for lean4lean is equal on both machines in the latest pair of runs of each family, and `source_toolchains` holds the manifest digests. R23 and R26 should refuse a package whose checker binary or source-tree manifest differs from the home run's. The elan release `leanchecker` that C9 uses has no recorded hash there, so R23 should add one to the home run. Add a changed checker to R28.

## Smaller items

- F1.5 R10 and R15 are `[PR2]` and R1's host test is `[PR1]`, but all three read `needs_memory_gib`, which R22 introduces in `[PR4]`. R12's "also when a module is `away`" has the same problem. Move the field's parsing to PR1, or tag those clauses PR4.
- F1.6 R1 says R22 may set another `MemoryMax`, but R22 never sets one. Say whether C9 at home is limited to its entry (160 GiB) or to R1's figure.
- F1.7 Design section 2 says a second proof that uses the lemma it proves fails. R11 catches only direct use or use through the module's own declarations, not use through an imported lemma. That is harmless, because the first proof was checked and is the one kept, but the sentence claims more than the rule does.
- F1.8 R29's "families recorded before this change keep their verdict" names no way to recognise them. V1 records new Beal, Euclid and Fibonacci runs after PR2 and before PR5, so they need a stated side. A field in `results.json` would decide it.
- F1.9 R5's memory-pressure-killer refusal covers "an audit run". Say whether `make audit-away` applies it too. V5's small Fibonacci jobs are unlikely to create the memory pressure that would reveal the killer on the rented image.

I did not check the trial timings, the AWS prices and sizes, the OpenAI, DeepMind and Sutherland sources, or the patched checker's behaviour on BSD modules.

F1.1 to F1.4 must be fixed before the plan. The smaller items can be fixed in the same edit. PR1 to PR3 are ready apart from F1.5 and F1.6. One more round is worth running, limited to R22 to R30, V4 and V5, because these fixes change what is recorded and how a family passes.

Recommend: another round
