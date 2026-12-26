# OpenAI Weak BSD Audit — Design

- **Date:** 2026-12-26
- **Scope:** audit family `openai-bsd`: weak BSD over ℚ and the elliptic Riemann hypothesis from `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`, with the audit-tool changes that a proof of 14,694 modules needs.
- **Design approved in conversation:** 2026-12-25 (sections 1 to 4) and 2026-12-26 (section 5, with the ADR-0008 wording), operator: "yes" to each.

## Problem

OpenAI published a Lean proof of weak BSD over ℚ. Andrew Sutherland checked its exports with several kernels and extracted a second statement from it, the elliptic Riemann hypothesis. This repo's audit adds checks his published files do not show: replay of every compiled module with a second kernel, source-built kernels, a build of Mathlib from source, and a comparison of the exports with the compiled files.

The audit tool cannot finish on this proof today, for reasons that are not proof errors:

1. `lean4lean X` checks `X` and every module whose name starts with `X.`, all in one process. `RADCOM` has 6,384 such modules and `EllipticRank` 2,125, so C10 needs far more memory than any one module does.
2. C10 refuses a lemma that an imported module already proved with the same statement and a different proof. `OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Generate` has one.
3. C10 refuses a module that has commands and no declarations. Five modules are like that.
4. The tool caps every step at 128 GB and does not forbid swap. C9 and C15 need about 147 GiB and one module needs 267 GiB.
5. It reads challenges only from the audited repo, applies one set of Lean options to all modules, and refuses a manifest file over 16 MiB.

## Measurements (trial, 2026-12-24 to 2026-12-26)

This was a trial with a modified tool, not an audit result. Only theorem 1 was a comparator in it. `claude` is a Threadripper 3960X (Zen 2, 247 GiB), workstation a Ryzen 9 7950X (Zen 4, 122 GiB). Each figure is one run.

| Step | Machine | Result | Time | Peak memory |
| ---- | ------- | ------ | ---- | ----------- |
| C9 | `claude` | pass | 128.0 min | 145.13 GiB |
| C15 | `claude` | pass | 129.6 min | 147.39 GiB |
| C15 | workstation | out of memory at 70 GiB | 52.5 min | |
| C12 | workstation | pass, 457,751 accepted | 127 min | 41.75 GiB |
| C17 | workstation | pass, 457,751 accepted | 117.7 min | 47.5 GiB |
| C19 | workstation | pass | 10 min | 29.7 GiB |
| C11, C16, C7, C13 | workstation | pass | 7, 7.6, 0.5, 0.8 min | 16.6, 18.1, 1.4 GiB, not read |
| C10, `RADCOM.ST.Frob` | AWS `r8i.24xlarge` (Granite Rapids) | pass, 19 declarations | 8,221 s | 266.9 GiB |

- S0, C1 to C5 and C18 passed on both machines, and C6 on workstation. C14 reported a pass with no outside source configured, so it compared nothing. `manifest.txt` was identical on both.
- C10 passed for 14,690 modules with the shipped checker. `RADCOM` (0.20 GiB) and `EllipticRank` (0.15 GiB) passed with a checker changed to check exactly the named module, and `Frob` passed on AWS. `Transfer.Generate` fails on item 2 above. A complete C10 pass with the changed checker has not been run.
- `Frob` is slow, not stuck: one theorem, `IsFrob.abs_finite`, takes 8,217 of the 8,221 seconds, in one process on one core. The largest other module that has no submodules needed 1.31 GiB.
- The peaks for C9, C15 and the other steps are the cgroup's `memory.peak`, which counts page cache. `Frob`'s is anonymous memory plus swap, sampled every 5 s, with up to 2.6 GiB of mapped files on top. The two kinds are not directly comparable.
- The solution's and packages' `.olean*` files are 70,831 files, 14.36 GB, and compress to 4.12 GB. The AWS lab's upload measured about 5.9 MB/s, so about 12 minutes. That these files and the toolchain alone are enough for C9 and C15 is expected, not measured.
- The recorded Beal, Euclid and Fibonacci audits stand: checking a module's submodules too only repeats work.

## Design

### 1. The three theorems

| | Theorem | Meaning | Challenge file |
| - | ------- | ------- | -------------- |
| 1 | `WeierstrassCurve.Affine.Rat.weakBSD` | The L-function of every elliptic curve over ℚ extends to the plane, and its order at 1 is the curve's rank | OpenAI's `ComparatorChallenges/BSD.lean`, unchanged, read at the pinned commit |
| 2 | `OAI.NumberTheory.EllipticRank.arithmetic` | Every zero of a completed L-function has real part 1; also a rank bound and a growth statement | Sutherland's extraction, stored in `audits/openai-bsd/`, pinned by hash |
| 3 | `OAI.NumberTheory.RankCircuits.XL.EC.completionExistence` | Every elliptic curve over ℚ has such a completed L-function | written here, with Sutherland's definitions word for word |

Theorem 2 says "if a completed L-function exists, its zeros are on the line", which would hold if none existed. Theorem 3 closes that gap; OpenAI proves it at `RankCircuits/XL/EC/Endgame.lean:176`. All three lie in the closure of `OAI.NumberTheory.BSD.WeakBSD`, so that is the solution module of every comparator.

C14 compares theorem 1's statement with DeepMind's formal-conjectures. At `6d4b1f312c615f635929deee443bc13ca01d6110` its `WeakBSD` definition and `weakBSD` theorem are identical to OpenAI's by C14's own block comparison, and `HasMeromorphicContinuation`, in a second file, reads the same. C14 still refuses OpenAI's file today, because it knows no `module`, `variable` or `open` line. Those lines carry meaning: `variable (E : Affine ℚ) [E.IsElliptic]` supplies the theorem's hypothesis. That line and the one before `WeakBSD` are the same in both files. The `open` lines differ, and DeepMind's line before `HasMeromorphicContinuation` also declares an `E`, which the definition's own `E` shadows. C14 is extended to compare such lines and to publish each difference the operator has accepted.

Theorems 2 and 3 have no outside version known to us: their wording rests on the operator's review and the sanity theorems.

Sanity theorems: weak BSD unfolds to "a continuation exists and its order at 1 is the rank"; the rank is finite, since `finrank` returns 0 for infinite rank; theorems 2 and 3 together give every curve a completed L-function with all zeros on the line; and for the hypothesis `IsElliptic`, a counterexample or a sentence on the page that none was proved.

The page says that theorem 1 uses Mathlib's series and theorem 2 an Euler product, and that no proof here shows the two functions equal.

OpenAI compiles `RADCOM` with two extra options. The audit applies them to those modules only and lists them. They affect how a proof is found, not what a kernel accepts.

### 2. C10

**Exact modules.** The patched checker checks the named module and no other, so each process holds one module and the replay set is the closure with no repeats.

**Second proofs.** When a module proves a theorem its imports already hold, with the same statement and a different proof, the checker checks the second proof in full, discards it, keeps the first and prints the name. A wrong second proof fails. Definitions that differ still fail. The names are listed in `audit.json` and the list must match exactly.

**Modules without declarations.** Accepted only if listed in `audit.json` and if `scripts/ExportCheck.lean`, in a new mode, reports that the compiled file holds no constants. The list must match exactly. Both readers use Lean's `.olean` loader, the shared component C19 already discloses.

**Two passes.** First, many modules at once, each capped at 8 GiB, the figure the worker count already assumes. A module stopped by that cap or by the first time limit runs again alone, with nearly the whole machine. A rejected proof fails at once and never earns a second run. Running out again is `error`: not checked.

### 3. Memory

Every step runs with swap forbidden and a limit taken from the machine's available memory at that moment. A step that hits its limit stops and is reported as out of resources, which is `error`, never `pass` or `fail`. The limit covers the step's whole process tree. `audit.json` can state a minimum for a check or a module; a machine with less does not start it and marks it `away`.

C9 and C15 replay a module's whole closure from nothing, so they run once per distinct solution module and not once per comparator.

### 4. Work that moves to another machine

| Job | In `claude`'s run | In workstation's run |
| --- | ----------------- | -------------------- |
| C9, C15 | at home | `r8a.12xlarge` |
| `Frob` (C10) | `r8a.12xlarge` | `r8i.12xlarge` |
| everything else | at home | at home |

Each home run is therefore complete, and each check and module passes on two processor models.

1. `make audit-pack` writes a package from a finished home run: the `.olean*` files, what is needed to run the named jobs, and a list with every file's sha256, the jobs, their limits and the tool commit.
2. `make audit-away` on the other machine re-hashes everything, refuses any difference and any machine with too little free memory, runs the jobs with the same rules as at home, and writes one result per job, tied to the list's hash.
3. `make audit-import` at home checks that the results match the list exactly and that the files still match, and adds them beside the run's own results, which stay untouched. The verdict is derived from both. A job still `away` leaves the run without a verdict.

The hashes catch damage and mix-ups. They do not protect against a dishonest server, and the page says so.

The AWS side is a lab command in the ansible repo, built and merged there before the first recorded run. The lab allows one server at a time, so the two servers run one after the other. Expected: `r8a.12xlarge` runs C9 and C15 side by side, then `Frob`, about 5 h; `r8i.12xlarge` runs `Frob`, about 2.5 h; about 9 h in all with setup and copying, and about 12 USD on spot or 35 USD on demand at the prices of 2026-12-26. No `r8a` time has been measured.

### 5. Rules for a rented start

- A home test of about 10 minutes, without swap, shows the job's process count and memory growth.
- Server size comes from a measured peak plus headroom. Maximum hours, maximum cost and what each outcome means are written down before the start. The operator approves each start.
- Each finished job's results are copied home and verified before the next job starts.
- A lost spot server is restarted once, only when the approved hours and cost still cover the whole lost phase and the upload. Otherwise the decision returns to the operator.

These are procedure, kept in a runbook. The lab's own limits enforce price and hours per server, not across servers.

### 6. ADR-0008

A dated amendment replaces the 2026-12-25 rule with: "C9, C15 or a C10 module that doesn't fit on an audit machine may be checked on another one, from files with identical hashes. Every check and every module still passes on two different processor models, and the public record names the machine that ran each one that moved."

It also corrects the reasons given on 2026-12-24 and 2026-12-25. `RADCOM` did not need more than 128 GB as one module: the checker was checking its 6,384 submodules with it, for the same reason C10 did not then check each module on its own.

## Rejected

- **An exception for `Frob`.** It passes, so none is needed.
- **Swap on a home machine.** `Frob`'s time there was mostly swapping.
- **Audits of whole runs on AWS.** Only three jobs do not fit at home.
- **Skipping the checker's memory cleanup at exit.** Saves about 11 % and changes a trusted program.

## Delivery

Five PRs: [PR1] limits, swap, options and file size; [PR2] C10, with Beal and Fibonacci re-run; [PR3] the statements; [PR4] moved work; [PR5] the ADR amendment and page changes. The recorded audit follows them.

## Requirements

- **R1.** `[PR1]` Every scoped step of `audit_external.py` runs with `MemorySwapMax=0` and a `MemoryMax` that is, unless R8 sets another, the machine's `MemAvailable` when the step starts minus 8 GiB. No fixed 128 GB limit remains.
- **R2.** `[PR1]` A step killed by its memory limit, by any other SIGKILL, or by its time limit makes its check `error` with a reason that begins `ran out of resources` for the memory and time cases. It never makes a check `pass` or `fail`.
- **R3.** `[PR1]` `audit.json` accepts `library_options`, an object from a module name to Lean options, applied to that module and every module below it in the generated lakefiles and to no other module. A key naming no module of the closure is refused.
- **R4.** `[PR1]` The size limit for reading `manifest.txt` is 64 MiB. The 16 MiB limit stays for source files.
- **R5.** `[PR1]` `audit.json` accepts `time_limits`, an object from a check id to seconds, which replaces that check's built-in step limit; an unknown check id or a value that is not a positive integer is refused. For C10 it sets the second pass's limit.
- **R6.** `[PR1]` C9 and C15 replay each distinct solution module once and report that number as `modules`.
- **R7.** `[PR2]` The patched lean4lean checks exactly the module it is given. C10 fails unless the `replaying` lines of all runs name every module of the closure exactly once.
- **R8.** `[PR2]` C10's first pass runs each module with `MemoryMax=8G` and the built-in time limit. Only a module stopped by that memory or time limit runs again, alone, after the first pass ends, with R1's limit. Running out again makes C10 `error`. A module whose proof is rejected is not run again and makes C10 `fail`.
- **R9.** `[PR2]` For a theorem that the module's imports already hold as a theorem with the same name, universe parameters and type and a different proof, the patched lean4lean type-checks the second proof against that type, keeps the first and prints `dupproof: checked second proof of <name>`. A second proof that does not check is a failure. A same-named constant that differs in any other way fails as before.
- **R10.** `[PR2]` `audit.json` accepts `expected_dupproofs`, sorted and unique. C10 fails unless the set of names printed by R9's lines equals it; an absent field means the empty set.
- **R11.** `[PR2]` `scripts/ExportCheck.lean` has a mode `empty <module>` that exits 0 with the line `export-check: empty <module>: 0 constants` when that module's own compiled data holds no constant, and exits 1 with a refusal line giving the count otherwise.
- **R12.** `[PR2]` `audit.json` accepts `expected_empty_modules`, sorted and unique. C10 accepts `checked 0 declarations` from a module that has commands only when the module is listed and R11's mode accepts it, and fails when a listed module checks any declaration or is not in the closure.
- **R13.** `[PR2]` C10's results record, for every module that ran in the second pass or was moved, its memory limit, peak memory, time and pass number, and for the first pass the largest peak and longest time.
- **R14.** `[PR2]` Tests feed the real patched checker a wrong second proof, an unlisted second proof, a listed one that does not occur, and a same-named definition that differs, and feed C10 a listed module that is not empty and an unlisted empty one. Each makes C10 `fail`.
- **R15.** `[PR3]` A comparator in `audit.json` may set `challenge_source` to `audits`, and its challenge and config are then read from `audits/<family>/` of the attested commit, hash-checked, and listed among the attested inputs.
- **R16.** `[PR3]` `audits/openai-bsd/` holds Sutherland's extraction byte for byte with its source URL and sha256 recorded, and the challenge for `completionExistence`, whose text before the `EllipticRank` namespace is identical to his file's; a test fails when the two differ.
- **R17.** `[PR3]` `audits/openai-bsd/audit.json` has three comparators for the theorems of Design section 1, each with solution module `OAI.NumberTheory.BSD.WeakBSD`, and `expected_modules` 14694.
- **R18.** `[PR3]` `audits/openai-bsd/audit.json` sets, for `OAI.NumberTheory.BSD.RADCOM` only, `backward.isDefEq.respectTransparency` and `backward.inferInstanceAs.wrap.reuseSubInstances` to false.
- **R19.** `[PR3]` `Sanity.lean` for the family proves: weak BSD unfolded; finiteness of the rank over ℚ; and, from theorems 2 and 3, that every elliptic curve over ℚ has a completed L-function whose zeros all have real part 1. For `IsElliptic` it holds a counterexample, or `site.json` says none was proved.
- **R20.** `[PR4]` `audit.json` accepts `min_memory_gib`, an object from a check id or a closure module to whole GiB. A step whose machine has less `MemAvailable` than its entry is not started; the check or module is recorded as `away` and the run continues with the checks that do not depend on it.
- **R21.** `[PR4]` `make audit-pack` with `RUN` and `JOBS` writes a package holding the files the jobs read and `PACKAGE.json` with every file's path, size and sha256, the checkers' sha256, the jobs with their limits, the family, the audited commit and the tool commit. It refuses a run whose files no longer match `manifest.txt`.
- **R22.** `[PR4]` `make audit-away` with `PACKAGE` refuses, before running any job, a missing, extra or different file, a tool commit that differs, and less free memory than a job's entry in `min_memory_gib`. It runs each job through the same functions and pass rules as a home run, with no network.
- **R23.** `[PR4]` For each job `make audit-away` records: result and reason, sha256 of `PACKAGE.json`, exact command and limits, exit code, whether a limit stopped it, the names or modules the checker reported, start and end time, peak memory with the name of the metric, memory samples, the cgroup's swap peak, `/proc/swaps` before and after, CPU model, kernel version, and the sha256 of every result file. Instance type, zone and image id are recorded when the caller supplies them.
- **R24.** `[PR4]` `make audit-import` with `RUN` and `RESULTS` refuses a result whose package hash, job set, tool commit or file hashes differ from the run's, or whose swap peak is not 0. It stores accepted results beside `results.json` and never changes that file.
- **R25.** `[PR4]` A run's verdict is derived from `results.json` and the imported results. A check that is `away` with no accepted result makes the verdict `error`. C10 passes only when home and imported results together satisfy R7, R10 and R12.
- **R26.** `[PR5]` `make audit-site` publishes a family as passed only when every check, and every C10 module, passed on two different CPU models across the recorded runs. Equal results, export hashes and package file hashes are required.
- **R27.** `[PR5]` The page of a run with moved work names each moved check or module and the machine, processor family, memory and region that ran it, and says that the file hashes detect damage and mix-ups and do not protect against a dishonest server.
- **R28.** `[PR5]` The family's page says that theorem 1 is the rank part of BSD only and makes no claim about the leading coefficient or Sha; that theorems 2 and 3 have no outside version known to us; that Sutherland extracted theorem 2's statement; that theorems 1 and 2 define the L-function differently and are not claimed equal; and which modules were built with extra options.
- **R29.** `[PR5]` ADR-0008 has a dated amendment with the exact sentence of Design section 6 and the corrected reasons, and `docs/` has a runbook with the rules of Design section 5.
- **R30.** `[PR4]` `audits/host.json` states the memory each moved job needs and that no audit step may use swap.
- **R31.** `[PR3]` C14 accepts in a challenge the whole lines `module`, `public import Mathlib` and `@[expose] public section`. It accepts a one-line `variable` or `open` command outside every compared block only when the same line stands in the source, in the same namespace and before the matching definition, or when `audit.json` lists that challenge line under the source's `context_differences`. A listed line that is not in the challenge, or that matches the source, is refused. Any other uncovered line is refused as today.
- **R32.** `[PR3]` `audits/openai-bsd/audit.json` names, for theorem 1, `FormalConjectures/Millennium/BSD.lean` and `FormalConjectures/Wikipedia/HasseWeil.lean` at commit `6d4b1f312c615f635929deee443bc13ca01d6110` with their sha256, covering `HasMeromorphicContinuation`, `WeakBSD` and `weakBSD`. The page prints every entry of `context_differences`.
- **V1.** Beal, Euclid and Fibonacci are re-run on `claude` and workstation after PR2 and pass with the export hashes already recorded.
- **V2.** One complete C10 pass over the 14,694 modules, `Frob` moved, on `claude` and on workstation, yields the final `expected_dupproofs`, `expected_empty_modules` and `expected_dupskips`, identical on both.
- **V3.** The five modules that check 0 declarations are `OAI.NumberTheory.RankCircuits.` followed by `Freeze.Lubricant`, `Freeze.Overseer`, `HX.Finite`, `HX.Hyper` and `NSA.Chain`; R11's mode accepts each.
- **V4.** A package made on `claude` and run in an empty directory there gives, for one small module and for a small family's C9 and C15, the same results as the home run.
- **V5.** The three comparators pass C11, C12, C16, C17 and C19 on both home machines.
- **V6.** Before the first rented start, the home test of Design section 5 is run for each job and its figures are given to the operator with the hours, cost and outcome meanings.
- **V7.** The operator reviews the two challenge files in `audits/openai-bsd/`, the `context_differences` and `site.json` in the PR that adds them.
- **V8.** The audit is recorded from `claude` and workstation, with the moved jobs of Design section 4, and every check passes.
- **N1.** No audit of Sha finiteness, BSD over function fields or the Tate results.
- **N2.** No module skipped, sampled or excused from a check.
- **N3.** No change to OpenAI's challenge or to Sutherland's extraction.
- **N4.** No AWS code or credentials in this repo.
- **N5.** No change to any recorded audit's results.
