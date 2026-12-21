Tools: Read, Bash, SubagentHandback

The v4.35+ exporter split is the right shape and should stay as it is. Release `leanexport` feeds C3 and C11, so C12 never depends on a source tree, and C16 compares that against the source-built `leanexport`, the same two-builds-of-one-exporter test as today. The site-only rename also stays: it keeps every Beal record anchored, so `GitReader.recorded` and `_inputs_reviewed` keep the Beal note with no re-run. The premise holds as well: `load_tools` refuses v4.36.0, `SOURCE_TOOLCHAINS` is a constant pair, and C16 is pinned to `SOURCE_TOOLCHAINS[0]`. I checked core `leanexport`'s command line at v4.36.0 (`src/LeanExport.lean`: `args.span (· != "--")`). It takes the same `Module -- names` form that `_export_cmd` builds, so A2 needs no command change. One thing is wrong: the Euclid config in B cannot be loaded or built by the tool as specified, and A names none of the tool changes it needs.

## F1.1 Section B's Euclid config is refused by the loader and does not match the tool's source and challenge layout; A has no item for the changes

The tool assumes three things Euclid does not do:
- Every closure root and the `solution_module` sit strictly under `module_prefix`.
- `src_root` is the directory holding `<Prefix>/…lean`.
- Challenges are modules of the fixed `ComparatorChallenges` library, with glob `ComparatorChallenges.+`.

Euclid breaks all three. Its root module is `Euclid` itself. Its sources sit at `euclid/Euclid.lean` (lakefile `srcDir = "euclid"`). Its challenge is module `EuclidChallenge` at `euclid/challenge/EuclidChallenge.lean`.

What goes wrong with B1/B3/R7 as written:
- **Load.** `_check_roots` refuses `closure_roots ["Euclid"]` and `_check_solution_module` refuses `solution_module "Euclid"`. Both need a dotted tail under the prefix.
- **Repo-root subdir (B2/R8).** Even with that fixed, `src_root` would be the checkout root. `compute_closure` would read `src/Euclid.lean`, which does not exist; the file is `src/euclid/Euclid.lean`. The round-2 fix (B2/R8) adds a no-sparse-checkout path that solves nothing. The tool writes its own lakefile and never reads the audited one, so `subdir: "euclid"` already fetches everything needed: the cone includes root files.
- **C5.** `make_sol` writes the solution library with glob `Euclid.+`. As I recall, Lake's `.+` matches strict submodules only, so `Euclid` is not built. If so, `built != closure` and C5 fails. To check, build `AuditSolution` in a toy project.
- **C3 and C4.** `copy_challenges` writes the challenge to `pristine/<cmp.challenge>`. The pristine library is `ComparatorChallenges` with no `srcDir`, so module `EuclidChallenge` would have to be at `pristine/EuclidChallenge.lean`. C3's `lake build EuclidChallenge` cannot find it, and `Sanity.lean` cannot import it.
- **C12 and C17.** `comparator_config` passes the upstream `comparator.json` through unchanged. It names `challenge_module: EuclidChallenge` and `solution_module: Euclid`, so the comparator needs both modules built under exactly those names.

Measurement: I called `load_config` on a synthesized `euclid/audit.json` (Python 3.14.8, Linux 7.0.0, `scripts/audit_external.py` at 7d298f1):

```
roots=[Euclid], sol=Euclid        ConfigError euclid/audit.json: closure root 'Euclid' is not a module under Euclid
roots=[Euclid.Basic], sol=Euclid  ConfigError ... comparators[0]: solution_module 'Euclid' is not under Euclid
roots/sol=Euclid.Basic            OK
subdir=''                         ConfigError euclid/audit.json: subdir must be a non-empty string
subdir='.'                        ConfigError euclid/audit.json: subdir '.' is not a plain relative path
```

I did not run C3, C5, C4 or the comparator; those failures are read from the code.

V2 (`CHECKS=C5,C10` before PR A merges) would catch this on its first run. But the plan would have no task for the fix, and the fix is tool work in PR A.

Smallest fix:
- **Drop B2/R8 and measurement row 29.** Set `subdir` to `euclid`, `config` to `comparator.json` and `challenge` to `challenge/EuclidChallenge.lean`.
- **Add an item to A, with requirements:**
  - A closure root and `solution_module` may equal `module_prefix`.
  - The solution library's glob then covers the root module, for example `Euclid.*`. Measure that glob first.
  - The pristine challenge library is derived from each `challenge_module`: the copy lands at the module's path, and the library has those roots. It is no longer the fixed `ComparatorChallenges.+`.
  - C1's pinned-bytes read follows the same mapping.
  - A loader test and a C3/C5 fixture test cover a root-module project.
- **Restate V2** to run on that tool.

## Smaller items

- F1.2: V2 runs `make audit FAMILY=euclid` before PR A merges, but `audits/euclid/audit.json` lands in PR B. Say where V2's config lives (local and uncommitted, or moved into A), and whether `freeze_inputs` accepts an uncommitted config.
- F1.3: `Sanity.lean` (B4/R9) must import the challenge module, so its import line depends on F1.1's layout decision. Name it once that is fixed.
- F1.4: Measurements and dispositions are dated 2026-12-21, and the population note says "GitHub API reads on 2026-12-21". The spec is dated 2026-12-20. If the 2026-12-21 dates are UTC, say so; otherwise correct them.

Leaving alone: the C14 no-source path (passes with `no independent statement source`, so V3's all-`pass` holds), `attest` returning `unattested` for C3/C11 without failing, the header parser (it already handles `module` and `public import`), Euclid drift since `e3abfc6` (only `lakefile.toml` changed, and the audit does not read it), and the R13/R16 renderer text.

F1.1 must be fixed before the plan: it changes A's scope and removes B2/R8. F1.2 and F1.3 follow from it. Another round is worth running once, because the challenge-layout change is new tool design and has not been reviewed.

Recommend: another round
