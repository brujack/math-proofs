Tools: Bash, Read, SubagentHandback

The core design is sound. The `faithful` rule is closed over references, so it needs no separate reachability walk. "Reached" is defined over whole inductive blocks. A changed format version is an `error`, not a failed proof. The Python side counts constants independently. I recounted the six kept exports with my own script and got the spec's figures exactly: 688 / 4,379, 1,497 / 129,739 and 837 / 129,741. All six open with format `3.1.0`. The exporter source (`LeanExport/Basic.lean`, v4.36.0) agrees with R3 on mutual `all` lists and recursor sets. `lake comparator`'s `Compare.lean` agrees with R5 on pinned theorems. Do not change those parts.

## F1.1 The audited solution can replace the checker's C library at run time

**Defect.** R9 protects the compile step from the audited tree, then runs the binary through `lake env` in `sol/`. `lake env` also sets `LD_LIBRARY_PATH`, and that path includes `sol/.lake/build/lib` (`Workspace.augmentedSharedLibPath`). The compiled checker links glibc dynamically, so a glibc-named library planted there loads into the checker before `main`.

**Failure.**
- C5 builds the solution with `sol/.lake/build` writable, and elaboration can run arbitrary IO.
- `_c5_rules` compares only the `.olean` set with the closure. An extra `lib/librt.so.1` is simply listed in `manifest.txt`, and every later manifest gate accepts it.
- That one file can then forge R7's success line, with an empty stderr and exit 0. The expected count is no defence, because the planted code can read the export.

**Measurement** (Lean 4.36.0 release, glibc 2.43, Ubuntu x86_64, dependency-free Lake project in the scratch directory). I compiled a small `import Lean` program with `lean -c` and `leanc`, and planted a `librt.so.1` with a constructor in `.lake/build/lib`:

```
$ LEAN_ABORT_ON_PANIC=1 lake env .../chk NoSuchModule
export-check: faithful Foo: 4379 constants, 0 unreached
rc=0
$ lake env /lib64/ld-linux-x86-64.so.2 --list .../chk | grep librt
librt.so.1 => .../p/.lake/build/lib/librt.so.1
```

**Scope.**
- From reading the code, a full run would still not end `pass`. The loader trace before C15 (`_ldd_binaries`) refuses a workspace copy of glibc, so C15 to C17 report `error`.
- C19 itself would record `pass`. R13 depends on C19's status, not the run's verdict, so the page of such a run would make C19's claims.
- The release `leanchecker` resolves the planted library the same way. C9 and C11 use the same `lake env` route, and so does C10's lean4lean, which I did not trace. C19 would therefore share a failure with the checks it is meant to be independent of. Changing those is outside N2 and belongs in a Backlog row.

**Smallest fix.** In R9, run the checker through the system loader with an explicit library path:

`lake -f <lakefile> env /lib64/ld-linux-x86-64.so.2 --library-path /usr/lib/x86_64-linux-gnu <binary> ...`

With the library still planted, this form ran the real checker and gave the correct output. It keeps `LEAN_PATH` from `lake env`, so V7 is unaffected. Module search still works because `lake env` sets `LEAN_SYSROOT`. Add one R9 test: a glibc-named library planted in `sol/.lake/build/lib` must not load. An alternative is to reuse C15's loader trace on the checker, which refuses the library instead of ignoring it. Section 2's sentence "so an audited build cannot shadow `import Lean`" should also cover run time.

## Smaller items

- F1.2 R9 sets `LEAN_SYSROOT` for the run, but `lake env` overwrites it. With `LEAN_SYSROOT=/nonsense`, `lake env printenv LEAN_SYSROOT` printed the toolchain path. The setting does nothing for the checker, and Lake's own install detection can read it. Drop it from R9, or say that `lake env` supplies it. `LEAN_ABORT_ON_PANIC=1` does pass through.
- F1.3 R9 applies the manifest gate, but R10's exhaustive list of `fail` causes omits a gate refusal. C9 to C11 report it as `fail`. Add it to R10.
- F1.4 R8's "test-only walk that does not enter pinned types" does not say where that walk lives. A flag in `ExportCheck.lean` would put a weakened mode in the attested binary. Say that the test patches a copy of the source, and fails if the patch does not apply.
- F1.5 No requirement amends ADR-0007, although C15 to C17 and C18 each have a dated amendment there. C19 changes the trust argument and discloses a shared loader. Add the amendment to R15.
- F1.6 Every `Disposition:` line in the Multi-Lens Review is blank, while the text says the dispositions are the operator's. The operator should fill them in before the plan.

I did not measure a full C19 run, the workstation, or the claims about v4.37.1 and v4.38.0-rc2.

No earlier external round exists, so there are no author responses to accept or refuse.

Fix F1.1 in R9 before the plan. F1.2 to F1.5 are one-line edits for the same revision. Another round is not worth running: the only design finding is confined to how the checker is launched, its fix is measured, and the planted-library test will show whether it holds.

Recommend: stop
