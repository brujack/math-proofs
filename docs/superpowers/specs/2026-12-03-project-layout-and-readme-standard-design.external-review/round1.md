Tools: Read, Bash, SubagentHandback

The four lens rounds left the spec's core design sound, and the parts below should stay as they are. Lean resolves each cell through `Environment.getModuleIdxFor?`, which was measured, and the checker never parses Lean itself (N4). Stage 1 never needs lake, while stage 2 must build first, and a non-zero exit always fails (R9), so stale artifacts never resolve a cell. One `make build` is the only way the Mathlib cache gets fetched. The stage-2 tests skip only when `CI` is unset, as in math. Real-tree stage 2 runs only in the project workflows, which already have the Mathlib cache. The design itself has stopped changing. What remains are a test gap where a known expensive failure can hide, one rule whose enforcement covers only part of what it forbids, and a few scoping holes.

## F1.1 R15's `cache get` branch and its library list have no test, and the failure costs hours on CI

**Defect.** `tests/test_make_build.py` covers only the zero-library case. Nothing in A tests the other `make build` paths:

- with one or more libraries, `lake exe cache get` runs only when the manifest lists `mathlib`;
- `LIB=<Lib>` selects one library;
- without `LIB`, every library is built;
- with lake absent, it exits 1 with the `lake not found` message.

The `lake-probe` fixture uses core Lean only, so it exercises just the "no Mathlib, no fetch" branch.

**Failure.** `make build` has to pull two facts out of TOML and JSON in shell: the library list and whether `mathlib` is listed. A naive grep gets the library list wrong. Measured on the scaffold lakefile: `grep -c '^name *=' lakefile.toml` gives `3` (the package name and the `mathlib` require are counted too), while `tomllib` gives `['MathProofs']`. That was Python 3.14.8 on Ubuntu 26.04.1 with GNU Make 4.4.1.

- If the mathlib detection misfires, D's first project workflow skips `cache get` and builds Mathlib from source. That is the hours-long run against the 6-hour job cap that round 3 worked to avoid.
- If the library list is wrong, the zero-library short-circuit and `defaultTargets` disagree with what the checker counts.

The checker parses the same lakefile separately, so two parsers can disagree about which projects exist.

**Fix.**

- Extend `test_make_build.py` with a lake stub that logs its argv. Add one-library fixtures for:
  - a manifest that lists `mathlib`: expect `exe cache get`, then `build --wfail Foo`;
  - a manifest without it: expect no `cache get`;
  - `LIB` unset: expect a bare `build --wfail`;
  - lake absent: expect exit 1 and the message.
- Derive the library list in exactly one place, for example `python3 -I scripts/check_project_readmes.py --list-libs` (stdlib `tomllib`), and have `make build` call it.
- Changes R15 and the section 6 bullet.

## F1.2 R11's import rule misses the module-system import forms (unmeasured)

**Defect.** The checker "reads each `.lean` file's `import` header lines". Lean 4's module system also has `public import X`, `meta import X` and `import all X`. As I recall, Mathlib already uses the `module` header with `public import`. I could not measure this: there is no lake or Mathlib checkout on this host.

**Failure.** A project file written in Mathlib's style says `public import FermatLittle`. A `^import` regex never sees it, so R11 passes. Later, an edit under `fermat-little/` breaks `euclid`, and `euclid.yml` never runs: the exact failure section 1 exists to prevent.

**How to check.** On a host with the Mathlib checkout, run `grep -rhoE '^(public |meta |private )*import( all)?' .lake/packages/mathlib/Mathlib | sort | uniq -c`.

**Fix.**

- Define the header grammar in the spec: optional modifiers (`public`, `meta`, `private`), `import`, optional `all`, then the module name.
- Add one fixture case per form to section 6 and R11.
- Alternative that fits N4 better: put the import-closure check in stage 2, where Lean knows the real imports. But stage 2 runs only per project in project workflows, so this would move the check off `scripts.yml`. Record the trade-off either way.

## F1.3 No CI job is guaranteed to enforce R2's correspondence for project `CLAUDE.md` files and `docs/` link targets

**Defect.**

- R14's `scripts.yml` filter omits `*/CLAUDE.md`, `docs/**` and `LICENSE`.
- The project workflows run only `--project <project>`, and R26 does not say whether `--project` runs the R2 project-list checks or only that project's README checks.
- Math's `scripts.yml` has the same `docs/` and `LICENSE` gap, so this is inherited, not new.

**Failure.**

- A PR that deletes `euclid/CLAUDE.md` passes all CI if `--project` skips the project list. `scripts.yml` does not trigger on that path, and `euclid.yml` checks only the README.
- A PR that renames an ADR linked from the root README breaks a relative link that no workflow checks. Pre-push would catch it, but pre-push is not the gate.
- Pre-push (R21) does not trigger stage 1 on `CLAUDE.md` or `.github/workflows/` changes either.

**Fix.** State in R26 that `--project` still runs the full stage-1 project-list and correspondence checks, or add `*/CLAUDE.md`, `docs/**` and `LICENSE` to R14. Add `CLAUDE.md` and `.github/workflows/` to R21's stage-1 triggers.

## F1.4 Pre-push's touched-project list can make `--project` exit 2, and exit 2 has two meanings

**Defect.**

- R21 runs `--project <project>` for each project the push touches, but never says how a touched path becomes a project name.
- R26 makes an undeclared name exit 2.
- Exit 2 also means "lake not found" (R10).

**Failure.**

- A push that deletes or renames a project touches a directory that is no longer declared. The checker exits 2, and either the hook blocks a legitimate push or, if it reads exit 2 as "lake absent", it prints the skip line and lets the push through.
- A touched `docs/adr/README.md` read as project `docs` does the same.

**Fix.**

- The hook takes the touched top-level directories and keeps only those declared in the lakefile at HEAD.
- It tests `command -v lake` itself before deciding to skip, and treats any exit 2 from the checker as a failure.
- Changes R21.

## Smaller items

- F1.5: The lean-probe `sorry` case modifies `Probe.A`, and every stage-2 case builds `.lake` inside the fixture. The spec does not say to copy the committed fixture into a temporary directory first. Without the copy the test dirties the tracked tree, and a failed run leaves a `sorry` in it. State the copy in section 6.
- F1.6: R17 says the fixture's `lean-toolchain` equals the root's, but nothing enforces it, and `renovate.json` says toolchain bumps are by hand. Add a one-line equality test, or drop the claim.
- F1.7: `make -C <root> -f <repository>/Makefile build` runs with the fixture as the working directory. Any repo-relative path inside the `build` recipe (for example a `scripts/...` helper added for F1.1) then resolves inside the fixture and fails. Require the recipe to locate helpers through `$(dir $(lastword $(MAKEFILE_LIST)))`.
- F1.8: The cases "lake absent with cells (exit 2)" and "lake absent without cells (exit 0)" need no real lake. They should not sit behind the stage-2 skip, or they never run on `claude`.
- F1.9: Section 6 says root Python is type-checked with pyright, but no requirement names where pyright runs. Math runs it through `test_root_pyright_scope.py`. Add a requirement or drop the sentence.
- F1.10: The `make test` target (currently `test: lint build`) is not described after A, and pre-push no longer calls it. Say what it becomes.
- F1.11: The Context section cites scaffold commit `203a947`, which is not in this clone's history (`git log --all` has no such commit). Fix the id or drop it.

There is no prior `## External Review` section and no `Author response` table, so I have no accepted or not-accepted lines to give.

F1.1 and F1.2 must be fixed before the plan: the first is a requirement with no test whose failure costs hours of CI, and the second is a rule its check does not fully cover. F1.3 and F1.4 are one-sentence edits to R26 and R21 and should go in at the same time. The rest can be settled in the plan. The design itself has not changed across rounds and these findings are about enforcement and tests, so another review round is not worth its cost.

Recommend: stop
