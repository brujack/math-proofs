Tools: Read, Bash, SubagentHandback

A7/R8 is the right fix for round 1's finding, and these parts should stay as they are:
- The challenge copy is placed at its `challenge_module` path, so the module name and the file location agree by construction, with no extra check.
- Beal's challenge paths already equal its module paths (`ComparatorChallenges/Beal.lean` is `ComparatorChallenges.Beal`), so the derived rule leaves Beal's challenge files where they are.
- The `.*` solution glob applies only when a root equals `module_prefix`. That is correct. If Beal got `OAI.*` with no `OAI.lean` in the closure, the build would break, so keep it conditional.
- The loader change is small: `module_prefix` is read in only three places (`_check_roots`, `_check_solution_module`, `make_sol`), and `compute_closure` already resolves `Euclid` to `src/euclid/Euclid.lean`.

One gap remains. The new mapping is applied to only one of the places that read the challenge copy in `pristine/`.

## F2.1 A7 moves the pristine challenge copy but updates only C1's read. C3's warning count still matches on `cmp.challenge`, so Euclid's C3 fails

**Defect.** A7 copies each challenge to its module path, here `pristine/EuclidChallenge.lean`. It then says only "C1's pinned-bytes read … follow[s] the same mapping". Four other places in `scripts/audit_external.py` read or match the pristine copy by the source-relative path `cmp.challenge`:
- `_warning_counts`, which C3 uses to count `sorry` warnings per comparator: `file == c.challenge or file.endswith("/" + c.challenge)`.
- `_judge_entries` (C14): `pristine.joinpath(*cmp.challenge.split("/"))`.
- `_coverage_failures` (C14): `_pinned_bytes(…/pristine, cmp.challenge, …)`.

The current reads in `copy_challenges` and `_pin_lines` take the bytes from `src/` and must keep using `cmp.challenge`.

**Concrete failure.** For Euclid, `cmp.challenge` is `challenge/EuclidChallenge.lean`, but Lake reports the warning against `EuclidChallenge.lean`. `_warning_counts` therefore attributes the warning to no comparator and raises `SetupError`, so C3 fails. V3 then cannot get 17 passes. The two C14 readers do not matter for Euclid, which has no statement sources. They would hit a missing file for the next project that has both a statement source and a challenge path different from its module path.

**Measurement.** I called `_warning_counts` with Euclid's comparator (Python 3.14.8, Linux 7.0.0-43, `scripts/audit_external.py` at c6d7e89):

```
EuclidChallenge.lean            SetupError build warning: warning: EuclidChallenge.lean:5:8: declaration uses `sorry`
./EuclidChallenge.lean          SetupError build warning: warning: ./EuclidChallenge.lean:5:8: declaration uses `sorry`
challenge/EuclidChallenge.lean  {'Euclid': 1}
```

I did not run Lake, so the exact file prefix Lake prints is unmeasured. It fails either way, because only the source-relative path matches.

**Why the tests would miss it.** In every existing fixture in `tests/test_audit_external.py` (lines 76-80, 3394-3429, 4154-4169) the challenge path equals the module path. If R8's new "C3/C5 fixture test on a root-module project" copies that pattern, it passes against the broken code. V2 runs only C5 and C10, so the first place this would show is V3.

**Smallest fix.**
- In A7, name one function that gives the pristine path from `challenge_module`. Require every pristine reader to use it: C1, C3's warning count, and both C14 readers. Reads from `src/` keep `cmp.challenge`.
- In R8, require the fixture's challenge source path to differ from its module path, as Euclid's does (`challenge/X.lean` for module `X`).

## Smaller items

- F2.2: R8 says "a Beal pristine tree is unchanged", but A7 replaces the fixed `ComparatorChallenges.+` glob. Beal's pristine `lakefile.toml` therefore changes, and the existing test `test_generated_lakefile_is_ours_and_pins_mathlib` pins the old glob. Change R8 to say Beal's challenge copies land at the same paths and build the same modules. V1's export hashes are the real proof.
- F2.3: The copy location now depends on `challenge_module` in `audit.json`, while the comparator reads `challenge_module` and `solution_module` from the unchanged `comparator.json`. `_config_rules` does not check that the two agree. A mismatch fails closed in C12/C17, not as a false pass, so this is cheap hardening: one more `_config_rules` comparison.
- F2.4: A derived root can now collide with a file the tool writes into `pristine/`. For example, a `challenge_module` named `Sanity` would overwrite `pristine/Sanity.lean`. The loader should refuse that name.
- F2.5 (implementation note, not design): once A2 removes `lean4export` at v4.36.0, `_input_paths` still reads `ctx.pins.lean4export.patch`, so `ToolPins.lean4export` has to become optional. The plan will find this, but name it as an A2 task.

Checked and not raised:
- How Euclid's `module` / `public import` files are handled. Proof bodies in `.olean.private` were settled in the original audit spec, and the targets scan needs a value for each pinned name, so a statements-only export fails closed.
- C5's built-equals-closure check under `Euclid.*`.
- How C12/C17 resolve modules: by name, with no dependence on file layout.
- The Delivery order against C5 and V2: they now agree.

F1.1: accepted
F1.2: accepted
F1.3: accepted
F1.4: accepted

Fix F2.1 in the spec text before the plan; it is a sentence in A7 and a fixture constraint in R8. F2.2 to F2.4 are wording or one-line hardening. The design has stopped moving, so another round is not worth running: the R8 fixture test, written as F2.1 asks, will catch whatever is left.

Recommend: stop
