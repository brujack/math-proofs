"""Tests for scripts/check_project_readmes.py: lakefile and manifest parsing, the
naming rule, the project-list correspondence check, the stage-1 README, root README
and import checks, the CLI flags, and stage-2 cell resolution against the core-Lean
fixture in tests/fixtures/lean-probe."""

import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from typing import Any, ClassVar, Self
from unittest import mock

GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from scripts import check_project_readmes as cpr

SCAFFOLD_LAKEFILE = """\
name = "MathProofs"
defaultTargets = ["MathProofs"]

# A comment naming [[lean_lib]] twice: [[lean_lib]] name = "Fake"
[leanOptions]
autoImplicit = false

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

[[lean_lib]]
name = "MathProofs"
globs = ["MathProofs.*"]
"""

MATHLIB_REQUIRE = """
[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
"""

REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"


def mathlib_entry(**changes: Any) -> dict[str, Any]:
    entry: dict[str, Any] = {
        "name": "mathlib",
        "type": "git",
        "url": MATHLIB_URL,
        "rev": REV,
        "inputRev": REV,
        "scope": "leanprover-community",
        "subDir": None,
        "manifestFile": "lake-manifest.json",
        "inherited": False,
        "configFile": "lakefile.lean",
    }
    return {**entry, **changes}


def dep_entry(name: str = "batteries", **changes: Any) -> dict[str, Any]:
    entry: dict[str, Any] = {
        "name": name,
        "type": "git",
        "url": f"https://github.com/leanprover-community/{name}",
        "rev": "b4b25a3886a16daacaf6615c2eea7170a6e8f458",
        "inputRev": "main",
        "scope": "leanprover-community",
        "subDir": None,
        "manifestFile": "lake-manifest.json",
        "inherited": True,
        "configFile": "lakefile.toml",
    }
    return {**entry, **changes}


def fake_tracked(root: Path) -> list[str]:
    """Stands in for `git ls-files` where `subprocess.Popen` is faked: one module
    under each declared library, so only stage 2's calls are counted."""
    projects, _ = cpr.split_libs(cpr.declared_libs(root))
    return [
        path
        for lib, src in projects
        for path in (f"{src}/{lib}/Basic.lean", f"{src}/challenge/{lib}Challenge.lean")
    ]


MISMATCH_MESSAGE = (
    "lake-manifest.json: mathlib entry does not match the pinned requirement"
)


def manifest_text(*packages: dict[str, Any], **top: Any) -> str:
    """A `lake-manifest.json` with Lake's top-level layout, `top` overriding fields."""
    data: dict[str, Any] = {
        "version": "1.3.0",
        "packagesDir": ".lake/packages",
        "packages": list(packages),
        "name": "Fixture",
        "lakeDir": ".lake",
        "fixedToolchain": False,
    }
    return json.dumps({**data, **top})


FIXTURE = REPO_ROOT / "tests" / "fixtures" / "lean-probe"

BADGE_URL = (
    "https://github.com/brujack/math-proofs/actions/workflows/{p}.yml"
    "/badge.svg?event=pull_request"
)


def good_readme(project: str, lib: str | None = None) -> str:
    """A project README that passes every stage-1 rule."""
    lib = lib or cpr.lib_name(project)
    badge = BADGE_URL.format(p=project)
    return f"""\
# {project}

[![CI]({badge})](https://github.com/brujack/math-proofs/actions)

A summary. Back to the [root](../README.md).

## What it proves

## Quick start

## The mathematics

### What it rests on

## The proof in Lean

### From math to Lean

| Step | Mathematics | Lean |
|---|---|---|
| 1 | The theorem | `{lib}.lean:{lib}.thm` |

## Axioms

## Statement fidelity

## Build and test

## References

- A paper, https://doi.org/10.1234/example
"""


SITE_URL = "https://brujack.github.io/math-proofs/"


def root_row(project: str) -> str:
    badge = BADGE_URL.format(p=project)
    return f"| [{project}]({project}/README.md) | A theorem | ![CI]({badge}) |"


def audit_row(family: str) -> str:
    return f"| [{family}]({SITE_URL}{family}/) | A proof | pass |"


def root_readme(projects: list[str], audits: tuple[str, ...] = ()) -> str:
    """A root README that passes every stage-1 rule for `projects` and `audits`."""
    rows = "".join(root_row(p) + "\n" for p in projects)
    audit_rows = "".join(audit_row(f) + "\n" for f in audits)
    return f"""\
# math-proofs

## Proofs

### Number theory

| Project | Theorem | CI |
|---|---|---|
{rows}
## Audits

| Audit | Proof | Verdict |
|---|---|---|
{audit_rows}
## Quick Reference

## Development Setup

## Architectural Decisions

## License
"""


GOOD_FORBIDDEN = '{"forbidden": {}}\n'


def good_comparator(lib: str, **changes: Any) -> str:
    """A `comparator.json` of the exact R4 shape for project library `lib`."""
    data: dict[str, Any] = {
        "challenge_module": f"{lib}Challenge",
        "solution_module": lib,
        "theorem_names": [f"{lib}.headline"],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }
    return json.dumps({**data, **changes}, indent=2) + "\n"


def mutate(text: str, old: str, new: str) -> str:
    """`text` with `old` replaced by `new`; fails loudly when `old` is absent."""
    if old not in text:
        raise AssertionError(f"fixture has no {old!r}")
    return text.replace(old, new, 1)


def needs_module(lib: str, src: str) -> str:
    return (
        f"lakefile.toml: library {lib} needs at least one module under {src}/{lib}/; "
        f'globs = ["{lib}.*"] requires the directory'
    )


def bad_src(lib: str, src: str) -> str:
    return (
        f"lakefile.toml: library {lib} has srcDir {src}, expected a kebab-case "
        f"directory whose UpperCamelCase is {lib}"
    )


class RepoCase(unittest.TestCase):
    """Builds fixture trees in a temp dir."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.libs: list[tuple[str, str]] = []
        self.git("init", "-q")

    def git(self, *args: str, input: bytes | None = None) -> bytes:
        """Run git in the fixture root without the repository variables a hook
        exports; returns its stdout."""
        env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
        done = subprocess.run(
            ["git", "-C", str(self.root), *args],
            check=True,
            env=env,
            input=input,
            stdin=None if input is not None else subprocess.DEVNULL,
            capture_output=True,
        )
        return done.stdout

    def track(self, *rels: str) -> None:
        """Stage fixture files so `git ls-files` lists them."""
        self.git("add", "--", *rels)

    def write(self, rel: str, text: str = "") -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def write_lakefile(self) -> None:
        names = ", ".join(f'"{lib}"' for lib, _ in self.libs)
        body = f'name = "Fixture"\ndefaultTargets = [{names}]\n' + MATHLIB_REQUIRE
        for lib, src in self.libs:
            body += (
                f'\n[[lean_lib]]\nname = "{lib}"\nsrcDir = "{src}"\n'
                f'globs = ["{lib}.*"]\n' + challenge_block(lib, src)
            )
        self.write("lakefile.toml", body)
        self.write("lake-manifest.json", manifest_text(mathlib_entry()))

    def project(self, name: str, lib: str | None = None) -> None:
        lib = lib or cpr.lib_name(name)
        self.libs.append((lib, name))
        self.write_lakefile()
        self.write(f"{name}/{lib}.lean", "")
        # `globs = ["<Lib>.*"]` needs the directory, so a library has a tracked module.
        self.write(f"{name}/{lib}/Basic.lean", "")
        self.track(f"{name}/{lib}/Basic.lean")
        challenge = f"{name}/challenge/{lib}Challenge.lean"
        self.write(challenge, "import Mathlib\n")
        self.track(challenge)
        self.write(f"{name}/comparator.json", good_comparator(lib))
        self.write(f"{name}/forbidden.json", GOOD_FORBIDDEN)
        self.write(f"{name}/README.md", good_readme(name, lib))
        self.write(f"{name}/CLAUDE.md", f"# {name}\n")
        self.write(f".github/workflows/{name}.yml", f"name: {name}\n")
        self.write("README.md", root_readme([src for _, src in self.libs]))

    def edit(self, rel: str, old: str, new: str) -> None:
        path = self.root / rel
        path.write_text(
            mutate(path.read_text(encoding="utf-8"), old, new), encoding="utf-8"
        )

    def run_main(self, *argv: str) -> tuple[int, str, str]:
        out, err = StringIO(), StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            code = cpr.main([*argv], root=self.root)
        return code, out.getvalue(), err.getvalue()


class DefaultTargetsTests(RepoCase):
    """`make build` with no LIB runs `lake build --wfail` on the default targets, so
    they must be exactly the declared libraries: Lake warns on none, and --wfail
    turns that warning into a failed build."""

    MISSING = "lakefile.toml: defaultTargets is missing library Euclid"

    def test_matching_targets_pass(self) -> None:
        self.project("euclid")
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_empty_targets_miss_the_library(self) -> None:
        self.project("euclid")
        self.edit("lakefile.toml", 'defaultTargets = ["Euclid"]', "defaultTargets = []")
        self.assertEqual(cpr.check_project_list(self.root), [self.MISSING])

    def test_absent_key_misses_the_library(self) -> None:
        self.project("euclid")
        self.edit("lakefile.toml", 'defaultTargets = ["Euclid"]\n', "")
        self.assertEqual(cpr.check_project_list(self.root), [self.MISSING])

    def test_one_missing_of_two(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        self.edit(
            "lakefile.toml",
            'defaultTargets = ["Euclid", "FermatLittle"]',
            'defaultTargets = ["Euclid"]',
        )
        self.assertEqual(
            cpr.check_project_list(self.root),
            ["lakefile.toml: defaultTargets is missing library FermatLittle"],
        )

    def test_stray_name_is_not_a_declared_library(self) -> None:
        self.project("euclid")
        self.edit("lakefile.toml", '["Euclid"]', '["Euclid", "Ghost"]')
        self.assertEqual(
            cpr.check_project_list(self.root),
            [
                (
                    "lakefile.toml: defaultTargets names Ghost, "
                    "which is not a declared library"
                )
            ],
        )

    def test_absent_key_with_no_libraries_is_fine(self) -> None:
        self.write("lake-manifest.json", manifest_text(mathlib_entry()))
        self.write("lakefile.toml", 'name = "X"\n' + MATHLIB_REQUIRE)
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_empty_targets_with_no_libraries_is_fine(self) -> None:
        self.write("lake-manifest.json", manifest_text(mathlib_entry()))
        self.write(
            "lakefile.toml", 'name = "X"\ndefaultTargets = []\n' + MATHLIB_REQUIRE
        )
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_non_list_value_is_a_usage_error(self) -> None:
        self.project("euclid")
        self.edit("lakefile.toml", '["Euclid"]', '"Euclid"')
        code, _, err = self.run_main("--stage", "1")
        self.assertEqual(code, 2)
        self.assertIn("lakefile.toml: defaultTargets is not a list of names", err)

    def test_non_string_entry_is_a_usage_error(self) -> None:
        self.project("euclid")
        self.edit("lakefile.toml", '["Euclid"]', "[1]")
        self.assertEqual(self.run_main("--stage", "1")[0], 2)

    def test_finding_reaches_main(self) -> None:
        self.project("euclid")
        self.edit("lakefile.toml", '["Euclid"]', "[]")
        self.assertEqual(self.run_main("--stage", "1")[:2], (1, self.MISSING + "\n"))

    def test_real_tree_passes(self) -> None:
        self.assertEqual(cpr.check_project_list(REPO_ROOT), [])

    def test_probe_fixture_with_empty_targets_is_reported(self) -> None:
        lakefile = (FIXTURE / "lakefile.toml").read_text(encoding="utf-8")
        self.write("lakefile.toml", mutate(lakefile, '["Probe"]', "[]"))
        self.assertIn(
            "lakefile.toml: defaultTargets is missing library Probe",
            cpr.check_project_list(self.root),
        )


def _lib_block(lib: str, extra: str = "") -> str:
    return f'\n[[lean_lib]]\nname = "{lib}"\n{extra}'


def challenge_block(lib: str, src: str) -> str:
    """The `[[lean_lib]]` of `lib`'s challenge library: no globs, srcDir `<src>/challenge`."""
    return f'\n[[lean_lib]]\nname = "{lib}Challenge"\nsrcDir = "{src}/challenge"\n'


class StructureCase(RepoCase):
    """Stage-1 structure rules of the lakefile, manifest and tracked .lean files."""

    def lakefile(
        self, requires: str = MATHLIB_REQUIRE, libs: str | None = None
    ) -> None:
        if libs is None:
            libs = _lib_block(
                "Euclid", 'srcDir = "euclid"\nglobs = ["Euclid.*"]\n'
            ) + challenge_block("Euclid", "euclid")
        self.write(
            "lakefile.toml",
            'name = "X"\ndefaultTargets = ["Euclid"]\n' + requires + libs,
        )
        self.write("lake-manifest.json", manifest_text(mathlib_entry()))

    def findings(self) -> list[str]:
        return cpr.check_project_list(self.root)


class ChallengeLibraryTests(StructureCase):
    """R1, R2 and R6: every project library has a `<Lib>Challenge` library at
    `<project>/challenge` with no globs, and challenge libraries are not projects."""

    def missing(self, lib: str = "Euclid") -> str:
        return f"lakefile.toml: project {lib} has no challenge library {lib}Challenge"

    def wrong(self, lib: str = "Euclid", src: str = "euclid") -> str:
        return (
            f"lakefile.toml: challenge library {lib}Challenge must declare "
            f'srcDir = "{src}/challenge" and no globs'
        )

    def orphan_lib(self, lib: str = "Euclid") -> str:
        return (
            f"lakefile.toml: challenge library {lib}Challenge has no project "
            f"library {lib}"
        )

    def project_lakefile(self, challenge: str) -> None:
        self.lakefile(
            libs=_lib_block("Euclid", 'srcDir = "euclid"\nglobs = ["Euclid.*"]\n')
            + challenge
        )

    def test_valid_project_and_challenge_pass_all_of_stage_1(self) -> None:
        self.project("euclid")
        self.assertEqual(self.findings(), [])

    def test_missing_challenge_fires(self) -> None:
        self.project_lakefile("")
        self.assertIn(self.missing(), self.findings())

    def test_missing_challenge_fixed_form_passes(self) -> None:
        self.project_lakefile(challenge_block("Euclid", "euclid"))
        self.assertNotIn(self.missing(), self.findings())

    def test_wrong_src_dir_fires(self) -> None:
        self.project_lakefile(_lib_block("EuclidChallenge", 'srcDir = "euclid"\n'))
        self.assertIn(self.wrong(), self.findings())

    def test_absent_src_dir_fires(self) -> None:
        self.project_lakefile(_lib_block("EuclidChallenge"))
        self.assertIn(self.wrong(), self.findings())

    def test_globs_key_fires(self) -> None:
        self.project_lakefile(
            _lib_block(
                "EuclidChallenge",
                'srcDir = "euclid/challenge"\nglobs = ["EuclidChallenge.*"]\n',
            )
        )
        self.assertIn(self.wrong(), self.findings())

    def test_suffixed_library_without_stem_is_a_project(self) -> None:
        self.project_lakefile(
            challenge_block("Euclid", "euclid") + challenge_block("Ghost", "ghost")
        )
        self.assertIn(bad_src("GhostChallenge", "ghost/challenge"), self.findings())
        self.assertNotIn(self.orphan_lib("Ghost"), self.findings())

    def test_challenge_without_project_fixed_form_passes(self) -> None:
        self.project_lakefile(
            challenge_block("Euclid", "euclid")
            + challenge_block("Ghost", "ghost")
            + _lib_block("Ghost", 'srcDir = "ghost"\nglobs = ["Ghost.*"]\n')
        )
        self.assertNotIn(bad_src("GhostChallenge", "ghost/challenge"), self.findings())

    def test_default_targets_naming_challenge_fires(self) -> None:
        self.project("euclid")
        self.edit("lakefile.toml", '["Euclid"]', '["Euclid", "EuclidChallenge"]')
        self.assertEqual(
            self.findings(),
            ["lakefile.toml: defaultTargets names challenge library EuclidChallenge"],
        )

    def test_default_targets_need_not_list_challenge(self) -> None:
        self.project("euclid")
        self.assertNotIn("EuclidChallenge", "".join(self.findings()))

    def test_challenge_src_dir_is_not_a_kebab_project(self) -> None:
        self.project("euclid")
        self.assertFalse(any("srcDir" in f for f in self.findings()))

    def test_challenge_needs_no_module_directory(self) -> None:
        self.project("euclid")
        self.assertFalse(any("needs at least one module" in f for f in self.findings()))

    def test_challenge_file_is_inside_a_library(self) -> None:
        self.project("euclid")
        self.write("euclid/challenge/EuclidChallenge.lean")
        self.track("euclid/challenge/EuclidChallenge.lean")
        self.assertEqual(self.findings(), [])

    def test_challenge_file_is_token_scanned(self) -> None:
        self.project("euclid")
        self.write("euclid/challenge/EuclidChallenge.lean", "def x := native_decide\n")
        self.track("euclid/challenge/EuclidChallenge.lean")
        self.assertIn(
            "euclid/challenge/EuclidChallenge.lean:1: forbidden token native_decide",
            self.findings(),
        )

    def test_module_under_challenge_directory_is_an_orphan(self) -> None:
        self.project("euclid")
        rel = "euclid/challenge/EuclidChallenge/Dead.lean"
        self.write(rel)
        self.track(rel)
        self.assertEqual(
            self.findings(),
            [
                (
                    f"{rel}: .lean file outside every library; "
                    "it would never be compiled or checked"
                )
            ],
        )

    def test_project_named_with_challenge_suffix_gets_only_r18(self) -> None:
        self.project("x-challenge")
        self.assertEqual(
            self.findings(),
            [
                (
                    "lakefile.toml: library XChallenge (srcDir x-challenge): a "
                    "project library name may not end in Challenge"
                )
            ],
        )

    def test_misplaced_challenge_gets_the_src_dir_finding_and_is_listed(self) -> None:
        self.project("euclid")
        self.edit(
            "lakefile.toml",
            'srcDir = "euclid/challenge"',
            'srcDir = "euclid-challenge"',
        )
        self.assertEqual(
            self.findings(),
            [
                self.wrong(),
                (
                    "euclid/challenge/EuclidChallenge.lean: .lean file outside "
                    "every library; it would never be compiled or checked"
                ),
            ],
        )
        self.assertEqual(self.run_main("--list-libs"), (0, "Euclid\n", ""))
        self.assertEqual(
            self.run_main("--list-challenge-libs"), (0, "EuclidChallenge\n", "")
        )

    def test_project_x_and_project_x_challenge_gets_the_src_dir_finding(self) -> None:
        self.project("x")
        self.project("x-challenge")
        self.assertIn(self.wrong("X", "x"), self.findings())
        self.assertNotIn("may not end in Challenge", "".join(self.findings()))

    def test_library_named_exactly_challenge_is_a_project(self) -> None:
        self.project("challenge")
        self.assertEqual(self.findings(), [])
        self.assertEqual(
            self.run_main("--list-challenge-libs"), (0, "ChallengeChallenge\n", "")
        )

    def test_challenge_file_outside_challenge_dir_is_an_orphan(self) -> None:
        self.project("euclid")
        self.write("euclid/EuclidChallenge.lean")
        self.track("euclid/EuclidChallenge.lean")
        self.assertEqual(
            self.findings(),
            [
                (
                    "euclid/EuclidChallenge.lean: .lean file outside every library; "
                    "it would never be compiled or checked"
                )
            ],
        )

    def test_list_libs_omits_and_list_challenge_libs_prints(self) -> None:
        self.project("euclid")
        self.assertEqual(self.run_main("--list-libs"), (0, "Euclid\n", ""))
        self.assertEqual(
            self.run_main("--list-challenge-libs"), (0, "EuclidChallenge\n", "")
        )

    def test_src_dir_prints_the_project_library_src_dir(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        self.assertEqual(
            self.run_main("--src-dir", "FermatLittle"), (0, "fermat-little\n", "")
        )

    def test_src_dir_refuses_a_challenge_or_unknown_library(self) -> None:
        self.project("euclid")
        for lib in ("EuclidChallenge", "Nope", ""):
            code, out, err = self.run_main("--src-dir", lib)
            self.assertEqual((code, out), (2, ""), lib)
            self.assertIn(f"--src-dir {lib} is not a project library", err)

    def test_list_flags_are_mutually_exclusive(self) -> None:
        self.project("euclid")
        with self.assertRaises(SystemExit) as caught:
            self.run_main("--list-libs", "--list-challenge-libs")
        self.assertEqual(caught.exception.code, 2)


class ChallengeFileTests(StructureCase):
    """R3: the challenge file is tracked and imports only Init, Std, Lean, Mathlib."""

    REL = "euclid/challenge/EuclidChallenge.lean"

    def set_challenge(self, text: str) -> None:
        if not self.libs:
            self.project("euclid")
        self.write(self.REL, text)
        self.track(self.REL)

    def refused(self, module: str, line: int = 1) -> str:
        return (
            f"{self.REL}:{line}: challenge imports {module}; "
            "only Init, Std, Lean and Mathlib may be imported"
        )

    def test_untracked_challenge_file_is_missing(self) -> None:
        self.project("euclid")
        self.git("rm", "-q", "--cached", self.REL)
        self.assertEqual(self.findings(), [f"{self.REL}: missing"])

    def test_symlinked_challenge_file_is_refused(self) -> None:
        self.project("euclid")
        target = self.write("euclid/Other.lean", "import Mathlib\n")
        (self.root / self.REL).unlink()
        (self.root / self.REL).symlink_to(target)
        self.track(self.REL, "euclid/Other.lean")
        self.assertIn(
            f"{self.REL}: must be a regular file, not a symlink", self.findings()
        )

    def test_index_symlink_with_a_regular_worktree_file_is_refused(self) -> None:
        # A core.symlinks=false checkout: git records mode 120000, the file is regular.
        self.project("euclid")
        blob = self.git("hash-object", "-w", self.REL).decode().strip()
        self.git("update-index", "--cacheinfo", f"120000,{blob},{self.REL}")
        self.assertIn(
            f"{self.REL}: must be a regular file, not a symlink", self.findings()
        )

    def test_challenge_file_below_a_symlinked_directory_is_refused(self) -> None:
        self.project("euclid")
        self.git("rm", "-q", "-f", self.REL)
        real = self.write("euclid/real/EuclidChallenge.lean", "import Mathlib\n")
        (self.root / "euclid/challenge").symlink_to(real.parent)
        self.track("euclid/real/EuclidChallenge.lean", "euclid/challenge")
        self.assertIn(
            f"{self.REL}: must be a regular file, not a symlink", self.findings()
        )

    def test_absent_challenge_file_is_missing(self) -> None:
        self.project("euclid")
        self.git("rm", "-q", "-f", self.REL)
        self.assertEqual(self.findings(), [f"{self.REL}: missing"])

    def test_allowed_roots_pass(self) -> None:
        for module in (
            "Init",
            "Std.Data.HashMap",
            "Lean",
            "Lean.Elab",
            "Mathlib",
            "Mathlib.Data.Nat.Basic",
            "\u00abMathlib\u00bb.Data",
        ):
            with self.subTest(module=module):
                self.set_challenge(f"import {module}\n")
                self.assertEqual(self.findings(), [])

    def test_every_module_system_form_is_refused(self) -> None:
        for form in (
            "import Euclid.Basic",
            "public import Euclid.Basic",
            "meta import Euclid.Basic",
            "private import Euclid.Basic",
            "public meta import Euclid.Basic",
            "private meta import Euclid.Basic",
        ):
            with self.subTest(form=form):
                self.set_challenge(f"module\n{form}\n")
                self.assertEqual(self.findings(), [self.refused("Euclid.Basic", 2)])

    def test_guillemet_after_import_needs_no_space(self) -> None:
        for text, module, line in (
            ("import\u00abEuclid\u00bb\n", "\u00abEuclid\u00bb", 1),
            (
                "import Mathlib\nimport\u00abEuclid\u00bb.Basic\n",
                "\u00abEuclid\u00bb.Basic",
                2,
            ),
            (
                "module\npublic import\u00abEuclid\u00bb\n",
                "\u00abEuclid\u00bb",
                2,
            ),
            (
                "module\npublic meta import all\u00abEuclid\u00bb\n",
                "\u00abEuclid\u00bb",
                2,
            ),
            ("import all \u00abEuclid\u00bb\n", "\u00abEuclid\u00bb", 1),
        ):
            with self.subTest(text=text):
                self.set_challenge(text)
                self.assertEqual(self.findings(), [self.refused(module, line)])

    def test_guillemet_allowed_root_without_space_passes(self) -> None:
        self.set_challenge("import\u00abMathlib\u00bb.Data\n")
        self.assertEqual(self.findings(), [])

    def not_understood(self, line: int) -> str:
        return f"{self.REL}:{line}: challenge header line not understood"

    def test_module_name_ending_in_a_non_word_character_is_not_understood(self) -> None:
        self.set_challenge("import Mathlib\u2100\nimport Euclid\n")
        self.assertEqual(self.findings(), [self.not_understood(1)])

    def test_unparsed_import_after_good_ones_reports_its_line(self) -> None:
        self.set_challenge("import Mathlib\nimport Lean\nimport Euclid;\n")
        self.assertEqual(self.findings(), [self.not_understood(3)])

    def test_import_with_no_module_is_not_understood(self) -> None:
        self.set_challenge("import Mathlib\npublic meta import\n")
        self.assertEqual(self.findings(), [self.not_understood(2)])

    def test_declaration_starting_with_a_modifier_is_not_a_header_line(self) -> None:
        self.set_challenge("import Mathlib\nprivate theorem t : True := trivial\n")
        self.assertEqual(self.findings(), [])

    def test_identifier_starting_with_import_is_not_a_header_line(self) -> None:
        self.set_challenge("import Mathlib\nimportant\n")
        self.assertEqual(self.findings(), [])

    def test_crlf_line_endings_keep_the_line_number(self) -> None:
        self.set_challenge("import Mathlib\r\n/-! doc\r\n-/\r\nimport Euclid\r\n")
        self.assertEqual(self.findings(), [self.refused("Euclid", 4)])

    def test_prelude_header_is_skipped(self) -> None:
        self.set_challenge("prelude\nimport Euclid\n")
        self.assertEqual(self.findings(), [self.refused("Euclid", 2)])

    def test_prelude_alone_passes(self) -> None:
        self.set_challenge("prelude\nimport Init\n")
        self.assertEqual(self.findings(), [])

    def test_import_all_form_is_refused(self) -> None:
        self.set_challenge("import all Euclid\n")
        self.assertEqual(self.findings(), [self.refused("Euclid")])

    def test_public_meta_import_all_is_refused(self) -> None:
        self.set_challenge("module\npublic meta import all Euclid\n")
        self.assertEqual(self.findings(), [self.refused("Euclid", 2)])

    def test_look_alike_roots_are_refused(self) -> None:
        for module in ("Mathlibx", "Lake", "Batteries.Data", "Aesop", "Euclid"):
            with self.subTest(module=module):
                self.set_challenge(f"import {module}\n")
                self.assertEqual(self.findings(), [self.refused(module)])

    def test_guillemet_escaped_root_is_judged_without_guillemets(self) -> None:
        self.set_challenge("import \u00abEuclid\u00bb.Basic\n")
        self.assertEqual(self.findings(), [self.refused("\u00abEuclid\u00bb.Basic")])

    def test_each_refused_import_is_reported_with_its_line(self) -> None:
        self.set_challenge("import Mathlib\nimport Euclid\nimport Lake\n")
        self.assertEqual(
            self.findings(), [self.refused("Euclid", 2), self.refused("Lake", 3)]
        )

    def test_line_survives_a_multi_line_docstring_before_the_import(self) -> None:
        self.set_challenge("/-!\nA docstring\non three lines.\n-/\nimport Euclid\n")
        self.assertEqual(self.findings(), [self.refused("Euclid", 5)])

    def test_line_survives_nested_block_and_line_comments(self) -> None:
        self.set_challenge(
            "-- first\n/- a /- b\n-/ c\n-/ import Mathlib -- tail\n\nimport Euclid\n"
        )
        self.assertEqual(self.findings(), [self.refused("Euclid", 6)])

    def test_two_imports_on_one_line_share_it(self) -> None:
        self.set_challenge("import Mathlib\nimport Euclid import Lake\n")
        self.assertEqual(
            self.findings(), [self.refused("Euclid", 2), self.refused("Lake", 2)]
        )

    def test_import_after_the_header_is_not_read(self) -> None:
        self.set_challenge(
            "import Mathlib\ntheorem t : True := trivial\nimport Euclid\n"
        )
        self.assertEqual(self.findings(), [])

    def test_token_rule_still_applies(self) -> None:
        self.set_challenge("import Mathlib\ndef x := native_decide\n")
        self.assertEqual(
            self.findings(), [f"{self.REL}:2: forbidden token native_decide"]
        )

    def test_invalid_utf8_challenge_is_reported(self) -> None:
        self.project("euclid")
        (self.root / self.REL).write_bytes(b"import \xff\n")
        self.assertTrue(
            any(f.startswith(f"{self.REL}: cannot") for f in self.findings())
        )


class ChallengePreflightTests(StructureCase):
    """`--challenge-preflight <Lib>`: the stage-1 findings except the README, CLAUDE.md
    and workflow rules, with R3, R4 and R7 for that project only (R8)."""

    def test_clean_project_prints_nothing(self) -> None:
        self.project("euclid")
        self.assertEqual(self.run_main("--challenge-preflight", "Euclid"), (0, "", ""))

    def test_comparator_finding_is_printed_and_fails(self) -> None:
        self.project("euclid")
        self.write(
            "euclid/comparator.json",
            good_comparator("Euclid", challenge_module="Euclid"),
        )
        self.assertEqual(
            self.run_main("--challenge-preflight", "Euclid"),
            (
                1,
                'euclid/comparator.json: challenge_module must be "EuclidChallenge"\n',
                "",
            ),
        )

    def test_challenge_import_finding_is_printed(self) -> None:
        self.project("euclid")
        self.write("euclid/challenge/EuclidChallenge.lean", "import Euclid.Basic\n")
        code, out, _ = self.run_main("--challenge-preflight", "Euclid")
        self.assertEqual(code, 1)
        self.assertEqual(
            out,
            "euclid/challenge/EuclidChallenge.lean:1: challenge imports Euclid.Basic; "
            "only Init, Std, Lean and Mathlib may be imported\n",
        )

    def test_missing_challenge_file_is_printed(self) -> None:
        self.project("euclid")
        self.git("rm", "-q", "--cached", "euclid/challenge/EuclidChallenge.lean")
        self.assertEqual(
            self.run_main("--challenge-preflight", "Euclid"),
            (1, "euclid/challenge/EuclidChallenge.lean: missing\n", ""),
        )

    def test_challenge_library_key_is_a_finding(self) -> None:
        self.project("euclid")
        self.edit(
            "lakefile.toml",
            'name = "EuclidChallenge"\n',
            'name = "EuclidChallenge"\nroots = ["EuclidChallenge", "Evil"]\n',
        )
        self.assertEqual(
            self.run_main("--challenge-preflight", "Euclid"),
            (
                1,
                "lakefile.toml: library EuclidChallenge key roots is not allowed\n",
                "",
            ),
        )

    def test_challenge_library_globs_is_the_r1_finding(self) -> None:
        self.project("euclid")
        self.edit(
            "lakefile.toml",
            'name = "EuclidChallenge"\n',
            'name = "EuclidChallenge"\nglobs = ["EuclidChallenge.*"]\n',
        )
        code, out, _ = self.run_main("--challenge-preflight", "Euclid")
        self.assertEqual(code, 1)
        self.assertIn(
            "lakefile.toml: challenge library EuclidChallenge must declare srcDir",
            out,
        )

    def test_package_level_key_and_unpinned_require_are_findings(self) -> None:
        self.project("euclid")
        self.edit(
            "lakefile.toml", 'name = "Fixture"\n', 'name = "Fixture"\nsrcDir = "x"\n'
        )
        self.assertIn(
            "lakefile.toml: key srcDir is not allowed\n",
            self.run_main("--challenge-preflight", "Euclid")[1],
        )

    def test_readme_and_workflow_rules_are_left_out(self) -> None:
        self.project("euclid")
        for rel in (
            "euclid/README.md",
            "euclid/CLAUDE.md",
            ".github/workflows/euclid.yml",
        ):
            (self.root / rel).unlink()
        self.assertEqual(self.run_main("--challenge-preflight", "Euclid"), (0, "", ""))

    def test_core_only_project_has_no_pin_finding(self) -> None:
        self.project("euclid")
        self.write(
            "lake-manifest.json",
            '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "x", "lakeDir": ".lake", "fixedToolchain": false}',
        )
        self.edit("lakefile.toml", MATHLIB_REQUIRE, "")
        self.assertEqual(self.run_main("--challenge-preflight", "Euclid"), (0, "", ""))

    def test_core_only_exemption_needs_both_no_require_and_no_packages(self) -> None:
        self.project("euclid")
        self.edit("lakefile.toml", MATHLIB_REQUIRE, "")
        code, out, _ = self.run_main("--challenge-preflight", "Euclid")
        self.assertEqual(code, 1)
        self.assertIn(
            "lakefile.toml: only the pinned mathlib requirement is allowed", out
        )

    def test_core_only_exemption_needs_no_require_even_with_no_packages(self) -> None:
        self.project("euclid")
        self.write(
            "lake-manifest.json",
            '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "x", "lakeDir": ".lake", "fixedToolchain": false}',
        )
        self.edit(
            "lakefile.toml",
            MATHLIB_REQUIRE,
            '\n[[require]]\nname = "evil"\nscope = "someone"\nrev = "0000000"\n',
        )
        code, out, _ = self.run_main("--challenge-preflight", "Euclid")
        self.assertEqual(code, 1)
        self.assertIn(
            "lakefile.toml: only the pinned mathlib requirement is allowed", out
        )

    def test_other_projects_findings_are_not_printed(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        self.write("fermat-little/comparator.json", "{")
        self.assertEqual(self.run_main("--challenge-preflight", "Euclid"), (0, "", ""))
        code, out, _ = self.run_main("--challenge-preflight", "FermatLittle")
        self.assertEqual(code, 1)
        self.assertTrue(
            out.startswith("fermat-little/comparator.json: is not valid JSON"), out
        )

    def test_unknown_or_challenge_library_is_a_usage_error(self) -> None:
        self.project("euclid")
        for lib in ("Nope", "EuclidChallenge"):
            code, out, err = self.run_main("--challenge-preflight", lib)
            self.assertEqual((code, out), (2, ""), lib)
            self.assertIn(lib, err)


class ComparatorJsonTests(StructureCase):
    """R4: `<project>/comparator.json` has exactly the reviewed shape."""

    REL = "euclid/comparator.json"

    def put(self, text: str) -> None:
        if not self.libs:
            self.project("euclid")
        self.write(self.REL, text)

    def put_changed(self, **changes: Any) -> None:
        self.put(good_comparator("Euclid", **changes))

    def reasons(self) -> list[str]:
        return [f for f in self.findings() if f.startswith(self.REL)]

    def test_exact_shape_passes(self) -> None:
        self.put_changed()
        self.assertEqual(self.findings(), [])

    def test_missing_file(self) -> None:
        self.project("euclid")
        (self.root / self.REL).unlink()
        self.assertEqual(self.findings(), [f"{self.REL}: missing"])

    def test_not_json(self) -> None:
        self.put("{")
        (finding,) = self.reasons()
        self.assertTrue(finding.startswith(f"{self.REL}: is not valid JSON"), finding)

    def test_not_an_object(self) -> None:
        self.put("[]")
        self.assertEqual(self.reasons(), [f"{self.REL}: is not a JSON object"])

    def test_deep_nesting_is_invalid_json_not_a_traceback(self) -> None:
        self.put("[" * 100000)
        (finding,) = self.reasons()
        self.assertTrue(finding.startswith(f"{self.REL}: is not valid JSON"), finding)

    def test_symlinked_file_is_refused(self) -> None:
        self.project("euclid")
        target = self.write("euclid/other.json", good_comparator("Euclid"))
        (self.root / self.REL).unlink()
        (self.root / self.REL).symlink_to(target)
        self.track(self.REL, "euclid/other.json")
        self.assertEqual(
            self.reasons(), [f"{self.REL}: must be a regular file, not a symlink"]
        )

    def test_wrong_challenge_module(self) -> None:
        self.put_changed(challenge_module="Euclid")
        self.assertEqual(
            self.reasons(),
            [f'{self.REL}: challenge_module must be "EuclidChallenge"'],
        )

    def test_wrong_solution_module(self) -> None:
        self.put_changed(solution_module="EuclidChallenge")
        self.assertEqual(
            self.reasons(), [f'{self.REL}: solution_module must be "Euclid"']
        )

    def test_theorem_names_need_a_non_empty_list(self) -> None:
        want = f"{self.REL}: theorem_names must be a non-empty list of distinct strings"
        for value in ([], "Euclid.headline", ["a", 1], ["a", "a"], None):
            with self.subTest(value=value):
                self.put_changed(theorem_names=value)
                self.assertEqual(self.reasons(), [want])

    def test_distinct_theorem_names_pass(self) -> None:
        self.put_changed(theorem_names=["a", "b"])
        self.assertEqual(self.findings(), [])

    def test_definition_names_must_be_empty(self) -> None:
        want = f"{self.REL}: definition_names must be exactly []"
        for value in (["x"], None, "", {}):
            with self.subTest(value=value):
                self.put_changed(definition_names=value)
                self.assertEqual(self.reasons(), [want])

    def test_permitted_axioms_exact_and_ordered(self) -> None:
        want = (
            f"{self.REL}: permitted_axioms must be exactly "
            '["propext", "Quot.sound", "Classical.choice"]'
        )
        for value in (
            ["Classical.choice", "propext", "Quot.sound"],
            ["propext", "Quot.sound"],
            ["propext", "Quot.sound", "Classical.choice", "Foo"],
            [],
            None,
        ):
            with self.subTest(value=value):
                self.put_changed(permitted_axioms=value)
                self.assertEqual(self.reasons(), [want])

    def test_duplicate_key_is_refused(self) -> None:
        text = good_comparator("Euclid").replace(
            '"definition_names": []',
            '"definition_names": ["x"],\n  "definition_names": []',
        )
        self.assertIn('"x"', text)
        self.put(text)
        self.assertEqual(
            self.reasons(), [f"{self.REL}: duplicate key definition_names"]
        )

    def test_extra_key_is_refused(self) -> None:
        self.put_changed(external_kernels=[])
        self.assertEqual(
            self.reasons(), [f"{self.REL}: key external_kernels is not allowed"]
        )

    def test_missing_key_is_refused_by_name(self) -> None:
        data = json.loads(good_comparator("Euclid"))
        del data["definition_names"]
        self.put(json.dumps(data))
        self.assertEqual(
            self.reasons(), [f"{self.REL}: definition_names must be exactly []"]
        )

    def test_every_wrong_key_is_reported(self) -> None:
        self.put_changed(challenge_module="X", solution_module="Y", extra=1)
        self.assertEqual(len(self.reasons()), 3)

    def test_each_project_is_judged_by_its_own_library(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        self.write("fermat-little/comparator.json", good_comparator("Euclid"))
        self.assertEqual(
            self.reasons_for("fermat-little"),
            [
                (
                    "fermat-little/comparator.json: challenge_module must be "
                    '"FermatLittleChallenge"'
                ),
                'fermat-little/comparator.json: solution_module must be "FermatLittle"',
            ],
        )
        self.assertEqual(self.reasons_for("euclid"), [])

    def reasons_for(self, project: str) -> list[str]:
        return [
            f for f in self.findings() if f.startswith(f"{project}/comparator.json")
        ]

    def test_main_stage_1_exits_1_on_a_bad_comparator(self) -> None:
        self.put_changed(definition_names=["x"])
        code, out, _ = self.run_main("--stage", "1")
        self.assertEqual(code, 1)
        self.assertIn(self.REL, out)


class ForbiddenJsonTests(StructureCase):
    """R4: `<project>/forbidden.json` is `{"forbidden": {<constant>: <module>, ...}}`."""

    REL = "euclid/forbidden.json"

    def put(self, text: str) -> None:
        if not self.libs:
            self.project("euclid")
        self.write(self.REL, text)

    def reasons(self) -> list[str]:
        return [f for f in self.findings() if f.startswith(self.REL)]

    def test_empty_table_passes(self) -> None:
        self.put('{"forbidden": {}}')
        self.assertEqual(self.findings(), [])

    def test_populated_table_passes(self) -> None:
        self.put('{"forbidden": {"Nat.foo": "Mathlib.Data.Nat.Foo"}}')
        self.assertEqual(self.findings(), [])

    def test_missing_file(self) -> None:
        self.project("euclid")
        (self.root / self.REL).unlink()
        self.assertEqual(self.findings(), [f"{self.REL}: missing"])

    def test_not_json(self) -> None:
        self.put("{")
        (finding,) = self.reasons()
        self.assertTrue(finding.startswith(f"{self.REL}: is not valid JSON"), finding)

    def test_not_an_object(self) -> None:
        for text in ("[]", '"forbidden"', "null"):
            with self.subTest(text=text):
                self.put(text)
                self.assertEqual(self.reasons(), [f"{self.REL}: is not a JSON object"])

    def test_missing_key(self) -> None:
        self.put("{}")
        self.assertEqual(self.reasons(), [f"{self.REL}: key forbidden is missing"])

    def test_extra_key(self) -> None:
        self.put('{"forbidden": {}, "extra": 1}')
        self.assertEqual(self.reasons(), [f"{self.REL}: key extra is not allowed"])

    def test_wrong_key_is_both_missing_and_not_allowed(self) -> None:
        self.put('{"forbiden": {}}')
        self.assertEqual(
            self.reasons(),
            [
                f"{self.REL}: key forbidden is missing",
                f"{self.REL}: key forbiden is not allowed",
            ],
        )

    def test_value_must_be_an_object(self) -> None:
        want = f"{self.REL}: forbidden must be an object mapping names to modules"
        for value in ("[]", '"x"', "null", "1", '[["a", "b"]]'):
            with self.subTest(value=value):
                self.put(f'{{"forbidden": {value}}}')
                self.assertEqual(self.reasons(), [want])

    def test_module_must_be_a_string(self) -> None:
        for value in ("1", "null", "[]", '{"a": "b"}', "true"):
            with self.subTest(value=value):
                self.put(f'{{"forbidden": {{"Nat.foo": {value}}}}}')
                self.assertEqual(
                    self.reasons(),
                    [f'{self.REL}: forbidden entry "Nat.foo": module must be a string'],
                )

    def test_each_bad_entry_is_reported(self) -> None:
        self.put('{"forbidden": {"a": 1, "b": "ok", "c": null}}')
        self.assertEqual(len(self.reasons()), 2)

    BAD_NAMES = ("", " ", "a b", "M\nN", "\ud800", "a.", ".a", "a..b", "1a", "a-b")

    def test_name_must_be_a_lean_name(self) -> None:
        for bad in self.BAD_NAMES:
            with self.subTest(side="key", bad=bad):
                self.put(json.dumps({"forbidden": {bad: "M"}}))
                self.assertEqual(
                    self.reasons(),
                    [
                        (
                            f"{self.REL}: forbidden entry {json.dumps(bad)}: "
                            "name is not an ASCII Lean name"
                        )
                    ],
                )

    def test_module_must_be_a_lean_name(self) -> None:
        for bad in self.BAD_NAMES:
            with self.subTest(side="value", bad=bad):
                self.put(json.dumps({"forbidden": {"a": bad}}))
                self.assertEqual(
                    self.reasons(),
                    [
                        (
                            f'{self.REL}: forbidden entry "a": '
                            f"module {json.dumps(bad)} is not an ASCII Lean name"
                        )
                    ],
                )

    def test_real_names_are_admitted(self) -> None:
        table = {
            "Nat.exists_infinite_primes": "Mathlib.Data.Nat.Prime.Infinite",
            "Nat.add_comm": "Init.Data.Nat.Basic",
            "Nat.exists_prime_lt_and_le_two_mul": "Mathlib.NumberTheory.Bertrand",
            "Nat.foo'": "_Root.X1",
        }
        self.put(json.dumps({"forbidden": table}))
        self.assertEqual(self.findings(), [])

    def test_entries_listing_prints_each_pair(self) -> None:
        self.put('{"forbidden": {"Nat.a": "M.N", "Nat.b": "M.O"}}')
        code, out, _ = self.run_main("--forbidden-entries", "Euclid")
        self.assertEqual((code, out), (0, "Nat.a M.N\nNat.b M.O\n"))

    def test_entries_listing_of_an_empty_table_prints_nothing(self) -> None:
        self.put('{"forbidden": {}}')
        self.assertEqual(self.run_main("--forbidden-entries", "Euclid")[:2], (0, ""))

    def test_entries_listing_of_a_missing_file_is_empty_success(self) -> None:
        self.project("euclid")
        (self.root / self.REL).unlink()
        self.assertEqual(self.run_main("--forbidden-entries", "Euclid")[:2], (0, ""))

    def test_entries_listing_refuses_a_dangling_symlink(self) -> None:
        # `lexists`, not `exists`: a dangling link must reach the symlink finding, never
        # read as a missing (empty) file, or check-proofs --no-stage1 would fail open.
        self.project("euclid")
        (self.root / self.REL).unlink()
        (self.root / self.REL).symlink_to(self.root / "nowhere.json")
        code, out, _ = self.run_main("--forbidden-entries", "Euclid")
        self.assertEqual(code, 1)
        self.assertIn("must be a regular file, not a symlink", out)

    def test_entries_listing_fails_naming_the_file_on_a_finding(self) -> None:
        self.put('{"forbidden": {"a b": "M"}}')
        code, out, _ = self.run_main("--forbidden-entries", "Euclid")
        self.assertEqual(code, 1)
        self.assertIn(self.REL, out)
        self.assertNotIn("a b M", out)

    def test_entries_listing_refuses_an_unknown_library(self) -> None:
        self.project("euclid")
        code, _, err = self.run_main("--forbidden-entries", "Nope")
        self.assertEqual(code, 2)
        self.assertIn("Nope", err)

    def test_deep_nesting_is_invalid_json_not_a_traceback(self) -> None:
        self.put("[" * 100000)
        (finding,) = self.reasons()
        self.assertTrue(finding.startswith(f"{self.REL}: is not valid JSON"), finding)

    def test_symlinked_file_is_refused(self) -> None:
        self.project("euclid")
        target = self.write("euclid/other.json", GOOD_FORBIDDEN)
        (self.root / self.REL).unlink()
        (self.root / self.REL).symlink_to(target)
        self.track(self.REL, "euclid/other.json")
        self.assertEqual(
            self.reasons(), [f"{self.REL}: must be a regular file, not a symlink"]
        )

    def test_duplicate_key_is_refused(self) -> None:
        self.put('{"forbidden": {"a": "M"}, "forbidden": {}}')
        self.assertEqual(self.reasons(), [f"{self.REL}: duplicate key forbidden"])

    def test_each_project_has_its_own_file(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        (self.root / "fermat-little/forbidden.json").unlink()
        self.assertEqual(self.findings(), ["fermat-little/forbidden.json: missing"])

    def test_main_stage_1_exits_1_on_a_bad_file(self) -> None:
        self.put("[]")
        code, out, _ = self.run_main("--stage", "1")
        self.assertEqual(code, 1)
        self.assertIn(self.REL, out)

    def test_fixture_projects_carry_a_valid_file(self) -> None:
        for name in ("fidelity-probes", "integrity-probes"):
            with self.subTest(fixture=name):
                text = (
                    REPO_ROOT / "tests" / "fixtures" / name / "probe" / "forbidden.json"
                ).read_text(encoding="utf-8")
                self.put(text)
                self.assertEqual(self.findings(), [])


class KnownBadFileTests(StructureCase):
    """`audits/known-bad.json` against the `known-bad-*` families."""

    FILE = "audits/known-bad.json"
    GOOD = (
        '{"version": 1, "specimens": {"fake": {"cheat": "x", "expected": {"C7": "y"}}}}'
    )

    def file_findings(self, text: str | None, family: str | None) -> list[str]:
        self.lakefile()
        if text is not None:
            self.write(self.FILE, text)
        if family is not None:
            self.write(f"audits/{family}/audit.json", "{}")
        return [f for f in self.findings() if self.FILE in f]

    def test_a_matching_file_is_accepted(self) -> None:
        self.assertEqual(self.file_findings(self.GOOD, "known-bad-fake"), [])

    def test_no_specimen_needs_no_file(self) -> None:
        self.assertEqual(self.file_findings(None, "beal-385"), [])

    def test_a_specimen_without_the_file(self) -> None:
        (found,) = self.file_findings(None, "known-bad-fake")
        self.assertIn(f"{self.FILE}: cannot be read", found)

    def test_a_file_without_its_specimen(self) -> None:
        self.assertEqual(
            self.file_findings(self.GOOD, None),
            [f"{self.FILE}: fake has no audits/known-bad-fake/"],
        )

    def test_a_duplicate_key_is_refused(self) -> None:
        text = self.GOOD.replace('"version": 1', '"version": 1, "version": 1')
        (found,) = self.file_findings(text, "known-bad-fake")
        self.assertIn("a duplicate key", found)

    def test_a_link_is_refused(self) -> None:
        self.write("elsewhere.json", self.GOOD)
        self.write("audits/known-bad-fake/audit.json", "{}")
        (self.root / self.FILE).symlink_to(self.root / "elsewhere.json")
        found = self.file_findings(None, None)
        self.assertIn(f"{self.FILE} is a symlink", found)


class AuditListTests(StructureCase):
    """The reviewed lists of the away audit results (R26), accepted by name."""

    VOIDS = "audits/void-results.json"
    REASONS = "audits/rejudge-reasons.json"

    def list_findings(self, rel: str, text: str) -> list[str]:
        self.lakefile()
        self.write(rel, text)
        return [f for f in self.findings() if rel in f]

    def doc(self, rel: str, *entries: object, **extra: object) -> str:
        key = "voids" if rel == self.VOIDS else "reasons"
        return json.dumps({"version": 1, key: list(entries), **extra})

    def test_well_formed_lists_are_accepted(self) -> None:
        result = "20261227T000000Z-Fib.Basic"
        blob = {"runner_blob": "a" * 40, "reason": "r", "clears_fail": True}
        named = {"result": result, "family": "fib", "reason": "r"}
        approval = {**named, "judgment": 1, "to": "pass"}
        for rel, entry in (
            (self.VOIDS, named),
            (self.VOIDS, blob),
            (self.REASONS, approval),
            (self.REASONS, {**approval, "judgment": 12, "to": "error"}),
        ):
            with self.subTest(entry=entry):
                self.assertEqual(self.list_findings(rel, self.doc(rel, entry)), [])
        self.assertEqual(self.list_findings(self.VOIDS, self.doc(self.VOIDS)), [])

    def test_an_unknown_key_or_a_wrong_shape_is_refused(self) -> None:
        result = "20261227T000000Z-Fib.Basic"
        void = {"result": result, "family": "fib", "reason": "r"}
        reason = {**void, "judgment": 1, "to": "pass"}
        unnamed = {k: v for k, v in void.items() if k != "family"}
        blob = {"runner_blob": "a" * 40, "reason": "r"}
        cases = [
            (self.VOIDS, self.doc(self.VOIDS, {**blob, "runner_blob": "a" * 39})),
            (self.VOIDS, self.doc(self.VOIDS, {**blob, "runner_blob": "a" * 41})),
            (self.VOIDS, self.doc(self.VOIDS, {**blob, "runner_blob": "g" * 40})),
            (self.VOIDS, self.doc(self.VOIDS, {**blob, "runner_blob": "HEAD"})),
            (self.VOIDS, self.doc(self.VOIDS, {**void, "result": "Fib.Basic"})),
            (self.REASONS, self.doc(self.REASONS, {**reason, "result": "Fib.Basic"})),
            (self.VOIDS, self.doc(self.VOIDS, {**void, "result": f"{result}/x"})),
            (self.REASONS, self.doc(self.REASONS, {**reason, "result": f"{result} "})),
            (self.VOIDS, self.doc(self.VOIDS, unnamed)),
            (self.VOIDS, self.doc(self.VOIDS, {**blob, "family": "fib"})),
            (self.VOIDS, self.doc(self.VOIDS, {**void, "family": ""})),
            (self.REASONS, self.doc(self.REASONS, {**reason, "judgment": 0})),
            (self.REASONS, self.doc(self.REASONS, {**reason, "judgment": True})),
            (self.REASONS, self.doc(self.REASONS, {**reason, "judgment": "1"})),
            (self.REASONS, self.doc(self.REASONS, {**reason, "to": "fail"})),
            (self.VOIDS, '{"version": 1, "version": 1, "voids": []}'),
            (self.VOIDS, '{"version": NaN, "voids": []}'),
            (self.VOIDS, self.doc(self.VOIDS, note=1)),
            (self.VOIDS, self.doc(self.VOIDS, {**void, "note": 1})),
            (self.VOIDS, self.doc(self.VOIDS, {**void, "runner_blob": "a" * 40})),
            (self.VOIDS, self.doc(self.VOIDS, {**void, "clears_fail": "yes"})),
            (self.VOIDS, self.doc(self.VOIDS, {**void, "reason": " "})),
            (self.VOIDS, self.doc(self.VOIDS, {"reason": "r"})),
            (self.VOIDS, self.doc(self.VOIDS, {**void, "result": "x"})),
            (self.VOIDS, '{"version": true, "voids": []}'),
            (self.VOIDS, "["),
            (self.REASONS, self.doc(self.REASONS, {**reason, "clears_fail": True})),
            (self.REASONS, self.doc(self.REASONS, void)),
            (self.REASONS, self.doc(self.REASONS, "text")),
        ]
        for rel, text in cases:
            with self.subTest(text=text):
                self.assertEqual(len(self.list_findings(rel, text)), 1)

    def test_a_list_that_is_a_symlink_is_refused(self) -> None:
        for rel in (self.VOIDS, self.REASONS):
            with self.subTest(rel=rel):
                self.lakefile()
                self.write("elsewhere.json", self.doc(rel))
                link = self.root / rel
                link.parent.mkdir(parents=True, exist_ok=True)
                link.symlink_to(self.root / "elsewhere.json")
                self.assertIn(f"{rel} is a symlink", self.findings())


class LakefileKeyTests(StructureCase):
    """R5: the lakefile's keys are an allow-list."""

    def test_top_level_src_dir_is_refused(self) -> None:
        self.project("euclid")
        self.edit(
            "lakefile.toml", 'name = "Fixture"\n', 'name = "Fixture"\nsrcDir = "x"\n'
        )
        self.assertEqual(self.findings(), ["lakefile.toml: key srcDir is not allowed"])

    def test_every_other_top_level_key_is_refused(self) -> None:
        for key in ("packagesDir", "buildDir", "version", "moreServerArgs", "roots"):
            with self.subTest(key=key):
                self.project("euclid")
                self.edit(
                    "lakefile.toml",
                    'name = "Fixture"\n',
                    f'name = "Fixture"\n{key} = "x"\n',
                )
                self.assertEqual(
                    self.findings(), [f"lakefile.toml: key {key} is not allowed"]
                )
                self.setUp()

    def test_library_roots_key_is_refused(self) -> None:
        self.project("euclid")
        self.edit(
            "lakefile.toml",
            'name = "Euclid"\n',
            'name = "Euclid"\nroots = ["Euclid"]\n',
        )
        self.assertEqual(
            self.findings(), ["lakefile.toml: library Euclid key roots is not allowed"]
        )

    def test_challenge_library_extra_key_is_refused(self) -> None:
        self.project("euclid")
        self.edit(
            "lakefile.toml",
            'name = "EuclidChallenge"\n',
            'name = "EuclidChallenge"\nprecompileModules = true\n',
        )
        self.assertEqual(
            self.findings(),
            [
                "lakefile.toml: library EuclidChallenge key precompileModules is not allowed"
            ],
        )

    def test_allowed_library_keys_pass(self) -> None:
        self.project("euclid")
        self.edit(
            "lakefile.toml",
            'name = "Euclid"\n',
            'name = "Euclid"\nleanOptions = {autoImplicit = false}\n',
        )
        self.assertEqual(self.findings(), [])

    def test_allowed_top_level_keys_pass(self) -> None:
        self.project("euclid")
        self.edit(
            "lakefile.toml",
            'name = "Fixture"\n',
            'name = "Fixture"\nleanOptions = {autoImplicit = false}\n',
        )
        self.assertEqual(self.findings(), [])

    def test_real_lakefile_passes(self) -> None:
        self.assertEqual(cpr._lakefile_key_findings(REPO_ROOT), [])

    def test_fixture_lakefiles_pass(self) -> None:
        for name in ("integrity-probes", "lean-probe"):
            with self.subTest(fixture=name):
                self.write(
                    "lakefile.toml",
                    (
                        REPO_ROOT / "tests" / "fixtures" / name / "lakefile.toml"
                    ).read_text(encoding="utf-8"),
                )
                self.assertEqual(cpr._lakefile_key_findings(self.root), [])

    def test_absent_lakefile_has_no_findings(self) -> None:
        self.assertEqual(cpr._lakefile_key_findings(self.root), [])


class MisplacedChallengeTests(StructureCase):
    def test_misplaced_challenge_with_root_file_gets_only_the_src_dir_finding(
        self,
    ) -> None:
        self.project("euclid")
        self.edit(
            "lakefile.toml",
            'srcDir = "euclid/challenge"',
            'srcDir = "euclid-challenge"',
        )
        self.git("rm", "-q", "-f", "euclid/challenge/EuclidChallenge.lean")
        self.write("euclid-challenge/EuclidChallenge.lean")
        self.track("euclid-challenge/EuclidChallenge.lean")
        self.assertEqual(
            self.findings(),
            [
                (
                    "lakefile.toml: challenge library EuclidChallenge must declare "
                    'srcDir = "euclid/challenge" and no globs'
                )
            ],
        )


class ReservedNameTests(StructureCase):
    def reserved(self, lib: str) -> str:
        return f"lakefile.toml: library name {lib} is reserved"

    def test_ordinary_name_passes(self) -> None:
        self.project("euclid")
        self.assertNotIn(self.reserved("Euclid"), self.findings())

    def test_each_reserved_name_is_refused(self) -> None:
        for lib in ("Init", "Std", "Lean", "Lake", "Mathlib"):
            with self.subTest(lib=lib):
                self.lakefile(libs=_lib_block(lib, f'globs = ["{lib}.*"]\n'))
                self.assertIn(self.reserved(lib), self.findings())


class GlobsTests(StructureCase):
    def wrong(self, lib: str = "Euclid") -> str:
        return f'lakefile.toml: library {lib} must declare globs = ["{lib}.*"]'

    def test_exact_glob_passes(self) -> None:
        self.project("euclid")
        self.assertNotIn(self.wrong(), self.findings())

    def test_absent_globs_fail(self) -> None:
        self.lakefile(libs=_lib_block("Euclid", 'srcDir = "euclid"\n'))
        self.assertIn(self.wrong(), self.findings())

    def test_plus_glob_fails(self) -> None:
        self.lakefile(
            libs=_lib_block("Euclid", 'srcDir = "euclid"\nglobs = ["Euclid.+"]\n')
        )
        self.assertIn(self.wrong(), self.findings())

    def test_extra_glob_fails(self) -> None:
        self.lakefile(
            libs=_lib_block(
                "Euclid", 'srcDir = "euclid"\nglobs = ["Euclid.*", "Other.*"]\n'
            )
        )
        self.assertIn(self.wrong(), self.findings())

    def test_non_list_glob_fails(self) -> None:
        self.lakefile(
            libs=_lib_block("Euclid", 'srcDir = "euclid"\nglobs = "Euclid.*"\n')
        )
        self.assertIn(self.wrong(), self.findings())


class ModuleDirectoryTests(StructureCase):
    """`globs = ["<Lib>.*"]` makes Lake fail on a missing `<srcDir>/<Lib>/`, and git
    cannot track an empty directory, so a tracked module must live there."""

    NEEDS = (
        "lakefile.toml: library Euclid needs at least one module under euclid/Euclid/; "
        'globs = ["Euclid.*"] requires the directory'
    )

    def single_file_library(self) -> None:
        self.project("euclid")
        self.git("rm", "-q", "--cached", "euclid/Euclid/Basic.lean")
        (self.root / "euclid/Euclid/Basic.lean").unlink()
        (self.root / "euclid/Euclid").rmdir()

    def test_library_with_only_its_root_file_fails(self) -> None:
        self.single_file_library()
        self.write("euclid/Euclid.lean")
        self.track("euclid/Euclid.lean")
        self.assertEqual(self.findings(), [self.NEEDS])

    def test_tracked_module_passes(self) -> None:
        self.project("euclid")
        self.write("euclid/Euclid/A.lean")
        self.track("euclid/Euclid/A.lean")
        self.assertEqual(self.findings(), [])

    def test_untracked_module_does_not_count(self) -> None:
        self.single_file_library()
        self.write("euclid/Euclid/A.lean")
        self.assertEqual(self.findings(), [self.NEEDS])

    def test_module_under_a_sibling_directory_does_not_count(self) -> None:
        self.single_file_library()
        self.write("euclid/EuclidX/A.lean")
        self.track("euclid/EuclidX/A.lean")
        self.assertIn(self.NEEDS, self.findings())

    def test_non_lean_file_does_not_count(self) -> None:
        self.single_file_library()
        self.write("euclid/Euclid/notes.txt")
        self.track("euclid/Euclid/notes.txt")
        self.assertEqual(self.findings(), [self.NEEDS])


class PlainIdentifierTests(StructureCase):
    """Lake derives a module name from the path; a component that is not a plain
    Lean identifier (a newline, `-`, a space, a leading digit) can hide a module from
    any listing that splits on it."""

    def message(self, rel: str) -> str:
        return f"{rel!r}: path component is not a plain Lean identifier"

    def tracked_module(self, rel: str) -> list[str]:
        self.project("euclid")
        self.write(rel)
        self.track(rel)
        return self.findings()

    def test_plain_nested_path_passes(self) -> None:
        self.assertEqual(self.tracked_module("euclid/Euclid/Foo/Bar_baz/Qux.lean"), [])

    def test_underscore_and_digits_pass(self) -> None:
        self.assertEqual(self.tracked_module("euclid/Euclid/_A1/b2_.lean"), [])

    def test_bad_components_fail(self) -> None:
        for rel in (
            "euclid/Euclid/Bad\nDir/Mod.lean",
            "euclid/Euclid/Mod\nName.lean",
            "euclid/Euclid/Bad-Dir/Mod.lean",
            "euclid/Euclid/Mod-Name.lean",
            "euclid/Euclid/Bad Dir/Mod.lean",
            "euclid/Euclid/Mod Name.lean",
            "euclid/Euclid/1Dir/Mod.lean",
            "euclid/Euclid/3Mod.lean",
            "euclid/Euclid/Dir/.lean",
            "euclid/Euclid/Dir.d/Mod.lean",
            "euclid/Euclid/\u00e9/Mod.lean",
        ):
            with self.subTest(rel=rel):
                self.assertIn(self.message(rel), self.tracked_module(rel))
                self.git("rm", "-q", "--cached", "--", rel)

    def test_newline_is_visible_in_the_finding(self) -> None:
        (finding,) = [
            f for f in self.tracked_module("euclid/Euclid/A\nB/Mod.lean") if "A" in f
        ]
        self.assertNotIn("\n", finding)

    def test_root_file_of_the_library_is_checked(self) -> None:
        self.project("euclid")
        self.write("euclid/Euclid.lean")
        self.track("euclid/Euclid.lean")
        self.assertEqual(self.findings(), [])

    def test_project_files_outside_the_library_are_not_checked(self) -> None:
        # README.md and CLAUDE.md live in the srcDir but are not under <Lib>.
        self.assertEqual(self.tracked_module("euclid/notes-1/x.txt"), [])

    def test_non_lean_file_under_the_library_is_not_checked(self) -> None:
        self.assertEqual(self.tracked_module("euclid/Euclid/data-1.txt"), [])

    def test_one_finding_per_path(self) -> None:
        rel = "euclid/Euclid/Bad-Dir/Bad-Mod.lean"
        found = self.tracked_module(rel)
        self.assertEqual(found.count(self.message(rel)), 1)


class OrphanTests(StructureCase):
    def orphan(self, rel: str) -> str:
        return f"{rel}: .lean file outside every library; it would never be compiled or checked"

    def test_library_files_pass(self) -> None:
        self.project("euclid")
        self.write("euclid/Euclid/Sub.lean")
        self.track("euclid/Euclid.lean", "euclid/Euclid/Sub.lean")
        self.assertEqual(self.findings(), [])

    def test_orphan_at_root_fails(self) -> None:
        self.project("euclid")
        self.write("Stray.lean")
        self.track("Stray.lean")
        self.assertIn(self.orphan("Stray.lean"), self.findings())

    def test_orphan_under_docs_fails(self) -> None:
        self.project("euclid")
        self.write("docs/Note.lean")
        self.track("docs/Note.lean")
        self.assertIn(self.orphan("docs/Note.lean"), self.findings())

    def test_orphan_inside_srcdir_but_outside_library_fails(self) -> None:
        self.project("euclid")
        self.write("euclid/Other.lean")
        self.track("euclid/Other.lean")
        self.assertIn(self.orphan("euclid/Other.lean"), self.findings())

    def test_prefix_sibling_directory_fails(self) -> None:
        self.project("euclid")
        self.write("euclid/EuclidX/A.lean")
        self.track("euclid/EuclidX/A.lean")
        self.assertIn(self.orphan("euclid/EuclidX/A.lean"), self.findings())

    def test_fixture_directory_is_exempt(self) -> None:
        self.project("euclid")
        self.write("tests/fixtures/x.lean")
        self.track("tests/fixtures/x.lean")
        self.assertEqual(self.findings(), [])

    def test_check_proofs_script_is_exempt(self) -> None:
        self.project("euclid")
        self.write("scripts/CheckProofs.lean")
        self.track("scripts/CheckProofs.lean")
        self.assertEqual(self.findings(), [])

    def test_export_checker_is_exempt(self) -> None:
        self.project("euclid")
        self.write("scripts/ExportCheck.lean")
        self.track("scripts/ExportCheck.lean")
        self.assertEqual(self.findings(), [])

    def test_other_script_lean_file_fails(self) -> None:
        self.project("euclid")
        self.write("scripts/Other.lean")
        self.track("scripts/Other.lean")
        self.assertIn(self.orphan("scripts/Other.lean"), self.findings())

    def audit_sanity(self, text: str = "", audit: str | None = None) -> list[str]:
        """Track audits/x/Sanity.lean; `audit` is audit.json's text (default: references it)."""
        self.project("euclid")
        self.write("audits/x/Sanity.lean", text)
        self.track("audits/x/Sanity.lean")
        if audit is None:
            audit = '{"sanity": "audits/x/Sanity.lean"}'
        if audit:
            self.write("audits/x/audit.json", audit)
            self.track("audits/x/audit.json")
        return self.findings()

    def test_audit_sanity_file_is_exempt(self) -> None:
        self.assertEqual(self.audit_sanity(), [])

    def test_audit_sanity_with_a_forbidden_token_fails(self) -> None:
        self.assertEqual(
            self.audit_sanity("theorem t : True := by native_decide\n"),
            ["audits/x/Sanity.lean:1: forbidden token native_decide"],
        )

    def test_unreferenced_audit_sanity_fails(self) -> None:
        for audit in ('{"sanity": "audits/y/Sanity.lean"}', "{}", ""):
            with self.subTest(audit=audit):
                found = self.audit_sanity(audit=audit)
                self.assertEqual(len(found), 1, found)
                self.assertIn("audits/x/Sanity.lean", found[0])
                self.assertIn("audit.json", found[0])

    def test_unparsable_audit_json_fails(self) -> None:
        for audit in ("{not json", "[]", '{"sanity": 3}'):
            with self.subTest(audit=audit):
                found = self.audit_sanity(audit=audit)
                self.assertEqual(len(found), 1, found)
                self.assertIn("audit.json", found[0])

    def test_other_audit_lean_fails(self) -> None:
        self.project("euclid")
        self.write("audits/x/Other.lean")
        self.track("audits/x/Other.lean")
        self.assertIn(self.orphan("audits/x/Other.lean"), self.findings())

    def test_nested_audit_sanity_fails(self) -> None:
        self.project("euclid")
        self.write("audits/x/y/Sanity.lean")
        self.track("audits/x/y/Sanity.lean")
        self.assertIn(self.orphan("audits/x/y/Sanity.lean"), self.findings())

    def test_audit_sanity_outside_audits_fails(self) -> None:
        self.project("euclid")
        self.write("docs/x/Sanity.lean")
        self.track("docs/x/Sanity.lean")
        self.assertIn(self.orphan("docs/x/Sanity.lean"), self.findings())

    def test_other_script_lean_fails(self) -> None:
        self.project("euclid")
        self.write("scripts/Other.lean")
        self.track("scripts/Other.lean")
        self.assertIn(self.orphan("scripts/Other.lean"), self.findings())

    def test_untracked_file_is_not_listed(self) -> None:
        self.project("euclid")
        self.write("Stray.lean")
        self.assertEqual(self.findings(), [])

    def test_not_a_git_repository_is_a_usage_error(self) -> None:
        self.project("euclid")
        shutil.rmtree(self.root / ".git")
        ceiling = {"GIT_CEILING_DIRECTORIES": str(self.root.parent)}
        with mock.patch.dict(os.environ, ceiling), self.assertRaises(cpr.InputError):
            self.findings()

    def test_non_utf8_tracked_name_is_reported_not_a_crash(self) -> None:
        self.project("euclid")
        name = os.fsdecode(b"\xff.lean")
        # Plumbing, not a file: some filesystems refuse a non-UTF-8 name.
        blob = self.git("hash-object", "-w", "--stdin", input=b"").decode().strip()
        self.git("update-index", "--add", "--cacheinfo", f"100644,{blob},{name}")
        self.assertIn(self.orphan("\\udcff.lean"), self.findings())

    def test_git_vars_are_stripped(self) -> None:
        self.project("euclid")
        self.write("Stray.lean")
        self.track("Stray.lean")
        decoy = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, decoy)
        with mock.patch.dict(os.environ, {"GIT_DIR": decoy}):
            self.assertIn(self.orphan("Stray.lean"), self.findings())


class AuditChallengeTests(StructureCase):
    """R34: a challenge file of an audit's own, named by its family's audit.json."""

    REL = "audits/x/Foo.lean"
    STATEMENT = "theorem t : 1 = 1 := by sorry\n"
    orphan = OrphanTests.orphan

    def entry(self, **fields: object) -> str:
        cmp = {"name": "Foo", "challenge": self.REL, "challenge_source": "audits"}
        return json.dumps({"comparators": [{**cmp, **fields}]})

    def challenge(
        self, audit: str | None, text: str = STATEMENT, rel: str = REL
    ) -> list[str]:
        """Track `rel`; `audit` is audits/x/audit.json's text, None for no file."""
        self.project("euclid")
        self.write(rel, text)
        self.track(rel)
        if audit is not None:
            self.write("audits/x/audit.json", audit)
            self.track("audits/x/audit.json")
        return self.findings()

    def test_named_challenge_with_sorry_passes(self) -> None:
        self.assertEqual(self.challenge(self.entry()), [])

    def test_named_challenge_among_other_comparators_passes(self) -> None:
        audit = json.dumps(
            {
                "comparators": [
                    7,
                    {"name": "Other", "challenge": "challenge/Other.lean"},
                    {"challenge": self.REL, "challenge_source": "audits"},
                ]
            }
        )
        self.assertEqual(self.challenge(audit), [])

    def test_every_other_forbidden_token_is_refused(self) -> None:
        cases = {
            "admit": "theorem u : 1 = 1 := by admit",
            "axiom": "axiom a : False",
            "example": "example : 1 = 1 := rfl",
            "native_decide": "theorem u : 1 = 1 := by native_decide",
            "unsafe": "unsafe def f := 1",
            "prelude": "prelude",
            "implemented_by": "@[implemented_by foo] def bar := 1",
        }
        for token, line in cases.items():
            with self.subTest(token=token):
                self.assertEqual(
                    self.challenge(self.entry(), self.STATEMENT + line + "\n"),
                    [f"{self.REL}:2: forbidden token {token}"],
                )

    def test_words_that_only_contain_a_token_pass(self) -> None:
        text = self.STATEMENT + "-- #print axioms, examples, admits, reexample\n"
        self.assertEqual(self.challenge(self.entry(), text), [])

    def assert_refused(self, found: list[str], rel: str = REL) -> None:
        self.assertEqual(found, [self.orphan(rel)])

    def test_unnamed_challenge_is_refused(self) -> None:
        cases = {
            "no audit.json": None,
            "not JSON": "{not json",
            "not an object": "[]",
            "no comparators": "{}",
            "comparators not a list": '{"comparators": 3}',
            "entry not an object": '{"comparators": ["audits/x/Foo.lean"]}',
            "another file": self.entry(challenge="audits/x/Bar.lean"),
            "no challenge_source": json.dumps(
                {"comparators": [{"challenge": self.REL}]}
            ),
            "source repo": self.entry(challenge_source="repo"),
        }
        for label, audit in cases.items():
            with self.subTest(label):
                (self.root / "audits/x/audit.json").unlink(missing_ok=True)
                self.assert_refused(self.challenge(audit))

    def test_unreadable_audit_json_is_refused(self) -> None:
        (self.root / "audits/x/audit.json").mkdir(parents=True)
        self.assert_refused(self.challenge(None))

    def test_another_familys_audit_json_does_not_name_it(self) -> None:
        self.write("audits/y/audit.json", self.entry())
        self.track("audits/y/audit.json")
        self.assert_refused(self.challenge("{}"))

    def test_nested_challenge_is_refused(self) -> None:
        rel = "audits/x/y/Foo.lean"
        self.write("audits/x/y/audit.json", self.entry(challenge=rel))
        found = self.challenge(self.entry(challenge=rel), rel=rel)
        self.assert_refused(found, rel)

    def test_symlinked_challenge_is_refused(self) -> None:
        self.write("docs/real.txt", self.STATEMENT)
        link = self.root / self.REL
        link.parent.mkdir(parents=True)
        link.symlink_to("../../docs/real.txt")
        self.track(self.REL)
        self.project("euclid")
        self.write("audits/x/audit.json", self.entry())
        self.assert_refused(self.findings())

    def test_challenge_tracked_as_a_link_is_refused(self) -> None:
        # A `core.symlinks=false` checkout holds a tracked link as a regular file.
        self.project("euclid")
        self.write(self.REL, self.STATEMENT)
        blob = self.git("hash-object", "-w", "--stdin", input=b"x").decode().strip()
        self.git("update-index", "--add", "--cacheinfo", f"120000,{blob},{self.REL}")
        self.write("audits/x/audit.json", self.entry())
        self.assert_refused(self.findings())

    def test_symlinked_audit_json_does_not_name_it(self) -> None:
        self.write("audits/y/audit.json", self.entry())
        link = self.root / "audits/x/audit.json"
        link.parent.mkdir(parents=True)
        link.symlink_to("../y/audit.json")
        self.track("audits/y/audit.json", "audits/x/audit.json")
        self.assert_refused(self.challenge(None))

    def test_named_challenge_deleted_from_disk_is_a_finding(self) -> None:
        self.assertEqual(self.challenge(self.entry()), [])
        (self.root / self.REL).unlink()
        found = self.findings()
        self.assertEqual(len(found), 1, found)
        self.assertIn(self.REL, found[0])

    def test_named_sanity_file_keeps_its_rules(self) -> None:
        rel = "audits/x/Sanity.lean"
        text = "axiom a : False\n"
        found = self.challenge(self.entry(challenge=rel), text, rel)
        self.assertEqual(len(found), 1, found)
        self.assertIn("`sanity` field", found[0])


class ForbiddenTokenTests(StructureCase):
    POSITIVE: ClassVar[dict[str, str]] = {
        "native_decide": "theorem t : 1 = 1 := by native_decide",
        "+native": "theorem t : 1 = 1 := by decide +native",
        "native :=": "theorem t : 1 = 1 := by decide (config := {native := true})",
        "bv_decide": "theorem t : 1 = 1 := by bv_decide",
        "bv_check": "theorem t : 1 = 1 := by bv_check",
        "skipKernelTC": "set_option debug.skipKernelTC true",
        "implemented_by": "@[implemented_by foo] def bar := 1",
        "extern": '@[extern "c_fn"] def bar := 1',
        "exact?": "theorem t : 1 = 1 := by exact?",
        "apply?": "theorem t : 1 = 1 := by apply?",
        "simp?": "theorem t : 1 = 1 := by simp?",
        "simp_all?": "theorem t : 1 = 1 := by simp_all?",
        "rw?": "theorem t : 1 = 1 := by rw?",
        "aesop?": "theorem t : 1 = 1 := by aesop?",
    }

    def lib_file(self, text: str, rel: str = "euclid/Euclid.lean") -> list[str]:
        self.project("euclid")
        self.write(rel, text)
        self.track(rel)
        return self.findings()

    def token(self, token: str, line: int = 1, rel: str = "euclid/Euclid.lean") -> str:
        return f"{rel}:{line}: forbidden token {token}"

    def test_clean_file_passes(self) -> None:
        self.assertEqual(self.lib_file("theorem t : 1 = 1 := rfl\n"), [])

    def test_each_token_is_reported(self) -> None:
        for token, text in self.POSITIVE.items():
            with self.subTest(token=token):
                self.assertIn(self.token(token), self.lib_file(text + "\n"))

    def test_quoted_skip_kernel_tc_is_reported(self) -> None:
        found = self.lib_file("set_option debug.\u00abskipKernelTC\u00bb true\n")
        self.assertIn(self.token("skipKernelTC"), found)

    def test_native_assign_spacing_variants_are_reported(self) -> None:
        for text in ("x native:=true", "x native   := true", "x native\n:= true"):
            with self.subTest(text=text):
                self.assertIn(self.token("native :="), self.lib_file(text + "\n"))

    def test_native_assign_reports_the_line_of_the_word(self) -> None:
        found = self.lib_file("x\nnative\n:= true\n")
        self.assertIn(self.token("native :=", 2), found)

    def test_plus_native_with_space_is_reported_normalised(self) -> None:
        self.assertIn(self.token("+native"), self.lib_file("decide + native\n"))

    def test_plus_native_needs_a_whole_word(self) -> None:
        self.assertEqual(self.lib_file("def f := a +nativeFoo\n"), [])

    def test_token_in_a_comment_is_reported(self) -> None:
        # Nothing is blanked: the pre-filter over-reports rather than miss a token.
        found = self.lib_file("-- native_decide is banned\ntheorem t : 1 = 1 := rfl\n")
        self.assertEqual(found, [self.token("native_decide")])

    def test_tokens_owned_by_the_parser_rule_are_not_reported(self) -> None:
        # example, axiom, unsafe and prelude are refused by R17, not by this scan.
        text = "example : 1 = 1 := rfl\naxiom a : False\nunsafe def f := 1\nprelude\n"
        self.assertEqual(self.lib_file(text), [])

    def test_token_after_a_digit_or_unicode_letter_is_reported(self) -> None:
        # Lean's identifiers start with a letter or `_`, so `1native_decide` is the
        # tactic `native_decide` after the numeral `1`.
        cases = (
            ("theorem a1 : 2 + 2 = 4 := by iterate 1native_decide", "native_decide"),
            ("theorem a1 : 2 + 2 = 4 := by iterate 2exact?", "exact?"),
            ("theorem a1 : 2 + 2 = 4 := by \u03bbnative_decide", "native_decide"),
            ("x 1native := true", "native :="),
        )
        for text, token in cases:
            with self.subTest(text=text):
                self.assertIn(self.token(token), self.lib_file(text + "\n"))

    def test_token_inside_a_longer_identifier_passes(self) -> None:
        for text in (
            "def xextern := 1",
            "def my_native_decide := 1",
            "def foo_native := 1",
            "def x := foo_native := 1",
            "theorem t : 1 = 1 := by dsimp?",
        ):
            with self.subTest(text=text):
                self.assertEqual(self.lib_file(text + "\n"), [])

    def test_token_in_a_string_literal_is_reported(self) -> None:
        self.assertIn(
            self.token("native_decide"), self.lib_file('def s := "native_decide"\n')
        )

    def test_near_miss_words_pass(self) -> None:
        for text in ("external", "native_decides", "extern_c", "bv_decider"):
            with self.subTest(text=text):
                self.assertEqual(self.lib_file(f"def {text} := 1\n"), [])

    def test_line_numbers_are_one_based_on_multiline_files(self) -> None:
        text = (
            "import Mathlib\n\ntheorem t : 1 = 1 := rfl\n"
            "theorem u : 1 = 1 := by native_decide\n\n"
            "theorem v : 1 = 1 := by bv_decide\n"
        )
        found = self.lib_file(text)
        self.assertEqual(
            found, [self.token("native_decide", 4), self.token("bv_decide", 6)]
        )

    def test_every_occurrence_is_reported(self) -> None:
        found = self.lib_file("x native_decide\ny native_decide\n")
        self.assertEqual(
            found, [self.token("native_decide", 1), self.token("native_decide", 2)]
        )

    def test_sub_module_file_is_scanned(self) -> None:
        rel = "euclid/Euclid/Sub.lean"
        found = self.lib_file("x native_decide\n", rel)
        self.assertIn(self.token("native_decide", 1, rel), found)

    def test_fixture_files_are_not_scanned(self) -> None:
        rel = "tests/fixtures/x.lean"
        self.assertEqual(self.lib_file("x native_decide\n", rel), [])

    def test_invalid_library_under_fixtures_is_not_token_scanned(self) -> None:
        self.lakefile(
            libs=_lib_block(
                "Euclid", 'srcDir = "tests/fixtures"\nglobs = ["Euclid.*"]\n'
            )
        )
        rel = "tests/fixtures/Euclid.lean"
        self.write(rel, "x native_decide\n")
        self.track(rel)
        self.assertEqual([f for f in self.findings() if "forbidden token" in f], [])

    def test_non_utf8_content_is_a_finding_not_a_crash(self) -> None:
        self.project("euclid")
        path = self.root / "euclid/Euclid.lean"
        path.write_bytes(b"theorem t : 1 = 1 := rfl -- \xff\n")
        self.track("euclid/Euclid.lean")
        found = self.findings()
        self.assertEqual(len(found), 1)
        self.assertTrue(found[0].startswith("euclid/Euclid.lean: "))
        self.assertIn("UTF-8", found[0])

    def test_tracked_but_missing_file_is_a_finding(self) -> None:
        self.project("euclid")
        self.track("euclid/Euclid.lean")
        (self.root / "euclid/Euclid.lean").unlink()
        found = self.findings()
        self.assertTrue(
            any(f.startswith("euclid/Euclid.lean: cannot read") for f in found), found
        )


class RequireTests(StructureCase):
    ONLY = "lakefile.toml: only the pinned mathlib requirement is allowed"

    def test_pinned_mathlib_passes(self) -> None:
        self.project("euclid")
        self.assertNotIn(self.ONLY, self.findings())

    def refused(self, requires: str) -> None:
        self.lakefile(requires=requires)
        self.assertIn(self.ONLY, self.findings())

    def test_no_require_fails(self) -> None:
        self.refused("")

    def test_path_require_fails(self) -> None:
        self.refused(
            MATHLIB_REQUIRE
            + '\n[[require]]\nname = "helper"\npath = "tests/fixtures/helper"\n'
        )

    def test_second_git_require_fails(self) -> None:
        self.refused(
            MATHLIB_REQUIRE
            + '\n[[require]]\nname = "batteries"\ngit = "https://example.org/b"\n'
            + 'rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"\n'
        )

    def test_duplicate_mathlib_fails(self) -> None:
        self.refused(MATHLIB_REQUIRE + MATHLIB_REQUIRE)

    def test_fork_url_fails(self) -> None:
        self.refused(MATHLIB_REQUIRE + 'git = "https://example.org/mathlib4"\n')

    def test_wrong_scope_fails(self) -> None:
        self.refused(MATHLIB_REQUIRE.replace("leanprover-community", "someone"))

    def test_tag_rev_fails(self) -> None:
        self.refused(
            MATHLIB_REQUIRE.replace(
                "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "v4.36.0"
            )
        )

    def test_uppercase_hex_rev_fails(self) -> None:
        self.refused(MATHLIB_REQUIRE.replace("fc4f59e5", "FC4F59E5"))

    def test_short_rev_fails(self) -> None:
        self.refused(
            MATHLIB_REQUIRE.replace(
                "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "fc4f59e"
            )
        )

    def test_missing_rev_fails(self) -> None:
        self.refused(
            '\n[[require]]\nname = "mathlib"\nscope = "leanprover-community"\n'
        )

    def test_missing_lakefile_fails_closed(self) -> None:
        self.write("lake-manifest.json", manifest_text(mathlib_entry()))
        self.assertEqual(self.findings(), [self.ONLY, MISMATCH_MESSAGE])

    def test_non_string_rev_fails(self) -> None:
        self.refused(
            MATHLIB_REQUIRE.replace('"fc4f59e577feb1a4956671bc04ac18aaaf8cd842"', "123")
        )

    def test_forty_one_hex_rev_fails(self) -> None:
        self.refused(
            MATHLIB_REQUIRE.replace(
                "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "a" * 41
            )
        )

    def test_non_hex_forty_char_rev_fails(self) -> None:
        self.refused(MATHLIB_REQUIRE.replace("fc4f59e577", "gc4f59e577"))


class ManifestInheritedTests(StructureCase):
    MISMATCH = "lake-manifest.json: mathlib entry does not match the pinned requirement"
    TOP = "lake-manifest.json: top-level fields do not match the expected layout"

    def refused(self, name: str) -> str:
        return f"lake-manifest.json: package {name} is not inherited from mathlib"

    def check(self, *packages: dict[str, Any], **top: Any) -> list[str]:
        self.project("euclid")
        self.write("lake-manifest.json", manifest_text(*packages, **top))
        return self.findings()

    def only_refused(self, name: str, **changes: Any) -> None:
        self.assertEqual(
            self.check(mathlib_entry(), dep_entry(name, **changes)),
            [self.refused(name)],
        )

    def test_pinned_mathlib_and_inherited_packages_pass(self) -> None:
        cli = dep_entry("Cli", url="https://github.com/leanprover/lean4-cli")
        self.assertEqual(self.check(mathlib_entry(), dep_entry(), cli), [])

    def test_missing_manifest_fails(self) -> None:
        self.project("euclid")
        (self.root / "lake-manifest.json").unlink()
        self.assertEqual(self.findings(), [self.TOP])

    def test_extra_top_level_key_fails(self) -> None:
        self.assertEqual(self.check(mathlib_entry(), extra=1), [self.TOP])

    def test_missing_top_level_key_fails(self) -> None:
        self.project("euclid")
        data = json.loads(manifest_text(mathlib_entry()))
        del data["fixedToolchain"]
        self.write("lake-manifest.json", json.dumps(data))
        self.assertEqual(self.findings(), [self.TOP])

    def test_packages_dir_elsewhere_fails(self) -> None:
        self.assertEqual(
            self.check(mathlib_entry(), packagesDir="../elsewhere"), [self.TOP]
        )

    def test_lake_dir_elsewhere_fails(self) -> None:
        self.assertEqual(self.check(mathlib_entry(), lakeDir="elsewhere"), [self.TOP])

    def test_non_inherited_package_fails(self) -> None:
        self.only_refused("evil", inherited=False)

    def test_absent_inherited_flag_fails(self) -> None:
        evil = dep_entry("evil")
        del evil["inherited"]
        self.assertEqual(self.check(mathlib_entry(), evil), [self.refused("evil")])

    def test_truthy_non_boolean_fails(self) -> None:
        self.only_refused("evil", inherited="true")

    def test_inherited_path_entry_with_valid_url_fails(self) -> None:
        self.only_refused("local", type="path")

    def test_inherited_package_from_another_host_fails(self) -> None:
        for url in (
            "https://example.org/leanprover-community/evil",
            "https://github.com.evil.org/leanprover-community/evil",
            "http://github.com/leanprover-community/evil",
            "https://user@github.com/leanprover-community/evil",
            "https://github.com:444/leanprover-community/evil",
        ):
            with self.subTest(url=url):
                self.only_refused("evil", url=url)

    def test_other_owner_fails(self) -> None:
        for owner in ("leanprover-community-evil", "someone", "leanprover/x"):
            with self.subTest(owner=owner):
                self.only_refused("evil", url=f"https://github.com/{owner}/evil")

    def test_dotdot_and_extra_segments_in_dependency_url_fail(self) -> None:
        for tail in ("..", "../evil", "evil/extra", "evil/", ".hidden", "e?x", "e#x"):
            with self.subTest(tail=tail):
                url = f"https://github.com/leanprover-community/{tail}"
                self.only_refused("evil", url=url)

    def test_dotdot_in_mathlib_url_fails(self) -> None:
        url = "https://github.com/leanprover-community/../someone/mathlib4"
        self.assertEqual(self.check(mathlib_entry(url=url)), [self.MISMATCH])

    def test_mathlib_fork_under_an_allowed_owner_fails(self) -> None:
        for url in (
            "https://github.com/leanprover-community/mathlib4-fork",
            "https://github.com/leanprover/mathlib4",
        ):
            with self.subTest(url=url):
                self.assertEqual(self.check(mathlib_entry(url=url)), [self.MISMATCH])

    def test_non_string_config_file_fails_without_crashing(self) -> None:
        for value in ([], {}, ["lakefile.toml"]):
            with self.subTest(value=value):
                self.only_refused("evil", configFile=value)

    def test_url_that_urlsplit_normalises_fails(self) -> None:
        good = "https://github.com/leanprover-community/evil"
        for url in (
            good + "\n",
            "https://github.com/leanprover-community/ev\til",
            " " + good,
            "\x00" + good,
            good + "?",
            good + "#",
            "HTTPS://github.com/leanprover-community/evil",
        ):
            with self.subTest(url=url):
                self.only_refused("evil", url=url)

    def test_package_without_url_fails(self) -> None:
        evil = dep_entry("evil")
        del evil["url"]
        self.assertEqual(self.check(mathlib_entry(), evil), [self.refused("evil")])

    def test_non_string_url_fails(self) -> None:
        self.only_refused("evil", url=7)

    def test_non_null_sub_dir_fails(self) -> None:
        self.only_refused("evil", subDir="x")

    def test_config_file_outside_the_two_names_fails(self) -> None:
        self.only_refused("evil", configFile="../../x/lakefile.lean")

    def test_other_manifest_file_fails(self) -> None:
        self.only_refused("evil", manifestFile="other.json")

    def test_extra_entry_key_fails(self) -> None:
        self.only_refused("evil", extra="x")

    def test_missing_entry_key_fails(self) -> None:
        evil = dep_entry("evil")
        del evil["scope"]
        self.assertEqual(self.check(mathlib_entry(), evil), [self.refused("evil")])

    def test_mathlib_fork_url_fails(self) -> None:
        fork = mathlib_entry(url="https://github.com/someone/mathlib4")
        self.assertEqual(self.check(fork), [self.MISMATCH])

    def test_mathlib_rev_differing_from_lakefile_fails(self) -> None:
        self.assertEqual(self.check(mathlib_entry(rev="a" * 40)), [self.MISMATCH])

    def test_mathlib_input_rev_differing_from_lakefile_fails(self) -> None:
        self.assertEqual(self.check(mathlib_entry(inputRev="main")), [self.MISMATCH])

    def test_mathlib_marked_inherited_fails(self) -> None:
        self.assertEqual(self.check(mathlib_entry(inherited=True)), [self.MISMATCH])

    def test_mathlib_path_type_fails(self) -> None:
        self.assertEqual(self.check(mathlib_entry(type="path")), [self.MISMATCH])

    def test_mathlib_extra_key_fails(self) -> None:
        self.assertEqual(self.check(mathlib_entry(extra="x")), [self.MISMATCH])

    def test_two_mathlib_entries_fail(self) -> None:
        self.assertEqual(self.check(mathlib_entry(), mathlib_entry()), [self.MISMATCH])

    def test_manifest_without_mathlib_fails(self) -> None:
        self.assertEqual(self.check(dep_entry()), [self.MISMATCH])


class RealTreeStructureTests(unittest.TestCase):
    def test_real_tree_passes_stage_1(self) -> None:
        out, err = StringIO(), StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            code = cpr.main(["--stage", "1"])
        self.assertEqual(
            (code, out.getvalue()), (0, "10 projects checked, 0 cells resolved\n")
        )


class LibNameTests(unittest.TestCase):
    def test_single_part(self) -> None:
        self.assertEqual(cpr.lib_name("euclid"), "Euclid")

    def test_hyphenated(self) -> None:
        self.assertEqual(cpr.lib_name("fermat-little"), "FermatLittle")

    def test_digits_kept(self) -> None:
        self.assertEqual(cpr.lib_name("sum-2-squares"), "Sum2Squares")

    def test_project_re_accepts_kebab(self) -> None:
        for ok in ("euclid", "fermat-little", "a1", "x-2"):
            self.assertIsNotNone(cpr.PROJECT_RE.fullmatch(ok), ok)

    def test_project_re_rejects_non_kebab(self) -> None:
        for bad in ("", "Euclid", "-a", "a-", "a--b", "a_b", "a b", "MathProofs"):
            self.assertIsNone(cpr.PROJECT_RE.fullmatch(bad), bad)

    def test_digit_parts(self) -> None:
        self.assertEqual(cpr.lib_name("a1-b2"), "A1B2")
        self.assertEqual(cpr.lib_name("x-2"), "X2")

    def test_lib_name_is_not_injective(self) -> None:
        self.assertEqual(cpr.lib_name("sum2-squares"), cpr.lib_name("sum-2-squares"))


class DeclaredLibsTests(RepoCase):
    def test_missing_lakefile_is_empty(self) -> None:
        self.assertEqual(cpr.declared_libs(self.root), [])

    def test_scaffold_lakefile_has_one_lib(self) -> None:
        self.write("lakefile.toml", SCAFFOLD_LAKEFILE)
        self.assertEqual(cpr.declared_libs(self.root), [("MathProofs", ".")])

    def test_src_dir_read(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        self.assertEqual(
            cpr.declared_libs(self.root),
            [
                ("Euclid", "euclid"),
                ("EuclidChallenge", "euclid/challenge"),
                ("FermatLittle", "fermat-little"),
                ("FermatLittleChallenge", "fermat-little/challenge"),
            ],
        )

    def test_no_lean_lib_is_empty(self) -> None:
        self.write("lakefile.toml", 'name = "X"\n')
        self.assertEqual(cpr.declared_libs(self.root), [])


class ManifestTests(RepoCase):
    def test_missing_manifest_is_false(self) -> None:
        self.assertFalse(cpr.manifest_has_mathlib(self.root))

    def test_with_mathlib(self) -> None:
        self.write(
            "lake-manifest.json",
            json.dumps({"packages": [{"name": "batteries"}, {"name": "mathlib"}]}),
        )
        self.assertTrue(cpr.manifest_has_mathlib(self.root))

    def test_without_mathlib(self) -> None:
        self.write(
            "lake-manifest.json", json.dumps({"packages": [{"name": "batteries"}]})
        )
        self.assertFalse(cpr.manifest_has_mathlib(self.root))

    def test_empty_packages(self) -> None:
        self.write("lake-manifest.json", json.dumps({"packages": []}))
        self.assertFalse(cpr.manifest_has_mathlib(self.root))


class ProjectListTests(RepoCase):
    def test_clean_tree(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_empty_tree(self) -> None:
        self.write_lakefile()
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_src_dir_mismatch(self) -> None:
        self.project("euclid")
        self.libs[0] = ("Euclid", "elsewhere")
        self.write_lakefile()
        self.assertEqual(
            cpr.check_project_list(self.root),
            [
                bad_src("Euclid", "elsewhere"),
                needs_module("Euclid", "elsewhere"),
                (
                    "euclid/Euclid/Basic.lean: .lean file outside every library; "
                    "it would never be compiled or checked"
                ),
                (
                    "euclid/challenge/EuclidChallenge.lean: .lean file outside "
                    "every library; it would never be compiled or checked"
                ),
                "euclid/Euclid.lean: no [[lean_lib]] declares Euclid",
                ".github/workflows/euclid.yml has no project euclid",
            ],
        )

    def test_digit_project_passes(self) -> None:
        self.project("sum-2-squares", "Sum2Squares")
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_lib_not_camel_of_src_dir_fails(self) -> None:
        self.write("lake-manifest.json", manifest_text(mathlib_entry()))
        self.write(
            "lakefile.toml",
            'defaultTargets = ["fermatLittle"]\n'
            + MATHLIB_REQUIRE
            + '[[lean_lib]]\nname = "fermatLittle"\nsrcDir = "fermat-little"\n'
            + 'globs = ["fermatLittle.*"]\n',
        )
        self.assertEqual(
            cpr.check_project_list(self.root),
            [
                bad_src("fermatLittle", "fermat-little"),
                needs_module("fermatLittle", "fermat-little"),
            ],
        )

    def test_lib_without_src_dir_fails(self) -> None:
        self.write("lake-manifest.json", manifest_text(mathlib_entry()))
        self.write("lakefile.toml", SCAFFOLD_LAKEFILE)
        self.assertEqual(
            cpr.check_project_list(self.root),
            [bad_src("MathProofs", "."), needs_module("MathProofs", ".")],
        )

    def test_non_kebab_dir_is_not_flagged(self) -> None:
        self.project("euclid")
        self.write("Other/Other.lean", "")
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_yaml_workflow_is_a_finding(self) -> None:
        self.project("euclid")
        self.write(".github/workflows/other.yaml")
        self.assertEqual(
            cpr.check_project_list(self.root),
            [".github/workflows/other.yaml: project workflows use .yml"],
        )

    def test_repo_yaml_workflows_are_not_findings(self) -> None:
        self.project("euclid")
        self.write(".github/workflows/ci.yaml")
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_undeclared_project_dir(self) -> None:
        self.project("euclid")
        self.write("fermat-little/FermatLittle.lean", "")
        self.assertEqual(
            cpr.check_project_list(self.root),
            ["fermat-little/FermatLittle.lean: no [[lean_lib]] declares FermatLittle"],
        )

    def test_dir_without_lib_file_is_not_a_project(self) -> None:
        self.project("euclid")
        self.write("docs/notes.md", "")
        self.write("other/Unrelated.lean", "")
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_project_writes_the_lib_file(self) -> None:
        self.project("euclid")
        self.assertTrue((self.root / "euclid/Euclid.lean").is_file())

    def test_declared_library_without_its_lean_file(self) -> None:
        self.project("euclid")
        (self.root / "euclid/Euclid.lean").unlink()
        self.assertEqual(
            cpr.check_project_list(self.root), ["euclid/Euclid.lean is missing"]
        )

    def test_directory_named_like_the_lean_file_is_missing(self) -> None:
        self.project("euclid")
        (self.root / "euclid/Euclid.lean").unlink()
        (self.root / "euclid/Euclid.lean").mkdir()
        self.assertEqual(
            cpr.check_project_list(self.root), ["euclid/Euclid.lean is missing"]
        )

    def test_lean_file_missing_beside_every_other_missing_file(self) -> None:
        self.project("euclid")
        for rel in (
            "euclid/Euclid.lean",
            "euclid/README.md",
            "euclid/CLAUDE.md",
            ".github/workflows/euclid.yml",
        ):
            (self.root / rel).unlink()
        self.assertEqual(
            cpr.check_project_list(self.root),
            [
                "euclid/Euclid.lean is missing",
                "euclid/README.md is missing",
                "euclid/CLAUDE.md is missing",
                ".github/workflows/euclid.yml is missing",
            ],
        )

    def test_lean_file_is_looked_up_per_project(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        (self.root / "fermat-little/FermatLittle.lean").unlink()
        self.assertEqual(
            cpr.check_project_list(self.root),
            ["fermat-little/FermatLittle.lean is missing"],
        )

    def test_missing_readme(self) -> None:
        self.project("euclid")
        (self.root / "euclid/README.md").unlink()
        self.assertEqual(
            cpr.check_project_list(self.root), ["euclid/README.md is missing"]
        )

    def test_missing_claude_md(self) -> None:
        self.project("euclid")
        (self.root / "euclid/CLAUDE.md").unlink()
        self.assertEqual(
            cpr.check_project_list(self.root), ["euclid/CLAUDE.md is missing"]
        )

    def test_missing_workflow(self) -> None:
        self.project("euclid")
        (self.root / ".github/workflows/euclid.yml").unlink()
        self.assertEqual(
            cpr.check_project_list(self.root),
            [".github/workflows/euclid.yml is missing"],
        )

    def test_orphan_workflow(self) -> None:
        self.project("euclid")
        self.write(".github/workflows/ghost.yml")
        self.assertEqual(
            cpr.check_project_list(self.root),
            [".github/workflows/ghost.yml has no project ghost"],
        )

    def test_ci_and_scripts_workflows_are_not_orphans(self) -> None:
        self.project("euclid")
        self.write(".github/workflows/ci.yml")
        self.write(".github/workflows/ci-gate.yml")
        self.write(".github/workflows/scripts.yml")
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_non_kebab_workflow_is_ignored(self) -> None:
        self.project("euclid")
        self.write(".github/workflows/Release_Thing.yml")
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_findings_are_ordered_by_project(self) -> None:
        self.project("fermat-little")
        self.project("euclid")
        (self.root / "fermat-little/README.md").unlink()
        (self.root / "euclid/README.md").unlink()
        self.assertEqual(
            cpr.check_project_list(self.root),
            ["euclid/README.md is missing", "fermat-little/README.md is missing"],
        )


class MainTests(RepoCase):
    def test_one_project_stage_1(self) -> None:
        self.project("euclid")
        self.assertEqual(
            self.run_main("--stage", "1"),
            (0, "1 projects checked, 0 cells resolved\n", ""),
        )

    def test_empty_tree_counts_zero(self) -> None:
        self.write_lakefile()
        self.write("README.md", root_readme([]))
        self.assertEqual(
            self.run_main("--stage", "1"),
            (0, "0 projects checked, 0 cells resolved\n", ""),
        )

    def test_findings_exit_1_one_per_line(self) -> None:
        self.project("euclid")
        (self.root / "euclid/README.md").unlink()
        (self.root / "euclid/CLAUDE.md").unlink()
        code, out, _ = self.run_main("--stage", "1")
        self.assertEqual(code, 1)
        self.assertEqual(
            out,
            "euclid/README.md is missing\neuclid/CLAUDE.md is missing\n"
            "README.md: link euclid/README.md does not exist\n",
        )

    def test_list_libs_scaffold(self) -> None:
        self.write("lakefile.toml", SCAFFOLD_LAKEFILE)
        self.assertEqual(self.run_main("--list-libs"), (0, "MathProofs\n", ""))

    def test_list_libs_none(self) -> None:
        self.assertEqual(self.run_main("--list-libs"), (0, "", ""))

    def test_list_libs_ignores_findings(self) -> None:
        self.project("euclid")
        (self.root / "euclid/README.md").unlink()
        self.assertEqual(self.run_main("--list-libs"), (0, "Euclid\n", ""))

    def test_manifest_has_mathlib_exit_0(self) -> None:
        self.write(
            "lake-manifest.json", json.dumps({"packages": [{"name": "mathlib"}]})
        )
        self.assertEqual(self.run_main("--manifest-has-mathlib")[0], 0)

    def test_manifest_without_mathlib_exit_1(self) -> None:
        self.write("lake-manifest.json", json.dumps({"packages": []}))
        self.assertEqual(self.run_main("--manifest-has-mathlib")[0], 1)

    def test_root_flag_overrides_default(self) -> None:
        self.project("euclid")
        out = StringIO()
        with redirect_stdout(out):
            code = cpr.main(["--root", str(self.root), "--stage", "1"])
        self.assertEqual(
            (code, out.getvalue()), (0, "1 projects checked, 0 cells resolved\n")
        )

    def test_undeclared_project_exits_2(self) -> None:
        self.project("euclid")
        self.assertEqual(
            self.run_main("--project", "nope"),
            (
                2,
                "",
                "check_project_readmes: --project nope is not a declared project\n",
            ),
        )

    def test_declared_project_accepted(self) -> None:
        self.project("euclid")
        self.assertEqual(self.run_main("--stage", "1", "--project", "euclid")[0], 0)

    def test_digit_project_selectable(self) -> None:
        self.project("sum-2-squares", "Sum2Squares")
        self.assertEqual(
            self.run_main("--stage", "1", "--project", "sum-2-squares"),
            (0, "1 projects checked, 0 cells resolved\n", ""),
        )

    def assert_input_error(self, code: int, err: str, expected: str) -> None:
        self.assertEqual((code, err), (2, f"check_project_readmes: {expected}\n"))

    def test_malformed_toml_exits_2(self) -> None:
        self.write("lakefile.toml", "name = = 1\n")
        for flag in ("--list-libs", "--stage"):
            argv = ["--list-libs"] if flag == "--list-libs" else ["--stage", "1"]
            code, out, err = self.run_main(*argv)
            self.assertEqual(out, "")
            self.assertEqual(code, 2)
            self.assertTrue(err.startswith("check_project_readmes: lakefile.toml: "))

    def test_lib_without_name_exits_2(self) -> None:
        self.write("lakefile.toml", '[[lean_lib]]\nsrcDir = "euclid"\n')
        code, _, err = self.run_main("--list-libs")
        self.assert_input_error(
            code, err, "lakefile.toml: [[lean_lib]] entry has no name"
        )

    def test_lean_lib_not_a_table_array_exits_2(self) -> None:
        self.write("lakefile.toml", 'lean_lib = ["x"]\n')
        code, _, err = self.run_main("--list-libs")
        self.assert_input_error(
            code, err, "lakefile.toml: [[lean_lib]] entry has no name"
        )

    def test_non_string_src_dir_exits_2(self) -> None:
        self.write("lakefile.toml", '[[lean_lib]]\nname = "Euclid"\nsrcDir = 1\n')
        code, _, err = self.run_main("--list-libs")
        self.assert_input_error(code, err, "lakefile.toml: srcDir is not a string")

    def test_non_string_lib_name_exits_2(self) -> None:
        self.write("lakefile.toml", "[[lean_lib]]\nname = 1\n")
        code, _, err = self.run_main("--list-libs")
        self.assert_input_error(
            code, err, "lakefile.toml: [[lean_lib]] entry has no name"
        )

    def test_non_string_package_name_exits_2(self) -> None:
        self.write("lake-manifest.json", json.dumps({"packages": [{"name": 1}]}))
        code, _, err = self.run_main("--manifest-has-mathlib")
        self.assert_input_error(
            code, err, "lake-manifest.json: package entry has no name"
        )

    def test_malformed_manifest_exits_2_not_1(self) -> None:
        self.write("lake-manifest.json", "{not json")
        code, out, err = self.run_main("--manifest-has-mathlib")
        self.assertEqual((code, out), (2, ""))
        self.assertTrue(err.startswith("check_project_readmes: lake-manifest.json: "))

    def test_package_without_name_exits_2(self) -> None:
        self.write("lake-manifest.json", json.dumps({"packages": [{"url": "x"}]}))
        code, _, err = self.run_main("--manifest-has-mathlib")
        self.assert_input_error(
            code, err, "lake-manifest.json: package entry has no name"
        )

    def test_package_not_an_object_exits_2(self) -> None:
        self.write("lake-manifest.json", json.dumps({"packages": ["mathlib"]}))
        code, _, err = self.run_main("--manifest-has-mathlib")
        self.assert_input_error(
            code, err, "lake-manifest.json: package entry has no name"
        )

    def test_manifest_not_an_object_exits_2(self) -> None:
        self.write("lake-manifest.json", "[]")
        code, _, err = self.run_main("--manifest-has-mathlib")
        self.assert_input_error(
            code, err, "lake-manifest.json: top level is not an object"
        )

    def test_unexpected_crash_exits_2_not_1(self) -> None:
        # Exit 1 means "no mathlib" to `make build`; a crash must never read as that.
        with mock.patch.object(
            cpr, "manifest_has_mathlib", side_effect=RuntimeError("boom")
        ):
            code, out, err = self.run_main("--manifest-has-mathlib")
        self.assertEqual((code, out), (2, ""))
        self.assertTrue(
            err.startswith(
                "check_project_readmes: internal error: RuntimeError: boom\n"
            ),
            err,
        )

    def test_deeply_nested_manifest_exits_2_not_1(self) -> None:
        depth = 200_000
        self.write("lake-manifest.json", "[" * depth + "]" * depth)
        code, out, err = self.run_main("--manifest-has-mathlib")
        self.assertEqual((code, out), (2, ""))
        self.assertTrue(
            err.startswith("check_project_readmes: internal error: RecursionError"), err
        )

    def test_missing_root_exits_2(self) -> None:
        missing = self.root / "nope"
        code, out, err = self.run_main("--root", str(missing), "--manifest-has-mathlib")
        self.assertEqual((code, out), (2, ""))
        self.assert_input_error(code, err, f"{missing}: not a directory")

    def test_unreadable_lakefile_exits_2(self) -> None:
        (self.root / "lakefile.toml").mkdir()
        code, _, err = self.run_main("--list-libs")
        self.assertEqual(code, 2)
        self.assertTrue(err.startswith("check_project_readmes: lakefile.toml: "))

    def test_mutually_exclusive_flags(self) -> None:
        self.project("euclid")
        with self.assertRaises(SystemExit) as ctx, redirect_stderr(StringIO()):
            cpr.main(["--list-libs", "--project", "euclid"], root=self.root)
        self.assertEqual(ctx.exception.code, 2)

    def test_bad_stage_is_usage_error(self) -> None:
        with self.assertRaises(SystemExit) as ctx, redirect_stderr(StringIO()):
            cpr.main(["--stage", "3"], root=self.root)
        self.assertEqual(ctx.exception.code, 2)

    def test_default_runs_both_stages(self) -> None:
        self.project("euclid")
        run = FakeRun()
        with (
            mock.patch.object(cpr.subprocess, "Popen", run),
            mock.patch.object(cpr.shutil, "which", return_value="/fake/lake"),
            mock.patch.object(cpr, "_tracked_lean_files", side_effect=fake_tracked),
            mock.patch.object(cpr, "_tracked_as_symlink", return_value=False),
        ):
            result = self.run_main()[:2]
        self.assertEqual(result, (0, "1 projects checked, 1 cells resolved\n"))
        self.assertEqual(len(run.calls), 3)


class MarkdownHelperTests(unittest.TestCase):
    def test_fence_flags(self) -> None:
        lines = ["a", "```", "b", "```", "c"]
        self.assertEqual(cpr._fence_flags(lines), [False, True, True, True, False])

    def test_prose_skips_fences(self) -> None:
        lines = ["a", "```", "## hidden", "```", "## shown"]
        self.assertEqual(cpr._prose(lines), [(0, "a"), (4, "## shown")])

    def test_headings_and_section(self) -> None:
        lines = ["# t", "## A", "a1", "## B", "b1", "b2"]
        self.assertEqual(cpr._headings(lines), [(1, "A"), (3, "B")])
        self.assertEqual(cpr._section(lines, "A"), ["a1"])
        self.assertEqual(cpr._section(lines, "B"), ["b1", "b2"])
        self.assertEqual(cpr._section(lines, "C"), [])

    def test_split_row_and_separator(self) -> None:
        self.assertEqual(cpr._split_row("| a | b\\|c |"), ["a", "b\\|c"])
        self.assertTrue(cpr._is_separator_row("|---|:-:|"))
        self.assertFalse(cpr._is_separator_row("| a | b |"))

    def test_table_rows(self) -> None:
        lines = [
            "### From math to Lean",
            "| Step | Mathematics | Lean |",
            "|---|---|---|",
            f"| 1 | x | {cpr.DASH} |",
            "",
            "text",
        ]
        self.assertEqual(
            cpr._table_rows(lines),
            [["Step", "Mathematics", "Lean"], ["1", "x", cpr.DASH]],
        )
        self.assertIsNone(cpr._table_rows(["## other"]))

    def test_reference_entries(self) -> None:
        body = ["- one", "  more", "- two", "", "<!-- c -->"]
        self.assertEqual(cpr._reference_entries(body), ["- one more", "- two"])
        self.assertEqual(cpr._reference_entries(["Not applicable: none"]), [])

    def test_reference_id_re(self) -> None:
        self.assertIsNotNone(cpr.REFERENCE_ID_RE.search("OEIS A000040"))
        self.assertIsNone(cpr.REFERENCE_ID_RE.search("a book"))

    def test_dash_is_em_dash(self) -> None:
        self.assertEqual(cpr.DASH, "—")


class LinkTests(RepoCase):
    def test_raw_links(self) -> None:
        lines = ["[a](x.md) [b](<y.md>)", "[c]: z.md", "```", "[d](no.md)", "```"]
        self.assertEqual(cpr._raw_links(lines), ["x.md", "y.md", "z.md"])

    def test_resolving_link_passes(self) -> None:
        self.write("a/README.md", "[up](../README.md)\n")
        self.write("README.md")
        self.assertEqual(cpr._check_links(self.root, self.root / "a/README.md"), [])

    def test_missing_link_fails(self) -> None:
        readme = self.write("a/README.md", "[x](gone.md)\n")
        self.assertEqual(
            cpr._check_links(self.root, readme),
            ["a/README.md: link gone.md does not exist"],
        )

    def test_escaping_link_fails(self) -> None:
        readme = self.write("a/README.md", "[x](../../outside.md)\n")
        self.assertEqual(
            cpr._check_links(self.root, readme),
            ["a/README.md: link ../../outside.md leaves the repository"],
        )

    def test_scheme_and_anchor_links_skipped(self) -> None:
        readme = self.write("a/README.md", "[x](https://e.org) [y](#top)\n")
        self.assertEqual(cpr._check_links(self.root, readme), [])


def headings_msg(project: str, found: list[str]) -> str:
    return (
        f"{project}/README.md: ## headings differ: "
        f"expected {list(cpr.PROJECT_HEADINGS)}, found {found}"
    )


class ProjectCase(RepoCase):
    """One-project fixture `euclid`; `bad` is the README text after an edit."""

    def setUp(self) -> None:
        super().setUp()
        self.project("euclid")

    def findings(self) -> list[str]:
        return cpr.check_project(self.root, "euclid")


class HeadingTests(ProjectCase):
    def test_good_readme_passes(self) -> None:
        self.assertEqual(self.findings(), [])

    def test_missing_readme_is_left_to_the_list_check(self) -> None:
        (self.root / "euclid/README.md").unlink()
        self.assertEqual(self.findings(), [])

    def test_swapped_headings_fail(self) -> None:
        self.edit("euclid/README.md", "## Axioms", "## Axioms TMP")
        self.edit("euclid/README.md", "## Quick start", "## Axioms")
        self.edit("euclid/README.md", "## Axioms TMP", "## Quick start")
        found: list[str] = list(cpr.PROJECT_HEADINGS)
        found[1], found[4] = found[4], found[1]
        self.assertEqual(self.findings(), [headings_msg("euclid", found)])

    def test_missing_heading_fails(self) -> None:
        self.edit("euclid/README.md", "## Build and test\n", "")
        found = [h for h in cpr.PROJECT_HEADINGS if h != "Build and test"]
        self.assertEqual(self.findings(), [headings_msg("euclid", found)])

    def test_extra_heading_fails(self) -> None:
        self.edit("euclid/README.md", "## References", "## Extra\n\n## References")
        found = [*cpr.PROJECT_HEADINGS[:-1], "Extra", "References"]
        self.assertEqual(self.findings(), [headings_msg("euclid", found)])

    def test_heading_in_a_code_fence_is_not_a_heading(self) -> None:
        self.edit("euclid/README.md", "## Axioms", "```\n## Extra\n```\n\n## Axioms")
        self.assertEqual(self.findings(), [])

    def test_required_subheadings_constant(self) -> None:
        self.assertEqual(
            cpr.REQUIRED_SUBHEADINGS,
            {
                "The mathematics": "What it rests on",
                "The proof in Lean": "From math to Lean",
            },
        )

    def test_missing_rests_on_fails(self) -> None:
        self.edit("euclid/README.md", "### What it rests on\n\n", "")
        self.assertEqual(
            self.findings(),
            ["euclid/README.md: missing ### What it rests on under ## The mathematics"],
        )

    def test_rests_on_under_the_wrong_section_fails(self) -> None:
        self.edit("euclid/README.md", "### What it rests on\n\n", "")
        self.edit(
            "euclid/README.md", "## Axioms\n", "## Axioms\n\n### What it rests on\n"
        )
        self.assertEqual(
            self.findings(),
            ["euclid/README.md: missing ### What it rests on under ## The mathematics"],
        )

    def test_missing_from_math_to_lean_fails_with_empty_table(self) -> None:
        text = (self.root / "euclid/README.md").read_text(encoding="utf-8")
        start = text.index("### From math to Lean")
        end = text.index("## Axioms")
        self.write("euclid/README.md", text[:start] + text[end:])
        self.assertEqual(
            self.findings(),
            [
                (
                    "euclid/README.md: missing ### From math to Lean under "
                    "## The proof in Lean"
                ),
                "euclid/README.md: From math to Lean table cites no Lean declaration",
            ],
        )

    def test_subheading_findings_follow_heading_findings(self) -> None:
        self.edit(
            "euclid/README.md", "## The mathematics\n\n### What it rests on\n", ""
        )
        found = [h for h in cpr.PROJECT_HEADINGS if h != "The mathematics"]
        self.assertEqual(self.findings(), [headings_msg("euclid", found)])


class EmptySectionSubheadingTests(ProjectCase):
    """A parent `##` with a zero-line body still needs its required `###`."""

    def test_empty_mathematics_section_needs_rests_on(self) -> None:
        self.edit(
            "euclid/README.md",
            "## The mathematics\n\n### What it rests on\n\n",
            "## The mathematics\n",
        )
        self.assertEqual(
            self.findings(),
            ["euclid/README.md: missing ### What it rests on under ## The mathematics"],
        )

    def test_empty_proof_section_needs_from_math_to_lean(self) -> None:
        text = (self.root / "euclid/README.md").read_text(encoding="utf-8")
        start = text.index("## The proof in Lean\n")
        end = text.index("## Axioms")
        self.write(
            "euclid/README.md",
            text[:start] + "## The proof in Lean\n" + text[end:],
        )
        self.assertEqual(
            self.findings(),
            [
                (
                    "euclid/README.md: missing ### From math to Lean under "
                    "## The proof in Lean"
                ),
                "euclid/README.md: From math to Lean table cites no Lean declaration",
            ],
        )

    def test_absent_parent_section_is_left_to_the_heading_finding(self) -> None:
        self.edit(
            "euclid/README.md",
            "## The mathematics\n\n### What it rests on\n\n",
            "",
        )
        found = [h for h in cpr.PROJECT_HEADINGS if h != "The mathematics"]
        self.assertEqual(self.findings(), [headings_msg("euclid", found)])


class BadgeTests(ProjectCase):
    missing = "euclid/README.md: CI badge for euclid missing before first ##"

    def badge(self) -> str:
        return BADGE_URL.format(p="euclid")

    def test_badge_present_passes(self) -> None:
        self.assertEqual(self.findings(), [])

    def test_missing_badge_fails(self) -> None:
        self.edit(
            "euclid/README.md",
            f"[![CI]({self.badge()})](https://github.com/brujack/math-proofs/actions)\n",
            "",
        )
        self.assertEqual(self.findings(), [self.missing])

    def test_badge_after_first_section_fails(self) -> None:
        line = f"![CI]({self.badge()})"
        self.edit("euclid/README.md", line, "")
        self.edit("euclid/README.md", "## Axioms\n", f"## Axioms\n\n{line}\n")
        self.assertEqual(self.findings(), [self.missing])

    def test_other_projects_badge_fails(self) -> None:
        self.edit("euclid/README.md", "workflows/euclid.yml", "workflows/other.yml")
        self.assertEqual(self.findings(), [self.missing])

    def test_badge_without_pull_request_event_fails(self) -> None:
        self.edit("euclid/README.md", "?event=pull_request", "")
        self.assertEqual(self.findings(), [self.missing])

    def test_link_that_is_not_an_image_fails(self) -> None:
        self.edit("euclid/README.md", "![CI](", "[CI](")
        self.assertEqual(self.findings(), [self.missing])

    def test_lookalike_project_workflow_fails(self) -> None:
        self.edit("euclid/README.md", "workflows/euclid.yml", "workflows/euclid.ymlx")
        self.assertEqual(self.findings(), [self.missing])


class ReferenceTests(ProjectCase):
    def refs(self, *entries: str) -> None:
        self.edit(
            "euclid/README.md",
            "- A paper, https://doi.org/10.1234/example\n",
            "".join(f"{e}\n" for e in entries),
        )

    def test_each_identifier_kind_passes(self) -> None:
        for entry in (
            "- OEIS A000040",
            "- doi:10.1234/abc",
            "- arXiv:2101.00001",
            "- ISBN 9780521719155",
        ):
            with self.subTest(entry=entry):
                self.refs(entry)
                self.assertEqual(self.findings(), [])
                self.edit(
                    "euclid/README.md",
                    f"{entry}\n",
                    "- A paper, https://doi.org/10.1234/example\n",
                )

    def test_entry_without_identifier_fails(self) -> None:
        self.refs("- Some book")
        self.assertEqual(
            self.findings(),
            [
                (
                    "euclid/README.md: reference without an OEIS, DOI, arXiv or ISBN "
                    "identifier: - Some book"
                )
            ],
        )

    def test_every_entry_is_checked(self) -> None:
        self.refs("- OEIS A000040", "- Some book", "- Other book")
        self.assertEqual(
            self.findings(),
            [
                (
                    "euclid/README.md: reference without an OEIS, DOI, arXiv or ISBN "
                    "identifier: - Some book"
                ),
                (
                    "euclid/README.md: reference without an OEIS, DOI, arXiv or ISBN "
                    "identifier: - Other book"
                ),
            ],
        )

    def test_not_applicable_marker_passes(self) -> None:
        self.refs("Not applicable: none")
        self.assertEqual(self.findings(), [])

    def test_empty_section_passes(self) -> None:
        self.refs()
        self.assertEqual(self.findings(), [])


class ProjectLinkTests(ProjectCase):
    def test_broken_link_fails(self) -> None:
        self.edit("euclid/README.md", "A summary.", "A [summary](gone.md).")
        self.assertEqual(
            self.findings(), ["euclid/README.md: link gone.md does not exist"]
        )

    def test_resolving_link_passes(self) -> None:
        self.write("euclid/other.md", "x\n")
        self.edit("euclid/README.md", "A summary.", "A [summary](other.md#top).")
        self.assertEqual(self.findings(), [])

    def test_link_leaving_the_repository_fails(self) -> None:
        self.edit("euclid/README.md", "A summary.", "A [s](../../outside.md).")
        self.assertEqual(
            self.findings(),
            ["euclid/README.md: link ../../outside.md leaves the repository"],
        )

    def test_reference_style_definition_is_checked(self) -> None:
        self.edit(
            "euclid/README.md", "A summary. Back", "A summary.\n\n[r]: nope.md\n\nBack"
        )
        self.assertEqual(
            self.findings(), ["euclid/README.md: link nope.md does not exist"]
        )

    def test_footnote_and_scheme_links_pass(self) -> None:
        self.edit(
            "euclid/README.md",
            "A summary.",
            "A [s](https://e.org) [t](#top).\n\n[^1]: nope.md",
        )
        self.assertEqual(self.findings(), [])

    def test_link_in_a_code_fence_is_not_checked(self) -> None:
        self.edit(
            "euclid/README.md", "A summary.", "```\n[x](gone.md)\n```\n\nA summary."
        )
        self.assertEqual(self.findings(), [])

    def test_existing_target_outside_repo_fails_as_leaving(self) -> None:
        self.write("../outside-x.md", "x\n")
        self.addCleanup((self.root.parent / "outside-x.md").unlink)
        self.edit("euclid/README.md", "A summary.", "A [s](../../outside-x.md).")
        self.assertEqual(
            self.findings(),
            ["euclid/README.md: link ../../outside-x.md leaves the repository"],
        )


def cell_msg(cell: str) -> str:
    return (
        "euclid/README.md: From math to Lean cell is neither — nor "
        f"`<path>:<Name>`: {cell}"
    )


NO_DECLARATION = "euclid/README.md: From math to Lean table cites no Lean declaration"


class CellGrammarTests(ProjectCase):
    def lean_cell(self, cell: str) -> None:
        self.edit("euclid/README.md", "`Euclid.lean:Euclid.thm`", cell)

    def test_good_cell_passes(self) -> None:
        self.assertEqual(self.findings(), [])

    def test_bad_cells_fail_with_the_cell_text(self) -> None:
        for cell in (
            "Euclid.thm",
            "-",
            "`Euclid.thm`",
            "`Euclid.lean`",
            "`Euclid.txt:Euclid.thm`",
            "`Euclid.lean:1x`",
            "`Euclid.lean:Euclid.`",
            "`Euclid.lean:Euclid..thm`",
            "`Euclid.lean:Euclid.thm` `Euclid.lean:Euclid.thm`",
            "see `Euclid.lean:Euclid.thm`",
            "`Euclid.lean:Euclid.thm` extra",
            "` Euclid.lean:Euclid.thm`",
            "`Euclid.lean:Euclid.thm `",
            "",
        ):
            with self.subTest(cell=cell):
                self.lean_cell(cell)
                self.assertEqual(self.findings(), [cell_msg(cell)])
                self.write("euclid/README.md", good_readme("euclid"))

    def test_bad_cell_beside_a_good_cell_is_only_the_bad_finding(self) -> None:
        self.edit(
            "euclid/README.md",
            "| 1 | The theorem |",
            "| 0 | x | bare |\n| 1 | The theorem |",
        )
        self.assertEqual(self.findings(), [cell_msg("bare")])

    def test_dotted_primed_and_unicode_names_pass(self) -> None:
        self.write("euclid/Sub/Deep.lean")
        for cell in (
            "`Sub/Deep.lean:Euclid.Sub.thm'`",
            "`Euclid.lean:_root_.thm`",
            "`Euclid.lean:Nat.sq_le₂`",
        ):
            with self.subTest(cell=cell):
                self.lean_cell(cell)
                self.assertEqual(self.findings(), [])
                self.write("euclid/README.md", good_readme("euclid"))

    def test_dash_beside_a_lean_cell_passes(self) -> None:
        self.edit(
            "euclid/README.md",
            "| 1 | The theorem |",
            f"| 0 | x | {cpr.DASH} |\n| 1 | The theorem |",
        )
        self.assertEqual(self.findings(), [])

    def test_hyphen_is_not_the_dash(self) -> None:
        self.edit(
            "euclid/README.md",
            "| 1 | The theorem |",
            "| 0 | x | - |\n| 1 | The theorem |",
        )
        self.assertEqual(self.findings(), [cell_msg("-")])

    def test_all_dash_table_cites_nothing(self) -> None:
        self.lean_cell(cpr.DASH)
        self.assertEqual(self.findings(), [NO_DECLARATION])

    def test_header_only_table_cites_nothing(self) -> None:
        self.edit(
            "euclid/README.md", "| 1 | The theorem | `Euclid.lean:Euclid.thm` |\n", ""
        )
        self.assertEqual(self.findings(), [NO_DECLARATION])

    def test_heading_without_a_table_cites_nothing(self) -> None:
        text = (self.root / "euclid/README.md").read_text(encoding="utf-8")
        start = text.index("| Step")
        end = text.index("## Axioms")
        self.write("euclid/README.md", text[:start] + "\n" + text[end:])
        self.assertEqual(self.findings(), [NO_DECLARATION])

    def test_wrong_header_columns_fail(self) -> None:
        self.edit(
            "euclid/README.md",
            "| Step | Mathematics | Lean |",
            "| Step | Maths | Lean |",
        )
        self.assertEqual(
            self.findings(),
            [
                "euclid/README.md: From math to Lean table header is not Step | Mathematics | Lean"
            ],
        )

    def test_row_with_wrong_cell_count_fails(self) -> None:
        self.edit(
            "euclid/README.md",
            "| 1 | The theorem |",
            "| 0 | x | `Euclid.lean:Euclid.a` | extra |\n| 1 | The theorem |",
        )
        self.assertEqual(
            self.findings(),
            [
                (
                    "euclid/README.md: From math to Lean row has 4 cells, expected 3: "
                    "| 0 | x | `Euclid.lean:Euclid.a` | extra |"
                )
            ],
        )

    def test_mathematics_column_is_not_graded(self) -> None:
        self.edit("euclid/README.md", "The theorem", "`bare` text")
        self.assertEqual(self.findings(), [])


class CellPathTests(ProjectCase):
    def lean_cell(self, cell: str) -> None:
        self.edit("euclid/README.md", "`Euclid.lean:Euclid.thm`", cell)

    def not_a_file(self, path: str) -> str:
        return (
            f"euclid/README.md: From math to Lean cell path {path} "
            "is not a file under euclid/"
        )

    def test_existing_nested_path_passes(self) -> None:
        self.write("euclid/Euclid/Basic.lean")
        self.lean_cell("`Euclid/Basic.lean:Euclid.Basic.thm`")
        self.assertEqual(self.findings(), [])

    def test_missing_path_fails(self) -> None:
        self.lean_cell("`Gone.lean:Euclid.thm`")
        self.assertEqual(self.findings(), [self.not_a_file("Gone.lean")])

    def test_path_resolves_against_the_project_not_the_root(self) -> None:
        self.write("Elsewhere.lean")
        self.lean_cell("`Elsewhere.lean:Euclid.thm`")
        self.assertEqual(self.findings(), [self.not_a_file("Elsewhere.lean")])

    def test_path_escaping_the_project_fails(self) -> None:
        self.write("other/X.lean")
        self.lean_cell("`../other/X.lean:Other.thm`")
        self.assertEqual(self.findings(), [self.not_a_file("../other/X.lean")])

    def test_directory_named_like_a_lean_file_fails(self) -> None:
        (self.root / "euclid/Dir.lean").mkdir()
        self.lean_cell("`Dir.lean:Euclid.thm`")
        self.assertEqual(self.findings(), [self.not_a_file("Dir.lean")])

    def test_every_bad_path_is_reported(self) -> None:
        self.edit(
            "euclid/README.md",
            "| 1 | The theorem |",
            "| 0 | x | `A.lean:A.t` |\n| 1 | The theorem |",
        )
        self.lean_cell("`B.lean:B.t`")
        self.assertEqual(
            self.findings(), [self.not_a_file("A.lean"), self.not_a_file("B.lean")]
        )


class CellsTests(ProjectCase):
    def test_returns_path_and_name(self) -> None:
        self.assertEqual(
            cpr.cells(self.root, "euclid"), [("Euclid.lean", "Euclid.thm")]
        )

    def test_table_order_and_dashes_skipped(self) -> None:
        self.edit(
            "euclid/README.md",
            "| 1 | The theorem |",
            f"| 0 | a | `B.lean:B.t` |\n| 0 | b | {cpr.DASH} |\n| 1 | The theorem |",
        )
        self.assertEqual(
            cpr.cells(self.root, "euclid"),
            [("B.lean", "B.t"), ("Euclid.lean", "Euclid.thm")],
        )

    def test_malformed_cells_are_not_returned(self) -> None:
        self.edit("euclid/README.md", "`Euclid.lean:Euclid.thm`", "bare")
        self.assertEqual(cpr.cells(self.root, "euclid"), [])

    def test_missing_readme_has_no_cells(self) -> None:
        (self.root / "euclid/README.md").unlink()
        self.assertEqual(cpr.cells(self.root, "euclid"), [])

    def test_no_table_has_no_cells(self) -> None:
        self.write("euclid/README.md", "# euclid\n")
        self.assertEqual(cpr.cells(self.root, "euclid"), [])


class RootLinkRuleTests(ProjectCase):
    missing = "euclid/README.md: no link to ../README.md"

    def test_link_before_first_section_passes(self) -> None:
        self.assertEqual(self.findings(), [])

    def test_missing_link_fails(self) -> None:
        self.edit("euclid/README.md", " Back to the [root](../README.md).", "")
        self.assertEqual(self.findings(), [self.missing])

    def test_anchor_on_the_link_still_counts(self) -> None:
        self.edit("euclid/README.md", "(../README.md)", "(../README.md#top)")
        self.assertEqual(self.findings(), [])

    def test_link_after_the_first_section_does_not_count(self) -> None:
        self.edit("euclid/README.md", " Back to the [root](../README.md).", "")
        self.edit(
            "euclid/README.md", "## Axioms\n", "## Axioms\n\n[root](../README.md)\n"
        )
        self.assertEqual(self.findings(), [self.missing])

    def test_other_target_does_not_count(self) -> None:
        self.write("euclid/README2.md")
        self.edit("euclid/README.md", "(../README.md)", "(README2.md)")
        self.assertEqual(self.findings(), [self.missing])

    def test_lookalike_target_does_not_count(self) -> None:
        self.write("README.mdx")
        self.edit("euclid/README.md", "(../README.md)", "(../README.mdx)")
        self.assertEqual(self.findings(), [self.missing])

    def test_link_in_a_code_fence_does_not_count(self) -> None:
        self.edit(
            "euclid/README.md",
            " Back to the [root](../README.md).",
            "\n\n```\n[root](../README.md)\n```",
        )
        self.assertEqual(self.findings(), [self.missing])


class UnicodeCellAndContainmentTests(ProjectCase):
    def lean_cell(self, cell: str) -> None:
        self.edit("euclid/README.md", "`Euclid.lean:Euclid.thm`", cell)

    def test_unicode_letter_start_passes(self) -> None:
        self.lean_cell("`Euclid.lean:Foo.\u03c6`")
        self.assertEqual(self.findings(), [])

    def test_unicode_letter_first_segment_passes(self) -> None:
        self.lean_cell("`Euclid.lean:\u03c6.thm`")
        self.assertEqual(self.findings(), [])

    def test_digit_start_fails(self) -> None:
        self.lean_cell("`Euclid.lean:Foo.1x`")
        self.assertEqual(self.findings(), [cell_msg("`Euclid.lean:Foo.1x`")])

    def test_unicode_digit_start_fails(self) -> None:
        cell = "`Euclid.lean:Foo.\u0661x`"
        self.lean_cell(cell)
        self.assertEqual(self.findings(), [cell_msg(cell)])

    def test_absolute_path_is_a_finding(self) -> None:
        target = self.write("other/X.lean")
        self.lean_cell(f"`{target}:Other.thm`")
        self.assertEqual(
            self.findings(),
            [
                (
                    "euclid/README.md: From math to Lean cell path "
                    f"{target} is not a file under euclid/"
                )
            ],
        )

    def test_symlink_out_of_the_project_is_a_finding(self) -> None:
        target = self.write("other/X.lean")
        (self.root / "euclid/Link.lean").symlink_to(target)
        self.lean_cell("`Link.lean:Other.thm`")
        self.assertEqual(
            self.findings(),
            [
                (
                    "euclid/README.md: From math to Lean cell path Link.lean "
                    "is not a file under euclid/"
                )
            ],
        )

    def test_symlink_inside_the_project_passes(self) -> None:
        (self.root / "euclid/Link.lean").symlink_to(self.root / "euclid/Euclid.lean")
        self.lean_cell("`Link.lean:Euclid.thm`")
        self.assertEqual(self.findings(), [])


class ReferenceBoundaryTests(ProjectCase):
    def refs(self, entry: str) -> None:
        self.edit(
            "euclid/README.md",
            "- A paper, https://doi.org/10.1234/example\n",
            f"{entry}\n",
        )

    def no_id(self, entry: str) -> str:
        return (
            "euclid/README.md: reference without an OEIS, DOI, arXiv or ISBN "
            f"identifier: {entry}"
        )

    def test_a_number_inside_a_longer_token_is_not_an_id(self) -> None:
        for entry in ("- xA000040", "- A0000401", "- A00004"):
            with self.subTest(entry=entry):
                self.refs(entry)
                self.assertEqual(self.findings(), [self.no_id(entry)])
                self.write("euclid/README.md", good_readme("euclid"))

    def test_doi_prefix_needs_its_slash(self) -> None:
        self.refs("- doi 10.1234")
        self.assertEqual(self.findings(), [self.no_id("- doi 10.1234")])


class DocsDriftTests(RepoCase):
    """The root README and the ADR index list every ADR; AGENTS.md mirrors CLAUDE.md."""

    CLAUDE = "# math-proofs — Claude Code Instructions\n\n## Layout\n\nscripts/a.py\n"
    AGENTS = (
        "# math-proofs — Agent Instructions\n\n"
        "<!-- Mirrors CLAUDE.md. Keep in sync. -->\n\n## Layout\n\nscripts/a.py\n"
    )

    def adr(self, name: str, *listed_in: str) -> None:
        self.write(f"docs/adr/{name}", "# ADR\n")
        for rel, link in (
            ("README.md", f"docs/adr/{name}"),
            ("docs/adr/README.md", name),
        ):
            path = self.root / rel
            text = path.read_text(encoding="utf-8") if path.is_file() else ""
            heading = "## Architectural Decisions\n\n"
            if rel == "README.md" and heading not in text:
                text += heading
            if rel in listed_in:
                text += f"- [ADR]({link}): text.\n"
            self.write(rel, text)

    def test_listed_adrs_are_clean(self) -> None:
        self.adr("0001-a.md", "README.md", "docs/adr/README.md")
        self.adr("0002-b.md", "README.md", "docs/adr/README.md")
        self.assertEqual(cpr.check_docs_drift(self.root), [])

    def test_adr_missing_from_either_list(self) -> None:
        self.adr("0001-a.md", "README.md", "docs/adr/README.md")
        self.adr("0002-b.md", "docs/adr/README.md")
        self.adr("0003-c.md", "README.md")
        self.assertEqual(
            cpr.check_docs_drift(self.root),
            [
                (
                    "README.md: ## Architectural Decisions does not link "
                    "docs/adr/0002-b.md"
                ),
                "docs/adr/README.md: does not link 0003-c.md",
            ],
        )

    def test_adr_linked_in_another_section_does_not_count(self) -> None:
        self.write("docs/adr/0001-a.md", "# ADR\n")
        self.write("docs/adr/README.md", "[x](0001-a.md)\n")
        self.write(
            "README.md",
            "## Audits\n\n[x](docs/adr/0001-a.md)\n\n## Architectural Decisions\n",
        )
        self.assertEqual(
            cpr.check_docs_drift(self.root),
            [
                (
                    "README.md: ## Architectural Decisions does not link "
                    "docs/adr/0001-a.md"
                )
            ],
        )

    def adr_links(self, readme: str, index: str) -> list[str]:
        self.write("docs/adr/0001-a.md", "# ADR\n")
        self.write("README.md", f"## Architectural Decisions\n\n{readme}\n")
        self.write("docs/adr/README.md", f"{index}\n")
        return cpr.check_docs_drift(self.root)

    def test_every_live_link_form_counts(self) -> None:
        cases = (
            ("anchor", "[a](docs/adr/0001-a.md#context)", "[a](0001-a.md#context)"),
            ("dot slash", "[a](./docs/adr/0001-a.md)", "[a](./0001-a.md)"),
            ("definition", "[a][1]\n\n[1]: docs/adr/0001-a.md", "[1]: 0001-a.md"),
        )
        for label, readme, index in cases:
            with self.subTest(label):
                self.assertEqual(self.adr_links(readme, index), [])

    def test_a_link_no_reader_sees_does_not_count(self) -> None:
        cases = (
            ("fence", "```\n{}\n```"),
            ("comment", "<!-- {} -->"),
            ("comment over lines", "<!--\n{}\n-->"),
            ("comment never closed", "<!-- {}"),
        )
        for label, form in cases:
            with self.subTest(label):
                findings = self.adr_links(
                    form.format("[a](docs/adr/0001-a.md)"),
                    form.format("[a](0001-a.md)"),
                )
                self.assertEqual(len(findings), 2, findings)

    def test_a_commented_out_section_does_not_count(self) -> None:
        self.adr_links("[a](docs/adr/0001-a.md)", "[a](0001-a.md)")
        section = (self.root / "README.md").read_text(encoding="utf-8")
        self.write("README.md", f"<!--\n{section}-->\n")
        self.assertEqual(
            cpr.check_docs_drift(self.root),
            ["README.md: ## Architectural Decisions does not link docs/adr/0001-a.md"],
        )

    def test_index_link_to_no_file(self) -> None:
        self.assertEqual(
            self.adr_links(
                "[a](docs/adr/0001-a.md)", "[a](0001-a.md) [b](0009-nope.md)"
            ),
            ["docs/adr/README.md: link 0009-nope.md does not exist"],
        )

    def test_adrs_with_no_readme_at_all(self) -> None:
        self.write("docs/adr/0001-a.md", "# ADR\n")
        self.assertEqual(len(cpr.check_docs_drift(self.root)), 2)

    def test_exact_mirror_is_clean(self) -> None:
        self.write("CLAUDE.md", self.CLAUDE)
        self.write("AGENTS.md", self.AGENTS)
        self.assertEqual(cpr.check_docs_drift(self.root), [])

    def test_mirror_differences_name_the_first_line(self) -> None:
        self.write("CLAUDE.md", self.CLAUDE + "last\n")
        cases = (
            ("missing last line", self.AGENTS, 8),
            ("changed line", self.AGENTS.replace("a.py", "b.py") + "last\n", 7),
            ("extra line", self.AGENTS + "last\nmore\n", 9),
            ("header", self.AGENTS.replace("Keep in sync", "Old") + "last\n", 3),
            ("empty", "", 1),
        )
        for label, text, line in cases:
            with self.subTest(label):
                self.write("AGENTS.md", text)
                findings = cpr.check_docs_drift(self.root)
                self.assertEqual(len(findings), 1)
                self.assertTrue(
                    findings[0].startswith(
                        f"AGENTS.md:{line}: does not mirror CLAUDE.md"
                    ),
                    findings[0],
                )

    def test_one_of_the_two_files_missing(self) -> None:
        self.write("CLAUDE.md", self.CLAUDE)
        self.assertEqual(
            cpr.check_docs_drift(self.root), ["AGENTS.md is missing beside CLAUDE.md"]
        )
        (self.root / "CLAUDE.md").unlink()
        self.write("AGENTS.md", self.AGENTS)
        self.assertEqual(
            cpr.check_docs_drift(self.root), ["CLAUDE.md is missing beside AGENTS.md"]
        )

    def test_stage_1_reports_the_drift(self) -> None:
        self.write("CLAUDE.md", self.CLAUDE)
        proc = subprocess.run(
            [sys.executable, cpr.__file__, "--root", str(self.root), "--stage", "1"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn(
            "AGENTS.md is missing beside CLAUDE.md", proc.stdout + proc.stderr
        )

    def test_this_repo_is_clean(self) -> None:
        for name in ("CLAUDE.md", "AGENTS.md", "docs/adr/README.md"):
            self.assertTrue((REPO_ROOT / name).is_file(), name)
        self.assertGreaterEqual(
            len(list((REPO_ROOT / "docs" / "adr").glob("0*.md"))), 8
        )
        self.assertEqual(cpr.check_docs_drift(REPO_ROOT), [])


class RootTests(RepoCase):
    def findings(self) -> list[str]:
        return cpr.check_root(self.root)

    def test_rows_match_projects(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        self.assertEqual(self.findings(), [])

    def test_empty_projects_section_with_no_projects_passes(self) -> None:
        self.write("README.md", root_readme([]))
        self.assertEqual(self.findings(), [])

    def test_missing_root_readme_fails(self) -> None:
        self.assertEqual(self.findings(), ["README.md is missing"])

    def test_wrong_heading_order_fails(self) -> None:
        self.write("README.md", root_readme([]))
        self.edit("README.md", "## License", "## Licence")
        self.assertEqual(
            self.findings(),
            [
                (
                    f"README.md: ## headings differ: expected {list(cpr.ROOT_HEADINGS)}, "
                    f"found {[*cpr.ROOT_HEADINGS[:-1], 'Licence']}"
                )
            ],
        )

    def audit(self, family: str) -> None:
        self.write(f"audits/{family}/audit.json", "{}\n")

    def test_audit_rows_match_families(self) -> None:
        self.audit("beal-385")
        self.audit("other-1")
        self.write("audits/patches/x.patch", "")
        self.write("README.md", root_readme([], ("beal-385", "other-1")))
        self.assertEqual(self.findings(), [])

    def test_family_without_row_fails(self) -> None:
        self.audit("beal-385")
        self.write("README.md", root_readme([]))
        self.assertEqual(
            self.findings(), ["README.md: audit beal-385 has no row under ## Audits"]
        )

    def test_row_for_unknown_family_fails(self) -> None:
        self.write("README.md", root_readme([], ("beal-385",)))
        self.assertEqual(
            self.findings(), ["README.md: ## Audits row names unknown audit beal-385"]
        )

    def test_duplicate_audit_row_fails(self) -> None:
        self.audit("beal-385")
        self.write("README.md", root_readme([], ("beal-385", "beal-385")))
        self.assertEqual(
            self.findings(),
            ["README.md: audit beal-385 has more than one row under ## Audits"],
        )

    def test_audit_row_without_site_link_fails(self) -> None:
        self.audit("beal-385")
        self.write("README.md", root_readme([], ("beal-385",)))
        self.edit(
            "README.md", f"]({SITE_URL}beal-385/)", "](https://example.org/beal-385/)"
        )
        self.assertEqual(
            self.findings(),
            [
                (
                    "README.md: ## Audits row has no "
                    f"{SITE_URL}<family>/ link: [beal-385](https://example.org/beal-385/)"
                ),
                "README.md: audit beal-385 has no row under ## Audits",
            ],
        )

    def test_site_url_outside_the_link_target_is_not_a_link(self) -> None:
        self.audit("beal-385")
        for cell in (
            f"[a](https://evil.example/?u={SITE_URL}beal-385/)",
            f"beal-385 {SITE_URL}beal-385/",
            f"[beal-385]({SITE_URL}beal-385/extra)",
        ):
            with self.subTest(cell=cell):
                self.write("README.md", root_readme([], ("beal-385",)))
                self.edit("README.md", f"[beal-385]({SITE_URL}beal-385/)", cell)
                self.assertEqual(
                    self.findings(),
                    [
                        (
                            "README.md: ## Audits row has no "
                            f"{SITE_URL}<family>/ link: {cell}"
                        ),
                        "README.md: audit beal-385 has no row under ## Audits",
                    ],
                )

    def test_audit_table_header_is_fixed(self) -> None:
        self.write("README.md", root_readme([]))
        self.edit("README.md", "| Audit | Proof | Verdict |", "| Audit | Proof |")
        self.assertEqual(
            self.findings(),
            ["README.md: ## Audits table header is not Audit | Proof | Verdict"],
        )

    def test_project_table_under_audits_is_not_a_project_row(self) -> None:
        self.project("euclid")
        text = (self.root / "README.md").read_text(encoding="utf-8")
        row = root_row("euclid") + "\n"
        moved = text.replace(row, "").replace(
            "| Audit | Proof | Verdict |\n|---|---|---|\n",
            "| Audit | Proof | Verdict |\n|---|---|---|\n" + row,
        )
        self.write("README.md", moved)
        self.assertIn(
            "README.md: project euclid has no row under ## Proofs", self.findings()
        )

    def test_root_headings_constant(self) -> None:
        self.assertEqual(
            cpr.ROOT_HEADINGS,
            (
                "Proofs",
                "Audits",
                "Quick Reference",
                "Development Setup",
                "Architectural Decisions",
                "License",
            ),
        )

    def test_row_for_an_undeclared_project_fails(self) -> None:
        self.project("euclid")
        self.write("ghost/README.md")
        self.edit(
            "README.md",
            root_row("euclid"),
            f"{root_row('euclid')}\n{root_row('ghost')}",
        )
        self.assertEqual(
            self.findings(), ["README.md: row names undeclared project ghost"]
        )

    def test_declared_project_without_a_row_fails(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        self.edit("README.md", root_row("fermat-little") + "\n", "")
        self.assertEqual(
            self.findings(),
            ["README.md: project fermat-little has no row under ## Proofs"],
        )

    def test_duplicate_row_fails(self) -> None:
        self.project("euclid")
        self.edit(
            "README.md",
            root_row("euclid"),
            f"{root_row('euclid')}\n{root_row('euclid')}",
        )
        self.assertEqual(
            self.findings(),
            ["README.md: project euclid has more than one row under ## Proofs"],
        )

    def test_row_naming_a_project_in_another_section_does_not_count(self) -> None:
        self.project("euclid")
        self.write("ghost/README.md")
        self.edit(
            "README.md",
            "## Quick Reference\n",
            f"## Quick Reference\n\n| a | b | c |\n|---|---|---|\n{root_row('ghost')}\n",
        )
        self.assertEqual(self.findings(), [])

    def test_row_in_the_wrong_section_is_not_a_row(self) -> None:
        self.project("euclid")
        self.edit("README.md", root_row("euclid") + "\n", "")
        self.edit(
            "README.md",
            "## Quick Reference\n",
            f"## Quick Reference\n\n| a | b | c |\n|---|---|---|\n{root_row('euclid')}\n",
        )
        self.assertEqual(
            self.findings(), ["README.md: project euclid has no row under ## Proofs"]
        )

    def test_project_cell_without_link_fails(self) -> None:
        self.project("euclid")
        self.edit("README.md", "[euclid](euclid/README.md)", "euclid")
        self.assertEqual(
            self.findings(),
            [
                "README.md: ## Proofs row has no <project>/README.md link: euclid",
                "README.md: project euclid has no row under ## Proofs",
            ],
        )

    def test_lookalike_link_is_not_the_project_link(self) -> None:
        self.project("euclid")
        self.write("euclid/README.mdx")
        self.edit("README.md", "(euclid/README.md)", "(euclid/README.mdx)")
        self.assertEqual(
            self.findings(),
            [
                (
                    "README.md: ## Proofs row has no <project>/README.md link: "
                    "[euclid](euclid/README.mdx)"
                ),
                "README.md: project euclid has no row under ## Proofs",
            ],
        )

    def test_nested_link_is_not_the_project_link(self) -> None:
        self.project("euclid")
        self.write("euclid/sub/README.md")
        self.edit("README.md", "(euclid/README.md)", "(euclid/sub/README.md)")
        self.assertEqual(
            self.findings(),
            [
                (
                    "README.md: ## Proofs row has no <project>/README.md link: "
                    "[euclid](euclid/sub/README.md)"
                ),
                "README.md: project euclid has no row under ## Proofs",
            ],
        )

    def test_anchor_on_the_project_link_still_counts(self) -> None:
        self.project("euclid")
        self.edit("README.md", "(euclid/README.md)", "(euclid/README.md#top)")
        self.assertEqual(self.findings(), [])

    def test_dot_slash_prefix_is_still_the_project_link(self) -> None:
        self.project("euclid")
        self.edit("README.md", "(euclid/README.md)", "(./euclid/README.md)")
        self.assertEqual(self.findings(), [])

    def test_dot_slash_with_anchor_is_still_the_project_link(self) -> None:
        self.project("euclid")
        self.edit("README.md", "(euclid/README.md)", "(./euclid/README.md#top)")
        self.assertEqual(self.findings(), [])

    def test_parent_prefix_is_not_the_project_link(self) -> None:
        self.project("euclid")
        self.edit("README.md", "(euclid/README.md)", "(../euclid/README.md)")
        self.assertEqual(
            self.findings()[0],
            "README.md: ## Proofs row has no <project>/README.md link: "
            "[euclid](../euclid/README.md)",
        )

    def test_wrong_table_header_fails(self) -> None:
        self.project("euclid")
        self.edit("README.md", "| Project | Theorem | CI |", "| Name | Theorem | CI |")
        self.assertEqual(
            self.findings(),
            ["README.md: ## Proofs table header is not Project | Theorem | CI"],
        )

    def test_table_outside_a_topic_fails(self) -> None:
        self.project("euclid")
        self.edit("README.md", "### Number theory\n\n", "")
        self.assertEqual(
            self.findings(),
            ["README.md: ## Proofs table is not under a ### topic heading"],
        )

    def test_broken_link_fails(self) -> None:
        self.project("euclid")
        self.edit("README.md", "## License", "## License\n\n[x](gone.md)")
        self.assertEqual(self.findings(), ["README.md: link gone.md does not exist"])

    def test_link_leaving_the_repository_fails(self) -> None:
        self.project("euclid")
        self.edit("README.md", "## License", "## License\n\n[x](../../README.md)")
        self.assertEqual(
            self.findings(),
            ["README.md: link ../../README.md leaves the repository"],
        )

    def test_github_relative_links_are_skipped(self) -> None:
        self.project("euclid")
        self.edit("README.md", "## License", "## License\n\n[x](../../issues)")
        self.assertEqual(self.findings(), [])

    def test_missing_project_readme_is_a_broken_row_link(self) -> None:
        self.project("euclid")
        (self.root / "euclid/README.md").unlink()
        self.assertEqual(
            self.findings(), ["README.md: link euclid/README.md does not exist"]
        )


def lean_with(*lines: str) -> str:
    return "\n".join(lines) + "\n"


class ImportCase(RepoCase):
    def setUp(self) -> None:
        super().setUp()
        self.project("euclid")
        self.project("fermat-little")

    def findings(self) -> list[str]:
        return cpr.check_project(self.root, "euclid")

    def src(self, text: str, rel: str = "euclid/Euclid.lean") -> None:
        self.write(rel, text)

    def cross(self, module: str, file: str = "Euclid.lean") -> str:
        return f"euclid/{file}: imports {module} from project fermat-little"


class CrossProjectImportTests(ImportCase):
    def test_every_form_fails(self) -> None:
        for form in (
            "import FermatLittle.Basic",
            "public import FermatLittle.Basic",
            "meta import FermatLittle.Basic",
            "private import FermatLittle.Basic",
            "import all FermatLittle.Basic",
            "public meta import FermatLittle.Basic",
            "private meta import all FermatLittle.Basic",
            "  import   FermatLittle.Basic",
        ):
            with self.subTest(form=form):
                self.src(lean_with("module", "", form, "", "def x := 1"))
                self.assertEqual(self.findings(), [self.cross("FermatLittle.Basic")])

    def test_guillemet_without_space_fails(self) -> None:
        for form in (
            "import\u00abFermatLittle\u00bb.Basic",
            "public import\u00abFermatLittle\u00bb.Basic",
            "import all\u00abFermatLittle\u00bb.Basic",
        ):
            with self.subTest(form=form):
                self.src(lean_with("module", form, "def x := 1"))
                self.assertEqual(
                    self.findings(), [self.cross("\u00abFermatLittle\u00bb.Basic")]
                )

    def test_unparsed_header_line_is_silent_outside_challenges(self) -> None:
        self.src(lean_with("import Mathlib\u2100", "import FermatLittle"))
        self.assertEqual(self.findings(), [])

    def test_the_library_module_itself_fails(self) -> None:
        self.src(lean_with("import FermatLittle"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle")])

    def test_own_project_and_mathlib_pass(self) -> None:
        self.src(
            lean_with(
                "module",
                "public import Mathlib.Data.Nat.Prime.Basic",
                "import Euclid.Basic",
                "import Lean",
                "import all Mathlib.Tactic",
            )
        )
        self.assertEqual(self.findings(), [])

    def test_lookalike_library_prefix_passes(self) -> None:
        self.src(lean_with("import FermatLittleExtra.X", "import Fermat"))
        self.assertEqual(self.findings(), [])

    def test_another_project_in_a_third_project(self) -> None:
        self.project("gauss")
        self.src(lean_with("import Gauss.Main"))
        self.assertEqual(
            self.findings(),
            ["euclid/Euclid.lean: imports Gauss.Main from project gauss"],
        )

    def test_nested_file_is_scanned_with_its_relative_path(self) -> None:
        self.src(lean_with("import FermatLittle.A"), "euclid/Euclid/Deep.lean")
        self.assertEqual(
            self.findings(), [self.cross("FermatLittle.A", "Euclid/Deep.lean")]
        )

    def test_every_import_and_file_is_reported_in_order(self) -> None:
        self.src(
            lean_with("import FermatLittle.A", "import Lean", "import FermatLittle.B")
        )
        self.src(lean_with("import FermatLittle.C"), "euclid/Euclid/Aa.lean")
        self.assertEqual(
            self.findings(),
            [
                self.cross("FermatLittle.C", "Euclid/Aa.lean"),
                self.cross("FermatLittle.A"),
                self.cross("FermatLittle.B"),
            ],
        )

    def test_hidden_directories_are_not_scanned(self) -> None:
        self.src(lean_with("import FermatLittle.A"), "euclid/.lake/Dep.lean")
        self.assertEqual(self.findings(), [])

    def test_other_projects_files_are_not_scanned(self) -> None:
        self.src(lean_with("import Euclid.A"), "fermat-little/FermatLittle.lean")
        self.assertEqual(self.findings(), [])

    def test_non_lean_files_are_not_scanned(self) -> None:
        self.src(lean_with("import FermatLittle.A"), "euclid/notes.md")
        self.assertEqual(self.findings(), [])

    def test_trailing_comment_after_an_import(self) -> None:
        self.src(lean_with("import FermatLittle.A -- why"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])


class ImportHeaderRegionTests(ImportCase):
    def test_comments_before_imports_do_not_end_the_header(self) -> None:
        for lead in (
            "-- a comment",
            "/- block -/",
            "/-! module doc -/",
            "/-- doc -/",
            "/- multi\nline\ncomment -/",
            "/- a /- nested -/ still comment -/",
            "/-! multi\nline -/\n\n-- more",
        ):
            with self.subTest(lead=lead):
                self.src(lean_with(lead, "module", "import FermatLittle.A"))
                self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_import_inside_a_leading_block_comment_is_not_an_import(self) -> None:
        self.src(lean_with("/-", "import FermatLittle.A", "-/", "import Lean"))
        self.assertEqual(self.findings(), [])

    def test_import_inside_a_nested_comment_is_not_an_import(self) -> None:
        self.src(lean_with("/- a /- b -/", "import FermatLittle.A", "-/"))
        self.assertEqual(self.findings(), [])

    def test_import_after_a_comment_on_the_same_line_is_scanned(self) -> None:
        self.src(lean_with("/- c -/ import FermatLittle.A"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_line_comment_naming_a_block_opener_does_not_open_one(self) -> None:
        self.src(lean_with("-- see /- here", "import FermatLittle.A"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_docstring_import_after_the_header_is_not_scanned(self) -> None:
        self.src(
            lean_with(
                "import Lean",
                "",
                "/-- Use `import FermatLittle.A` for this. -/",
                "def x := 1",
                "",
                "/-!",
                "import FermatLittle.B",
                "-/",
            )
        )
        self.assertEqual(self.findings(), [])

    def test_import_after_a_declaration_is_not_scanned(self) -> None:
        self.src(lean_with("import Lean", "def x := 1", "import FermatLittle.A"))
        self.assertEqual(self.findings(), [])

    def test_import_after_a_blank_run_of_lines_is_scanned(self) -> None:
        self.src("\n\n\n" + lean_with("import FermatLittle.A"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_import_word_inside_an_identifier_is_not_an_import(self) -> None:
        self.src(lean_with("importFermatLittle.A", "import Lean"))
        self.assertEqual(self.findings(), [])

    def test_empty_file_passes(self) -> None:
        self.src("")
        self.assertEqual(self.findings(), [])

    def test_unterminated_block_comment_passes(self) -> None:
        self.src(lean_with("/- never closed", "import FermatLittle.A"))
        self.assertEqual(self.findings(), [])


class ImportScannerBypassTests(ImportCase):
    def test_comment_closed_by_dash_dash_slash_does_not_hide_imports(self) -> None:
        self.src(lean_with("/- x --/", "import FermatLittle.A"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_dash_dash_inside_a_block_comment_is_not_a_line_comment(self) -> None:
        self.src(lean_with("/- a -- b -/ import FermatLittle.A"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_prelude_is_a_header_keyword(self) -> None:
        self.src(lean_with("prelude", "import FermatLittle.A"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_prelude_lookalike_ends_the_header(self) -> None:
        self.src(lean_with("preludes", "import FermatLittle.A"))
        self.assertEqual(self.findings(), [])

    def test_module_lookalike_ends_the_header(self) -> None:
        self.src(lean_with("modules", "import FermatLittle.A"))
        self.assertEqual(self.findings(), [])

    def test_several_imports_on_one_line_are_all_checked(self) -> None:
        self.src(lean_with("import Lean import FermatLittle.A"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_several_imports_on_one_line_report_each(self) -> None:
        self.src(lean_with("import FermatLittle.A public import FermatLittle.B"))
        self.assertEqual(
            self.findings(),
            [self.cross("FermatLittle.A"), self.cross("FermatLittle.B")],
        )

    def test_import_split_across_lines_is_checked(self) -> None:
        self.src(lean_with("import", "  FermatLittle.A"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_one_module_per_import_command(self) -> None:
        self.src(lean_with("import Lean FermatLittle.A"))
        self.assertEqual(self.findings(), [])

    def test_guillemet_escaped_names(self) -> None:
        for module in ("\u00abFermatLittle\u00bb.Bar", "Fermat\u00abLittle\u00bb.X"):
            with self.subTest(module=module):
                self.src(lean_with(f"import {module}"))
                self.assertEqual(self.findings(), [self.cross(module)])

    def test_guillemet_component_with_a_dot_is_one_component(self) -> None:
        self.src(lean_with("import \u00abFermatLittle.A\u00bb"))
        self.assertEqual(self.findings(), [])

    def test_hidden_lean_file_is_not_scanned(self) -> None:
        self.src(lean_with("import FermatLittle.A"), "euclid/.Hidden.lean")
        self.assertEqual(self.findings(), [])


class ImportScannerPinTests(ImportCase):
    def test_comment_between_commands_is_a_separator(self) -> None:
        self.assertEqual(cpr._header_imports("import A/- c -/import B\n"), ["A", "B"])

    def test_command_glued_to_a_comment_is_flagged(self) -> None:
        self.src(lean_with("import Lean/- c -/import FermatLittle.A"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_dot_inside_guillemets_is_not_a_component_boundary(self) -> None:
        self.src(lean_with("import \u00abFermatLittle.X\u00bb"))
        self.assertEqual(self.findings(), [])
        self.src(lean_with("import FermatLittle\u00ab.X\u00bb"))
        self.assertEqual(self.findings(), [])

    def test_guillemet_name_with_a_dot_does_not_end_the_header(self) -> None:
        self.src(lean_with("import \u00abFoo.Bar\u00bb", "import FermatLittle.A"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_guillemet_first_component_then_dot_is_flagged(self) -> None:
        self.src(lean_with("import \u00abFermatLittle\u00bb.X"))
        self.assertEqual(self.findings(), [self.cross("\u00abFermatLittle\u00bb.X")])

    def test_unterminated_comment_hides_every_later_import(self) -> None:
        self.src(lean_with("/- open", "import FermatLittle.A"))
        self.assertEqual(cpr._header_imports("/- open\nimport A\n"), [])
        self.assertEqual(self.findings(), [])

    def test_unterminated_comment_after_an_import_keeps_the_earlier_one(
        self,
    ) -> None:
        self.src(lean_with("import FermatLittle.A", "/- open", "import FermatLittle.B"))
        self.assertEqual(self.findings(), [self.cross("FermatLittle.A")])

    def test_nested_unterminated_comment_stays_open(self) -> None:
        self.assertEqual(cpr._header_imports("/- a /- b -/\nimport A\n"), [])


class Stage1MainTests(RepoCase):
    def test_findings_from_every_check_one_per_line(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        self.edit("euclid/README.md", "## Axioms\n\n", "")
        self.edit("README.md", "## License", "## License\n\n[x](gone.md)")
        self.write("euclid/Euclid.lean", "import FermatLittle.A\n")
        (self.root / "fermat-little/CLAUDE.md").unlink()
        found = [h for h in cpr.PROJECT_HEADINGS if h != "Axioms"]
        self.assertEqual(
            self.run_main("--stage", "1")[:2],
            (
                1,
                (
                    "fermat-little/CLAUDE.md is missing\n"
                    "README.md: link gone.md does not exist\n"
                    f"{headings_msg('euclid', found)}\n"
                    "euclid/Euclid.lean: imports FermatLittle.A from project fermat-little\n"
                ),
            ),
        )

    def test_whole_tree_is_checked_even_with_project(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        self.edit("euclid/README.md", "## Axioms\n\n", "")
        code, out, _ = self.run_main("--stage", "1", "--project", "fermat-little")
        found = [h for h in cpr.PROJECT_HEADINGS if h != "Axioms"]
        self.assertEqual((code, out), (1, headings_msg("euclid", found) + "\n"))

    def test_root_findings_reach_main(self) -> None:
        self.project("euclid")
        self.edit("README.md", root_row("euclid") + "\n", "")
        self.assertEqual(
            self.run_main("--stage", "1")[:2],
            (1, "README.md: project euclid has no row under ## Proofs\n"),
        )

    def test_import_findings_reach_main(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        self.write("euclid/Euclid.lean", "import FermatLittle.A\n")
        self.assertEqual(
            self.run_main("--stage", "1")[:2],
            (
                1,
                "euclid/Euclid.lean: imports FermatLittle.A from project fermat-little\n",
            ),
        )

    def test_clean_one_project_tree_still_counts(self) -> None:
        self.project("euclid")
        self.assertEqual(
            self.run_main("--stage", "1"),
            (0, "1 projects checked, 0 cells resolved\n", ""),
        )


# --- stage 2 -----------------------------------------------------------------

SKIP_LINE = "stage-2 tests skipped: lake not found (install elan)"
GIT_DECOYS = {
    "GIT_DIR": "/decoy/git-dir",
    "GIT_WORK_TREE": "/decoy/work-tree",
    "GIT_COMMON_DIR": "/decoy/common-dir",
    "GIT_INDEX_FILE": "/decoy/index",
}
CHECK_FILE = ".lake/readme-check/Check.lean"
NO_LAKE_PATH = "/nonexistent-path-without-lake"

EXPECT_MODULE = """\
open Lean in
def expectModule (cell : String) (decl mod : Name) : CoreM Unit := do
  let env ← getEnv
  match env.getModuleIdxFor? decl with
  | none => throwError "cell {cell}: unknown declaration"
  | some idx =>
    let actual := env.header.moduleNames[idx.toNat]!
    if actual != mod then
      throwError "cell {cell}: declared in {actual}"
"""

_skip_announced = False


def lake_or_skip(case: unittest.TestCase) -> None:
    """Math's presence rule: lake absent and `CI` unset skips, announced once;
    `CI` set to any value (presence, not truthiness) with lake absent fails."""
    global _skip_announced
    if shutil.which("lake") is not None:
        return
    if "CI" in os.environ:
        case.fail("lake not found but CI is set; install elan")
    if not _skip_announced:
        _skip_announced = True
        print(SKIP_LINE, file=sys.stderr)
    case.skipTest(SKIP_LINE)


def set_cells(case: RepoCase, project: str, *cell_texts: str) -> None:
    """Replace the README's single generated Lean row with one row per cell."""
    lib = cpr.lib_name(project)
    rows = "\n".join(
        f"| {n} | Step {n} | `{text}` |" for n, text in enumerate(cell_texts, 1)
    )
    case.edit(
        f"{project}/README.md", f"| 1 | The theorem | `{lib}.lean:{lib}.thm` |", rows
    )


class FakeProc:
    """Stands in for a `Popen`: answers `communicate` from a canned outcome."""

    pid = 4242

    def __init__(
        self,
        kwargs: dict[str, Any],
        outcome: tuple[int, str],
        raised: BaseException | None,
    ) -> None:
        self.kwargs = kwargs
        self.returncode, self.output = outcome
        self.raised = raised

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *_exc: object) -> None:
        return None

    def communicate(self, timeout: int | None = None) -> tuple[str, None]:
        if timeout is not None:
            self.kwargs["timeout"] = timeout
        if self.raised is not None:
            raised, self.raised = self.raised, None  # raised once; the reap succeeds
            raise raised
        return self.output, None


class FakeRun:
    """Stands in for `subprocess.Popen`: records each call, answers from `answer`.
    An `answer` returns `(exit code, output)`, raises `TimeoutExpired` or `KeyboardInterrupt` (raised by the
    first `communicate`) or raises `OSError` (the spawn fails)."""

    def __init__(self, answer=None) -> None:
        self.calls: list[tuple[list[str], dict[str, Any]]] = []
        self.answer = answer

    def __call__(self, argv, **kwargs):
        self.calls.append((list(argv), kwargs))
        outcome = (0, "")
        raised = None
        if self.answer is not None:
            try:
                outcome = self.answer(list(argv), kwargs)
            except (subprocess.TimeoutExpired, KeyboardInterrupt) as err:
                raised = err
        return FakeProc(kwargs, outcome, raised)

    @property
    def argvs(self) -> list[list[str]]:
        return [argv for argv, _ in self.calls]


class FakeStageTwoTests(RepoCase):
    """Stage 2's orchestration with `subprocess.run` and `lake` faked."""

    def setUp(self) -> None:
        super().setUp()
        # The fake Popen would also answer the orphan rule's `git ls-files`.
        patcher = mock.patch.object(
            cpr, "_tracked_lean_files", side_effect=fake_tracked
        )
        patcher.start()
        self.addCleanup(patcher.stop)
        # Likewise for the challenge file's `git ls-files -s` mode read.
        mode_patcher = mock.patch.object(cpr, "_tracked_as_symlink", return_value=False)
        mode_patcher.start()
        self.addCleanup(mode_patcher.stop)
        # FakeProc.pid is a made-up number, and the timeout and interrupt paths SIGKILL
        # that process group: unpatched, a test signals whatever real group holds the pid (root's
        # livepatch daemon on one host, so PermissionError; on another, the operator's
        # own processes). Tests that assert on the call patch it again inside.
        kill_patcher = mock.patch.object(cpr.os, "killpg")
        kill_patcher.start()
        self.addCleanup(kill_patcher.stop)

    def run_stage_two(self, fake: FakeRun, *argv: str) -> tuple[int, str, str]:
        with (
            mock.patch.object(cpr.subprocess, "Popen", fake),
            mock.patch.object(cpr.shutil, "which", return_value="/fake/lake"),
        ):
            return self.run_main(*argv)

    def check_lean(self) -> str:
        return (self.root / CHECK_FILE).read_text(encoding="utf-8")

    def lean_error_for(self, needle: str, message: str):
        """An `answer` that fails `lake env lean` on the Check.lean line holding `needle`."""

        def answer(argv: list[str], _kwargs: object):
            if argv[:3] != ["lake", "env", "lean"]:
                return (0, "")
            lines = self.check_lean().splitlines()
            line = next(i for i, text in enumerate(lines, 1) if needle in text)
            return (1, f"{CHECK_FILE}:{line}:0: error: {message}\n")

        return answer

    def test_command_sequence_and_check_file(self) -> None:
        self.project("euclid")
        fake = FakeRun()
        result = self.run_stage_two(fake)
        self.assertEqual(result, (0, "1 projects checked, 1 cells resolved\n", ""))
        self.assertEqual(
            fake.argvs,
            [
                [
                    "make",
                    "-C",
                    str(self.root),
                    "-f",
                    str(REPO_ROOT / "Makefile"),
                    "build",
                    "LIB=Euclid",
                ],
                ["lake", "build", "--wfail", "Euclid"],
                ["lake", "env", "lean", CHECK_FILE],
            ],
        )
        self.assertEqual({str(k["cwd"]) for _, k in fake.calls}, {str(self.root)})
        self.assertFalse(any(k.get("shell") for _, k in fake.calls))
        self.assertTrue(all(k["start_new_session"] for _, k in fake.calls))
        self.assertEqual(
            self.check_lean(),
            "import Lean\nimport Euclid\nset_option autoImplicit false\n\n"
            + EXPECT_MODULE
            + '\n#eval expectModule "Euclid:Euclid.thm" `Euclid.thm `Euclid\n',
        )

    def test_module_name_and_one_build_per_module(self) -> None:
        self.project("euclid")
        self.write("euclid/Euclid/Deep.lean", "")
        set_cells(
            self,
            "euclid",
            "Euclid/Deep.lean:Euclid.a",
            "Euclid/Deep.lean:Euclid.b",
            "Euclid.lean:Euclid.c",
        )
        fake = FakeRun()
        self.assertEqual(
            self.run_stage_two(fake)[:2], (0, "1 projects checked, 3 cells resolved\n")
        )
        builds = [a for a in fake.argvs if a[:3] == ["lake", "build", "--wfail"]]
        self.assertEqual(
            builds,
            [
                ["lake", "build", "--wfail", "Euclid.Deep"],
                ["lake", "build", "--wfail", "Euclid"],
            ],
        )
        self.assertIn("import Euclid.Deep\n", self.check_lean())

    def test_git_variables_never_reach_a_subprocess(self) -> None:
        self.project("euclid")
        fake = FakeRun()
        with mock.patch.dict(os.environ, GIT_DECOYS):
            self.run_stage_two(fake)
        self.assertEqual(len(fake.calls), 3)
        for argv, kwargs in fake.calls:
            env = kwargs["env"]
            self.assertIsInstance(env, dict)
            self.assertEqual(set(GIT_DECOYS) & set(env), set(), argv)
            self.assertIn("PATH", env)

    def test_stage_1_flag_never_invokes_anything(self) -> None:
        self.project("euclid")
        fake = FakeRun()
        result = self.run_stage_two(fake, "--stage", "1")
        self.assertEqual(result, (0, "1 projects checked, 0 cells resolved\n", ""))
        self.assertEqual(fake.calls, [])

    def test_project_scopes_stage_two_only(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        fake = FakeRun()
        result = self.run_stage_two(fake, "--project", "fermat-little")
        self.assertEqual(result, (0, "2 projects checked, 1 cells resolved\n", ""))
        self.assertEqual(fake.argvs[0][-1], "LIB=FermatLittle")
        self.assertNotIn("Euclid", self.check_lean())

    def test_project_still_checks_whole_tree(self) -> None:
        self.project("euclid")
        self.project("fermat-little")
        (self.root / "euclid/CLAUDE.md").unlink()
        fake = FakeRun()
        code, out, _ = self.run_stage_two(fake, "--project", "fermat-little")
        self.assertEqual((code, out), (1, "euclid/CLAUDE.md is missing\n"))

    def test_no_cells_never_invokes_lake_or_make(self) -> None:
        self.write_lakefile()
        self.write("README.md", root_readme([]))
        fake = FakeRun()
        result = self.run_stage_two(fake)
        self.assertEqual(result, (0, "0 projects checked, 0 cells resolved\n", ""))
        self.assertEqual(fake.calls, [])
        self.assertFalse((self.root / CHECK_FILE).exists())

    def test_stage_1_findings_skip_stage_two(self) -> None:
        self.project("euclid")
        self.edit("euclid/README.md", "## Axioms\n\n", "")
        fake = FakeRun()
        self.assertEqual(self.run_stage_two(fake)[0], 1)
        self.assertEqual(fake.calls, [])

    def test_lake_absent_with_cells_exits_2(self) -> None:
        self.project("euclid")
        fake = FakeRun()
        with (
            mock.patch.object(cpr.subprocess, "Popen", fake),
            mock.patch.dict(os.environ, {"PATH": NO_LAKE_PATH}),
        ):
            result = self.run_main()
        self.assertEqual(
            result,
            (
                2,
                "",
                "check_project_readmes: lake not found; cells cannot be resolved\n",
            ),
        )
        self.assertEqual(fake.calls, [])

    def test_lake_absent_without_cells_exits_0(self) -> None:
        self.write_lakefile()
        self.write("README.md", root_readme([]))
        fake = FakeRun()
        with (
            mock.patch.object(cpr.subprocess, "Popen", fake),
            mock.patch.dict(os.environ, {"PATH": NO_LAKE_PATH}),
        ):
            result = self.run_main()
        self.assertEqual(result, (0, "0 projects checked, 0 cells resolved\n", ""))
        self.assertEqual(fake.calls, [])

    def test_lake_absent_stage_1_is_not_an_error(self) -> None:
        self.project("euclid")
        with mock.patch.dict(os.environ, {"PATH": NO_LAKE_PATH}):
            result = self.run_main("--stage", "1")
        self.assertEqual(result, (0, "1 projects checked, 0 cells resolved\n", ""))

    def test_build_failure_reports_first_error_line(self) -> None:
        self.project("euclid")
        fake = FakeRun(
            lambda argv, _k: (2, "info: starting\nerror: boom\nerror: later\n")
        )
        code, out, err = self.run_stage_two(fake)
        self.assertEqual(
            (code, out, err),
            (1, "", "check_project_readmes: cell resolution failed: error: boom\n"),
        )
        self.assertEqual(len(fake.calls), 1)

    def test_failure_without_error_word_reports_first_nonempty_line(self) -> None:
        self.project("euclid")
        fake = FakeRun(lambda argv, _k: (2, "\n  odd failure  \nsecond\n"))
        err = self.run_stage_two(fake)[2]
        self.assertEqual(
            err, "check_project_readmes: cell resolution failed: odd failure\n"
        )

    def test_failure_with_no_output_still_fails(self) -> None:
        self.project("euclid")
        fake = FakeRun(lambda argv, _k: (3, ""))
        code, _, err = self.run_stage_two(fake)
        self.assertEqual(code, 1)
        self.assertTrue(
            err.startswith("check_project_readmes: cell resolution failed: ")
        )
        self.assertIn("exited 3", err)

    def test_module_build_failure_fails(self) -> None:
        self.project("euclid")
        fake = FakeRun(
            lambda argv, _k: (
                (1, "error: bad module\n") if argv[:2] == ["lake", "build"] else (0, "")
            )
        )
        code, _, err = self.run_stage_two(fake)
        self.assertEqual(
            (code, err),
            (1, "check_project_readmes: cell resolution failed: error: bad module\n"),
        )

    def test_timeout_fails_closed(self) -> None:
        self.project("euclid")

        def answer(argv: list[str], kwargs: dict[str, Any]):
            raise subprocess.TimeoutExpired(argv, 1800)

        code, _, err = self.run_stage_two(FakeRun(answer))
        self.assertEqual(code, 1)
        self.assertIn("cell resolution failed: ", err)
        self.assertIn("timed out after 1800", err)

    def test_timeout_kills_the_whole_process_group(self) -> None:
        self.project("euclid")

        def answer(argv: list[str], kwargs: dict[str, Any]):
            raise subprocess.TimeoutExpired(argv, 1800)

        with mock.patch.object(cpr.os, "killpg") as killpg:
            code, _, err = self.run_stage_two(FakeRun(answer))
        killpg.assert_called_once_with(FakeProc.pid, signal.SIGKILL)
        self.assertEqual(code, 1)
        self.assertIn("timed out after 1800", err)

    def test_a_group_that_already_exited_is_not_an_error(self) -> None:
        self.project("euclid")

        def answer(argv: list[str], kwargs: dict[str, Any]):
            raise subprocess.TimeoutExpired(argv, 1800)

        with mock.patch.object(
            cpr.os, "killpg", side_effect=ProcessLookupError
        ) as killpg:
            code, _, err = self.run_stage_two(FakeRun(answer))
        killpg.assert_called_once_with(FakeProc.pid, signal.SIGKILL)
        self.assertEqual(code, 1)
        self.assertIn("timed out after 1800", err)

    def test_missing_executable_is_a_one_line_resolution_failure(self) -> None:
        self.project("euclid")

        def answer(argv: list[str], kwargs: dict[str, Any]):
            raise FileNotFoundError(2, "No such file or directory", argv[0])

        code, out, err = self.run_stage_two(FakeRun(answer))
        self.assertEqual((code, out), (1, ""))
        self.assertEqual(len(err.splitlines()), 1)
        self.assertTrue(
            err.startswith(
                "check_project_readmes: cell resolution failed: cannot run make: "
            )
        )
        self.assertIn("No such file or directory", err)

    def test_interrupt_kills_the_process_group_and_propagates(self) -> None:
        self.project("euclid")

        def answer(argv: list[str], kwargs: dict[str, Any]):
            raise KeyboardInterrupt

        with (
            mock.patch.object(cpr.os, "killpg") as killpg,
            self.assertRaises(KeyboardInterrupt),
        ):
            self.run_stage_two(FakeRun(answer))
        killpg.assert_called_once_with(FakeProc.pid, signal.SIGKILL)

    def test_normal_completion_kills_nothing(self) -> None:
        self.project("euclid")
        with mock.patch.object(cpr.os, "killpg") as killpg:
            self.run_stage_two(FakeRun())
        killpg.assert_not_called()

    def test_every_call_has_a_timeout(self) -> None:
        self.project("euclid")
        fake = FakeRun()
        self.run_stage_two(fake)
        self.assertEqual({k["timeout"] for _, k in fake.calls}, {1800})

    def test_lean_error_maps_to_its_cell(self) -> None:
        self.project("euclid")
        self.write("euclid/Euclid/Deep.lean", "")
        set_cells(
            self, "euclid", "Euclid.lean:Euclid.ok", "Euclid/Deep.lean:Euclid.bad"
        )
        fake = FakeRun(
            self.lean_error_for(
                "Euclid.bad", "cell Euclid.Deep:Euclid.bad: unknown declaration"
            )
        )
        code, out, err = self.run_stage_two(fake)
        self.assertEqual(
            (code, out, err),
            (
                1,
                (
                    "euclid/README.md: From math to Lean cell Euclid/Deep.lean:Euclid.bad "
                    "does not resolve: cell Euclid.Deep:Euclid.bad: unknown declaration\n"
                ),
                "",
            ),
        )

    def test_trace_line_is_never_the_reported_diagnostic(self) -> None:
        self.project("euclid")
        out = (
            "trace: .> lean Euclid.lean --error-limit\n"
            "warning: Euclid.lean:5:8: declaration uses `sorry`\n"
            "error: build failed\n"
        )
        fake = FakeRun(lambda argv, _k: (1, out))
        err = self.run_stage_two(fake)[2]
        self.assertEqual(
            err,
            "check_project_readmes: cell resolution failed: "
            "warning: Euclid.lean:5:8: declaration uses `sorry`\n",
        )

    def test_mapped_and_unmapped_errors_are_both_reported(self) -> None:
        self.project("euclid")
        self.write("euclid/Euclid/Deep.lean", "")
        set_cells(
            self, "euclid", "Euclid.lean:Euclid.ok", "Euclid/Deep.lean:Euclid.bad"
        )

        def answer(argv: list[str], _kwargs: object):
            if argv[:3] != ["lake", "env", "lean"]:
                return (0, "")
            lines = self.check_lean().splitlines()
            bad = next(i for i, t in enumerate(lines, 1) if "Euclid.bad" in t)
            return (
                1,
                (
                    f"{CHECK_FILE}:{bad}:0: error: cell Euclid.Deep:Euclid.bad: "
                    "unknown declaration\n"
                    f"{CHECK_FILE}:2:0: error: unknown module Euclid.Deep\n"
                ),
            )

        code, out, err = self.run_stage_two(FakeRun(answer))
        self.assertEqual(code, 1)
        self.assertEqual(
            out,
            "euclid/README.md: From math to Lean cell Euclid/Deep.lean:Euclid.bad "
            "does not resolve: cell Euclid.Deep:Euclid.bad: unknown declaration\n",
        )
        self.assertEqual(
            err,
            f"check_project_readmes: cell resolution failed: {CHECK_FILE}:2:0: "
            "error: unknown module Euclid.Deep\n",
        )

    def test_error_from_another_check_lean_does_not_map(self) -> None:
        self.project("euclid")

        def answer(argv: list[str], _kwargs: object):
            if argv[:3] != ["lake", "env", "lean"]:
                return (0, "")
            lines = self.check_lean().splitlines()
            line = next(i for i, t in enumerate(lines, 1) if "Euclid.thm" in t)
            return (1, f"elsewhere/Check.lean:{line}:0: error: foreign\n")

        code, out, err = self.run_stage_two(FakeRun(answer))
        self.assertEqual((code, out), (1, ""))
        self.assertIn("elsewhere/Check.lean", err)

    def test_multiline_error_is_one_finding_with_its_continuation(self) -> None:
        self.project("euclid")

        def answer(argv: list[str], _kwargs: object):
            if argv[:3] != ["lake", "env", "lean"]:
                return (0, "")
            lines = self.check_lean().splitlines()
            line = next(i for i, t in enumerate(lines, 1) if "Euclid.thm" in t)
            return (
                1,
                (
                    f"{CHECK_FILE}:{line}:0: error: first\n  second\n  third\n"
                    f"{CHECK_FILE}:{line}:0: error: duplicate\n"
                ),
            )

        code, out, _ = self.run_stage_two(FakeRun(answer))
        self.assertEqual(code, 1)
        self.assertEqual(
            out,
            "euclid/README.md: From math to Lean cell Euclid.lean:Euclid.thm "
            "does not resolve: first; second; third\n",
        )

    def test_unmapped_lean_error_is_a_resolution_failure(self) -> None:
        self.project("euclid")
        fake = FakeRun(self.lean_error_for("import Lean", "unknown module prefix"))
        code, out, err = self.run_stage_two(fake)
        self.assertEqual(code, 1)
        self.assertEqual(out, "")
        self.assertEqual(
            err,
            f"check_project_readmes: cell resolution failed: {CHECK_FILE}:1:0: "
            "error: unknown module prefix\n",
        )

    def test_nonzero_lean_exit_without_error_line_fails(self) -> None:
        self.project("euclid")
        fake = FakeRun(
            lambda argv, _k: (
                (1, "lean crashed\n")
                if argv[:3] == ["lake", "env", "lean"]
                else (0, "")
            )
        )
        code, out, err = self.run_stage_two(fake)
        self.assertEqual(
            (code, out, err),
            (1, "", "check_project_readmes: cell resolution failed: lean crashed\n"),
        )

    def test_zero_lean_exit_with_stray_output_passes(self) -> None:
        self.project("euclid")
        fake = FakeRun(
            lambda argv, _k: (
                (0, "warning: noise\n")
                if argv[:3] == ["lake", "env", "lean"]
                else (0, "")
            )
        )
        self.assertEqual(self.run_stage_two(fake)[0], 0)


class FixtureTests(unittest.TestCase):
    """Needs no lake, so it never skips."""

    def test_fixture_toolchain_equals_roots(self) -> None:
        self.assertEqual(
            (FIXTURE / "lean-toolchain").read_bytes(),
            (REPO_ROOT / "lean-toolchain").read_bytes(),
        )


class StageTwoLeanTests(RepoCase):
    """Stage 2 against real Lean on a temporary copy of the lean-probe fixture."""

    def setUp(self) -> None:
        super().setUp()
        lake_or_skip(self)
        # Real Lean on the probe fixture, which has no mathlib to require: the
        # structure rules have their own tests above.
        patcher = mock.patch.object(cpr, "check_structure", return_value=[])
        patcher.start()
        self.addCleanup(patcher.stop)
        self.project("probe")
        self.write(
            "lakefile.toml",
            'name = "Fixture"\ndefaultTargets = ["Probe"]\n'
            '\n[[lean_lib]]\nname = "Probe"\nsrcDir = "probe"\n',
        )
        shutil.rmtree(self.root / "probe")
        shutil.copytree(
            FIXTURE,
            self.root / "probe",
            ignore=shutil.ignore_patterns(
                ".lake", "lakefile.toml", "lake-manifest.json", "lean-toolchain"
            ),
        )
        self.write("probe/README.md", good_readme("probe"))
        self.write("probe/CLAUDE.md", "# probe\n")
        for name in ("lake-manifest.json", "lean-toolchain"):
            shutil.copy(FIXTURE / name, self.root / name)

    def cite(self, *cell_texts: str) -> None:
        set_cells(self, "probe", *cell_texts)

    def test_ordinary_and_protected_cells_resolve(self) -> None:
        self.cite(
            "Probe/A.lean:Probe.a",
            "Probe/A.lean:Probe.A.p",
            "Probe/B.lean:Probe.b",
        )
        self.assertEqual(
            self.run_main(), (0, "1 projects checked, 3 cells resolved\n", "")
        )

    def test_project_flag_resolves_the_one_project(self) -> None:
        self.cite("Probe/A.lean:Probe.a")
        code, out, err = self.run_main("--project", "probe")
        self.assertEqual((code, err), (0, ""))
        self.assertRegex(out, r"^1 projects checked, [1-9]\d* cells resolved\n$")

    def test_undeclared_project_exits_2(self) -> None:
        self.cite("Probe/A.lean:Probe.a")
        code, _, err = self.run_main("--project", "nope")
        self.assertEqual(code, 2)
        self.assertIn("--project nope is not a declared project", err)

    def test_missing_name_is_unknown_declaration(self) -> None:
        self.cite("Probe/A.lean:Probe.nope")
        self.assertEqual(
            self.run_main(),
            (
                1,
                (
                    "probe/README.md: From math to Lean cell Probe/A.lean:Probe.nope "
                    "does not resolve: cell Probe.A:Probe.nope: unknown declaration\n"
                ),
                "",
            ),
        )

    def test_wrong_module_names_the_actual_one(self) -> None:
        self.cite("Probe/B.lean:Probe.a")
        self.assertEqual(
            self.run_main(),
            (
                1,
                (
                    "probe/README.md: From math to Lean cell Probe/B.lean:Probe.a "
                    "does not resolve: cell Probe.B:Probe.a: declared in Probe.A\n"
                ),
                "",
            ),
        )

    def test_missing_path_is_a_stage_1_finding(self) -> None:
        self.cite("Probe/Nope.lean:Probe.a")
        code, out, err = self.run_main()
        self.assertEqual((code, err), (1, ""))
        self.assertEqual(
            out,
            "probe/README.md: From math to Lean cell path Probe/Nope.lean "
            "is not a file under probe/\n",
        )

    def test_broken_module_fails_the_build_with_leans_text(self) -> None:
        self.cite("Probe/Broken.lean:Probe.broken")
        code, out, err = self.run_main()
        self.assertEqual((code, out), (1, ""))
        self.assertTrue(
            err.startswith("check_project_readmes: cell resolution failed: "), err
        )
        self.assertEqual(len(err.splitlines()), 1)
        self.assertIn("Broken.lean", err)
        self.assertIn("Not a definitional equality", err)
        self.assertIn("error", err)

    def test_sorry_after_a_successful_run_is_rejected(self) -> None:
        self.cite("Probe/A.lean:Probe.a")
        self.assertEqual(self.run_main()[0], 0)
        with (self.root / "probe/Probe/A.lean").open("a", encoding="utf-8") as handle:
            handle.write("\ntheorem Probe.s : 1 = 1 := sorry\n")
        code, out, err = self.run_main()
        self.assertEqual((code, out), (1, ""))
        self.assertIn("cell resolution failed: ", err)
        self.assertIn("declaration uses `sorry`", err)


if __name__ == "__main__":
    unittest.main()
