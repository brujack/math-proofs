"""Tests for scripts/check_project_readmes.py: lakefile and manifest parsing, the
naming rule, the project-list correspondence check and the CLI flags."""

import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path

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
"""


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

    def write(self, rel: str, text: str = "") -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def write_lakefile(self) -> None:
        body = 'name = "Fixture"\n'
        for lib, src in self.libs:
            body += f'\n[[lean_lib]]\nname = "{lib}"\nsrcDir = "{src}"\n'
        self.write("lakefile.toml", body)

    def project(self, name: str, lib: str | None = None) -> None:
        lib = lib or cpr.lib_name(name)
        self.libs.append((lib, name))
        self.write_lakefile()
        self.write(f"{name}/{lib}.lean", "")
        self.write(f"{name}/README.md", f"# {name}\n")
        self.write(f"{name}/CLAUDE.md", f"# {name}\n")
        self.write(f".github/workflows/{name}.yml", f"name: {name}\n")

    def run_main(self, *argv: str) -> tuple[int, str, str]:
        out, err = StringIO(), StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            code = cpr.main([*argv], root=self.root)
        return code, out.getvalue(), err.getvalue()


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
            [("Euclid", "euclid"), ("FermatLittle", "fermat-little")],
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
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_src_dir_mismatch(self) -> None:
        self.project("euclid")
        self.libs[0] = ("Euclid", "elsewhere")
        self.write_lakefile()
        self.assertEqual(
            cpr.check_project_list(self.root),
            [
                bad_src("Euclid", "elsewhere"),
                "euclid/Euclid.lean: no [[lean_lib]] declares Euclid",
                ".github/workflows/euclid.yml has no project euclid",
            ],
        )

    def test_digit_project_passes(self) -> None:
        self.project("sum-2-squares", "Sum2Squares")
        self.assertEqual(cpr.check_project_list(self.root), [])

    def test_lib_not_camel_of_src_dir_fails(self) -> None:
        self.write(
            "lakefile.toml",
            '[[lean_lib]]\nname = "fermatLittle"\nsrcDir = "fermat-little"\n',
        )
        self.assertEqual(
            cpr.check_project_list(self.root),
            [
                bad_src("fermatLittle", "fermat-little"),
            ],
        )

    def test_lib_without_src_dir_fails(self) -> None:
        self.write("lakefile.toml", SCAFFOLD_LAKEFILE)
        self.assertEqual(
            cpr.check_project_list(self.root),
            [bad_src("MathProofs", ".")],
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
            out, "euclid/README.md is missing\neuclid/CLAUDE.md is missing\n"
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
        self.assertEqual(
            self.run_main()[:2], (0, "1 projects checked, 0 cells resolved\n")
        )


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


if __name__ == "__main__":
    unittest.main()
