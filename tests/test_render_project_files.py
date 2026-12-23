"""Tests for scripts/render_project_files.py over a two-library fixture."""

import contextlib
import io
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import yaml

from scripts import render_project_files as rpf

REPO_ROOT = Path(__file__).resolve().parent.parent
RENDERER = REPO_ROOT / "scripts" / "render_project_files.py"
TEMPLATE = REPO_ROOT / "scripts" / "templates" / "project.yml"
ACTION = REPO_ROOT / ".github" / "actions" / "install-elan" / "action.yml"

LAKEFILE = """name = "Fixture"

[[lean_lib]]
name = "Euclid"
srcDir = "euclid"

[[lean_lib]]
name = "FermatLittle"
srcDir = "fermat-little"
"""
PROJECTS = {"euclid": "Euclid", "fermat-little": "FermatLittle"}


def expected(project: str, lib: str) -> str:
    text = TEMPLATE.read_text(encoding="utf-8")
    return text.replace("@PROJECT@", project).replace("@LIB@", lib)


def run(
    root: Path, *args: str, flags: tuple[str, ...] = ()
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, *flags, str(RENDERER), "--root", str(root), *args],
        capture_output=True,
        text=True,
        check=False,
        stdin=subprocess.DEVNULL,
    )


class RenderTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "lakefile.toml").write_text(LAKEFILE, encoding="utf-8")

    def workflow(self, project: str) -> Path:
        return self.root / ".github" / "workflows" / f"{project}.yml"

    def test_write_renders_both_from_template(self) -> None:
        result = run(self.root, "--write")
        self.assertEqual(result.returncode, 0, result.stderr)
        for project, lib in PROJECTS.items():
            self.assertEqual(
                self.workflow(project).read_text(encoding="utf-8"),
                expected(project, lib),
            )

    def test_clean_tree_has_no_drift(self) -> None:
        run(self.root, "--write")
        result = run(self.root)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual(result.stdout, "")

    def test_edited_workflow_is_drift(self) -> None:
        run(self.root, "--write")
        path = self.workflow("euclid")
        path.write_text(path.read_text(encoding="utf-8") + "# edit\n", encoding="utf-8")
        result = run(self.root)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "drift: .github/workflows/euclid.yml\n")

    def test_missing_workflow_is_drift(self) -> None:
        run(self.root, "--write")
        self.workflow("fermat-little").unlink()
        result = run(self.root)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "drift: .github/workflows/fermat-little.yml\n")

    def test_no_placeholder_survives(self) -> None:
        run(self.root, "--write")
        for project in PROJECTS:
            text = self.workflow(project).read_text(encoding="utf-8")
            self.assertNotRegex(text, r"@[A-Z]+@")
            self.assertNotIn("@PROJECT@", text)
            self.assertNotIn("@LIB@", text)

    def test_paths_match_r13_exactly(self) -> None:
        run(self.root, "--write")
        doc = yaml.safe_load(self.workflow("fermat-little").read_text(encoding="utf-8"))
        # YAML 1.1 loads the bare key `on` as True.
        trigger = doc[True]
        self.assertEqual(list(trigger), ["pull_request"])
        self.assertEqual(trigger["pull_request"]["branches"], ["master"])
        self.assertEqual(
            trigger["pull_request"]["paths"],
            [
                "fermat-little/**",
                "lakefile.toml",
                "lake-manifest.json",
                "lean-toolchain",
                "Makefile",
                "scripts/templates/project.yml",
                "scripts/check_project_readmes.py",
                "scripts/forbidden_tokens.py",
                "scripts/check-proofs.sh",
                "scripts/CheckProofs.lean",
                "scripts/fidelity.sh",
                "tests/fixtures/integrity-probes/**",
                "tests/fixtures/fidelity-probes/**",
                ".github/actions/install-elan/**",
                ".github/workflows/fermat-little.yml",
            ],
        )
        self.assertEqual(doc["permissions"], {"contents": "read"})
        self.assertEqual(doc["name"], "fermat-little")

    def test_steps_order(self) -> None:
        run(self.root, "--write")
        doc = yaml.safe_load(self.workflow("fermat-little").read_text(encoding="utf-8"))
        steps = doc["jobs"]["test"]["steps"]
        self.assertEqual(len(steps), 7)
        self.assertTrue(steps[0]["uses"].startswith("actions/checkout@"))
        self.assertRegex(steps[0]["uses"], r"@[0-9a-f]{40}$")
        self.assertEqual(steps[0]["with"], {"persist-credentials": False})
        self.assertEqual(steps[1]["uses"], "./.github/actions/install-elan")
        self.assertEqual(steps[2]["run"], "sudo apt-get install -y bubblewrap")
        self.assertEqual(steps[3]["name"], "Check statement fidelity")
        self.assertEqual(steps[3]["run"], "make fidelity LIB=FermatLittle")
        self.assertEqual(steps[3]["env"], {"CI": "true"})
        self.assertEqual(steps[4]["run"], "make build LIB=FermatLittle")
        self.assertEqual(steps[5]["name"], "Check proof integrity")
        self.assertEqual(steps[5]["run"], "make check-proofs LIB=FermatLittle")
        self.assertEqual(
            steps[6]["run"],
            "python3 scripts/check_project_readmes.py --project fermat-little",
        )

    def test_malformed_lakefile_exits_2(self) -> None:
        (self.root / "lakefile.toml").write_text("not = [valid", encoding="utf-8")
        result = run(self.root, "--write")
        self.assertEqual(result.returncode, 2)
        self.assertIn("lakefile.toml", result.stderr)
        self.assertFalse(self.workflow("euclid").exists())

    def test_invalid_lib_renders_nothing(self) -> None:
        (self.root / "lakefile.toml").write_text(
            '[[lean_lib]]\nname = "MathProofs"\n', encoding="utf-8"
        )
        result = run(self.root, "--write")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse((self.root / ".github").exists())
        self.assertEqual(run(self.root).returncode, 0)

    def test_name_mismatch_is_not_a_project(self) -> None:
        (self.root / "lakefile.toml").write_text(
            '[[lean_lib]]\nname = "Wrong"\nsrcDir = "euclid"\n', encoding="utf-8"
        )
        self.assertEqual(run(self.root, "--write").returncode, 0)
        self.assertFalse(self.workflow("euclid").exists())

    def test_isolated_interpreter_runs(self) -> None:
        # `-I` drops the script directory from sys.path; the Makefile uses it.
        result = run(self.root, "--write", flags=("-I",))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(self.workflow("euclid").is_file())

    def test_in_process_import_and_main(self) -> None:
        self.assertEqual(rpf.main(["--root", str(self.root), "--write"]), 0)
        self.assertEqual(rpf.main(["--root", str(self.root)]), 0)
        self.workflow("euclid").unlink()
        with contextlib.redirect_stdout(io.StringIO()) as out:
            code = rpf.main(["--root", str(self.root)])
        self.assertEqual(code, 1)
        self.assertEqual(out.getvalue(), "drift: .github/workflows/euclid.yml\n")

    def test_repeated_loads_do_not_grow_sys_path(self) -> None:
        saved = list(sys.path)
        self.addCleanup(lambda: sys.path.__setitem__(slice(None), saved))
        sys.path[:] = [p for p in sys.path if p != str(REPO_ROOT)]
        rpf._load_checker()
        after_first = len(sys.path)
        rpf._load_checker()
        self.assertEqual(len(sys.path), after_first)

    def test_import_failure_exits_2_not_drift(self) -> None:
        with (
            mock.patch.object(rpf, "_load_checker", side_effect=ImportError("boom")),
            contextlib.redirect_stderr(io.StringIO()) as err,
        ):
            code = rpf.main(["--root", str(self.root)])
        self.assertEqual(code, 2)
        self.assertIn("boom", err.getvalue())

    def test_crlf_workflow_is_drift(self) -> None:
        run(self.root, "--write")
        path = self.workflow("euclid")
        with path.open(encoding="utf-8", newline="") as handle:
            text = handle.read()
        with path.open("w", encoding="utf-8", newline="") as handle:
            handle.write(text.replace("\n", "\r\n"))
        result = run(self.root)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "drift: .github/workflows/euclid.yml\n")

    def test_write_keeps_lf(self) -> None:
        run(self.root, "--write")
        self.assertNotIn(b"\r", self.workflow("euclid").read_bytes())

    def test_real_tree_has_no_drift(self) -> None:
        # Zero projects today, so trivially 0; catches drift once projects exist.
        result = run(REPO_ROOT)
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_unknown_placeholder_exits_2(self) -> None:
        # Seam: module-level REPO_ROOT, patched to a root holding a bad template.
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            (repo / "scripts" / "templates").mkdir(parents=True)
            (repo / rpf.TEMPLATE).write_text("name: @PROJECT@\nx: @FOO@\n")
            with (
                mock.patch.object(rpf, "REPO_ROOT", repo),
                contextlib.redirect_stderr(io.StringIO()) as err,
            ):
                code = rpf.main(["--root", str(self.root)])
        self.assertEqual(code, 2)
        self.assertIn("@FOO@", err.getvalue())

    def test_drift_lines_sorted(self) -> None:
        (self.root / "lakefile.toml").write_text(
            '[[lean_lib]]\nname = "FermatLittle"\nsrcDir = "fermat-little"\n\n'
            '[[lean_lib]]\nname = "Euclid"\nsrcDir = "euclid"\n',
            encoding="utf-8",
        )
        result = run(self.root)
        self.assertEqual(
            result.stdout,
            "drift: .github/workflows/euclid.yml\n"
            "drift: .github/workflows/fermat-little.yml\n",
        )

    def test_oserror_exits_2(self) -> None:
        (self.root / ".github").write_text("a file, not a directory")
        result = run(self.root, "--write")
        self.assertEqual(result.returncode, 2)
        self.assertIn("render_project_files:", result.stderr)


class ActionTests(unittest.TestCase):
    def test_pinned_checksum_verified_before_use(self) -> None:
        text = ACTION.read_text(encoding="utf-8")
        self.assertIn(
            "0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2", text
        )
        self.assertIn('ELAN_VER: "4.4.0"', text)
        self.assertLess(text.index("sha256sum -c"), text.index("tar -xzf"))
        self.assertLess(text.index("tar -xzf"), text.index("elan-init -y"))
        self.assertIn("--default-toolchain none", text)
        self.assertIn('>> "${GITHUB_PATH}"', text)

    def test_elan_settings_exist_before_anything_runs_in_parallel(self) -> None:
        # elan writes settings.toml on first use without a lock; a parallel start that
        # reads it empty dies with `missing key: 'version'` (measured 2026-12-23)
        text = ACTION.read_text(encoding="utf-8")
        create = text.index('"${HOME}/.elan/bin/elan" override list')
        self.assertLess(text.index("elan-init -y"), create)
        self.assertLess(create, text.index('test -s "${HOME}/.elan/settings.toml"'))

    def test_composite_with_bash_shell(self) -> None:
        doc = yaml.safe_load(ACTION.read_text(encoding="utf-8"))
        self.assertEqual(doc["runs"]["using"], "composite")
        for step in doc["runs"]["steps"]:
            self.assertEqual(step["shell"], "bash")
            self.assertTrue(step["run"].startswith("set -e"))


if __name__ == "__main__":
    unittest.main()
