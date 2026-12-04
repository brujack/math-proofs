"""The real tree meets the layout and README standard (spec R5, R19).

Runs stage 1 of `scripts/check_project_readmes.py` over the repository itself: the
project list must agree with the workflows, the root README must have the five standard
headings, and each declared project's README, CLAUDE.md and layout must pass. The
checker's own behaviour is pinned on fixtures in `tests/test_check_project_readmes.py`.
There are no projects yet, so the per-project loop is empty until sub-project D.
"""

import contextlib
import io
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from scripts import check_project_readmes as cpr


class TestProjectReadmes(unittest.TestCase):
    def test_stage_1_over_the_real_tree(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = cpr.main(["--stage", "1"])
        print(out.getvalue().strip())
        self.assertEqual(code, 0, out.getvalue())
        self.assertRegex(out.getvalue(), r"^\d+ projects checked, 0 cells resolved$")

    def test_root(self) -> None:
        findings = cpr.check_root(REPO_ROOT)
        self.assertEqual([], findings, "\n".join(findings))

    def test_each_project(self) -> None:
        projects = cpr.valid_projects(cpr.declared_libs(REPO_ROOT))
        for project in projects:
            with self.subTest(project=project):
                findings = cpr.check_project(REPO_ROOT, project)
                self.assertEqual([], findings, "\n".join(findings))


if __name__ == "__main__":
    unittest.main()
