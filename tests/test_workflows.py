"""Pin the shape of scripts.yml and ci.yml (R14, R16).

Scope is these two workflows only; repo-wide workflow policy belongs to sub-project B.
PyYAML loads the YAML key `on` as the boolean True, so triggers are read through TRIGGER_KEY.
"""

import re
import unittest
from pathlib import Path
from typing import Any

import yaml

ROOT = Path(__file__).resolve().parent.parent
WORKFLOWS = ROOT / ".github" / "workflows"
TRIGGER_KEY: Any = True

R14_PATHS = [
    "scripts/**",
    "tests/**",
    "**/README.md",
    "**/CLAUDE.md",
    "docs/**",
    "LICENSE",
    "**/*.lean",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
    "Makefile",
    "requirements-dev.txt",
    ".github/workflows/**",
    ".github/actions/**",
]
PIP_INSTALL = "pip install -r requirements-dev.txt"
PINNED_SHA = re.compile(r"@[0-9a-f]{40}(\s|$)")


def load(name: str) -> dict[Any, Any]:
    return yaml.safe_load((WORKFLOWS / name).read_text(encoding="utf-8"))


def steps_of(workflow: dict[Any, Any], job: str) -> list[dict[str, Any]]:
    return workflow["jobs"][job]["steps"]


def index_exact(steps: list[dict[str, Any]], key: str, value: str) -> int:
    """Index of the first step whose `key` value equals `value` exactly."""
    for i, step in enumerate(steps):
        if str(step.get(key, "")).strip() == value:
            return i
    raise AssertionError(f"no step with {key} == {value!r}")


def all_steps(wf: dict[Any, Any]) -> list[dict[str, Any]]:
    return [step for job in wf["jobs"].values() for step in job["steps"]]


def workflow_steps() -> list[tuple[str, list[dict[str, Any]]]]:
    return [(n, all_steps(load(n))) for n in ("scripts.yml", "ci.yml")]


class HardeningTest(unittest.TestCase):
    """Checks that apply to every step of both workflows."""

    def test_no_continue_on_error_or_if(self) -> None:
        for name, steps in workflow_steps():
            with self.subTest(workflow=name):
                for step in steps:
                    self.assertNotIn("continue-on-error", step, step)
                    self.assertNotIn("if", step, step)

    def test_no_run_swallows_failure(self) -> None:
        for name, steps in workflow_steps():
            with self.subTest(workflow=name):
                for step in steps:
                    self.assertNotIn("|| true", str(step.get("run", "")), step)

    def test_every_checkout_drops_credentials(self) -> None:
        for name, steps in workflow_steps():
            with self.subTest(workflow=name):
                checkouts = [
                    s for s in steps if "actions/checkout@" in s.get("uses", "")
                ]
                self.assertTrue(checkouts)
                for step in checkouts:
                    with_ = step.get("with", {})
                    self.assertIs(with_.get("persist-credentials"), False)

    def test_pinned_shellcheck_step_present(self) -> None:
        for name, steps in workflow_steps():
            with self.subTest(workflow=name):
                shell = [
                    s for s in steps if s.get("name") == "Install shellcheck (pinned)"
                ]
                self.assertEqual(len(shell), 1)
                self.assertEqual(shell[0]["env"]["SC_VER"], "0.11.0")
                self.assertRegex(shell[0]["env"]["SC_SHA256"], r"^[0-9a-f]{64}$")
                self.assertIn("sha256sum -c", shell[0]["run"])


class ScriptsWorkflowTest(unittest.TestCase):
    def setUp(self) -> None:
        self.wf = load("scripts.yml")
        self.steps = steps_of(self.wf, "test")

    def test_paths_are_exactly_r14_in_order(self) -> None:
        self.assertEqual(self.wf[TRIGGER_KEY]["pull_request"]["paths"], R14_PATHS)

    def test_trigger_is_pull_request_to_master_only(self) -> None:
        trigger = self.wf[TRIGGER_KEY]
        self.assertEqual(list(trigger), ["pull_request"])
        self.assertEqual(trigger["pull_request"]["branches"], ["master"])

    def test_install_elan_precedes_test_python(self) -> None:
        elan = index_exact(self.steps, "uses", "./.github/actions/install-elan")
        self.assertLess(elan, index_exact(self.steps, "run", "make test-python"))

    def test_test_python_runs_with_ci_set(self) -> None:
        step = self.steps[index_exact(self.steps, "run", "make test-python")]
        env = {
            **self.wf.get("env", {}),
            **self.wf["jobs"]["test"].get("env", {}),
            **step.get("env", {}),
        }
        self.assertEqual(str(env.get("CI")).lower(), "true")

    def test_pip_install_precedes_lint_and_test_python(self) -> None:
        pip = index_exact(self.steps, "run", PIP_INSTALL)
        self.assertLess(pip, index_exact(self.steps, "run", "make lint"))
        self.assertLess(pip, index_exact(self.steps, "run", "make test-python"))

    def test_every_uses_is_local_or_sha_pinned(self) -> None:
        uses = [s["uses"] for s in self.steps if "uses" in s]
        self.assertTrue(uses)
        for ref in uses:
            self.assertTrue(
                ref.startswith("./") or PINNED_SHA.search(ref + "\n"),
                f"unpinned: {ref}",
            )

    def test_job_is_least_privilege_with_timeout(self) -> None:
        self.assertEqual(self.wf["permissions"], {})
        job = self.wf["jobs"]["test"]
        self.assertEqual(job["permissions"], {"contents": "read"})
        self.assertIn("timeout-minutes", job)

    def test_does_not_run_build(self) -> None:
        runs = "\n".join(str(s.get("run", "")) for s in self.steps)
        self.assertNotRegex(runs, r"(?m)^\s*make (build|test)\s*$")


class CiWorkflowTest(unittest.TestCase):
    def setUp(self) -> None:
        self.wf = load("ci.yml")

    def test_jobs_are_exactly_lint_and_secret_scan(self) -> None:
        self.assertEqual(set(self.wf["jobs"]), {"lint", "secret-scan"})

    def test_lint_installs_pinned_tools_before_make_lint(self) -> None:
        steps = steps_of(self.wf, "lint")
        pip = index_exact(steps, "run", PIP_INSTALL)
        self.assertLess(pip, index_exact(steps, "run", "make lint"))

    def test_no_step_merges_or_runs_make_test_make(self) -> None:
        for name, job in self.wf["jobs"].items():
            for step in job["steps"]:
                run = str(step.get("run", ""))
                self.assertNotIn("gh pr merge", run, name)
                self.assertNotRegex(run, r"(?s)gh api.*/merge", name)
                self.assertNotIn("make test-make", run, name)


if __name__ == "__main__":
    unittest.main()
