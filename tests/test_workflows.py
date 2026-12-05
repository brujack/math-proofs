"""Pin the shape of the workflows and the repo-wide workflow policy (R7, R8, R14, R15, R20).

ScriptsWorkflowTest, CiWorkflowTest and CiGateWorkflowTest pin one workflow each;
RepoWideWorkflowPolicyTest checks every file in .github/workflows/.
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
    ".github/required-status-checks",
]
REQUIRED_CHECKS_FILE = ROOT / ".github" / "required-status-checks"
GITGUARDIAN = "GitGuardian Security Checks"
BATS_VER = "1.14.0"
BATS_SHA256 = "bb537b70b15b732f6d8827dd6578e3d8ce166636ce1f18ea9a074184fcce9177"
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


def index_containing(steps: list[dict[str, Any]], needle: str) -> int:
    """Index of the first step whose `run` contains `needle`."""
    for i, step in enumerate(steps):
        if needle in str(step.get("run", "")):
            return i
    raise AssertionError(f"no step whose run contains {needle!r}")


def all_steps(wf: dict[Any, Any]) -> list[dict[str, Any]]:
    return [step for job in wf["jobs"].values() for step in job["steps"]]


def workflow_steps() -> list[tuple[str, list[dict[str, Any]]]]:
    return [(n, all_steps(load(n))) for n in ("scripts.yml", "ci.yml")]


def workflow_files() -> list[Path]:
    """Every workflow file GitHub would run: both .yml and .yaml."""
    return sorted(
        p for p in WORKFLOWS.iterdir() if p.suffix in (".yml", ".yaml") and p.is_file()
    )


def every_workflow_steps() -> list[tuple[str, list[dict[str, Any]]]]:
    return [
        (p.name, all_steps(yaml.safe_load(p.read_text(encoding="utf-8"))))
        for p in workflow_files()
    ]


def required_contexts() -> list[str]:
    lines = REQUIRED_CHECKS_FILE.read_text(encoding="utf-8").splitlines()
    return [ln for ln in lines if ln.strip() and not ln.lstrip().startswith("#")]


def pull_request_types(wf: dict[Any, Any]) -> list[str]:
    return wf[TRIGGER_KEY]["pull_request"].get("types") or []


class HardeningTest(unittest.TestCase):
    """Checks that apply to every step of every workflow (shellcheck: scripts.yml and ci.yml)."""

    def test_no_continue_on_error_or_if(self) -> None:
        for name, steps in every_workflow_steps():
            with self.subTest(workflow=name):
                for step in steps:
                    self.assertNotIn("continue-on-error", step, step)
                    self.assertNotIn("if", step, step)

    def test_no_run_swallows_failure(self) -> None:
        for name, steps in every_workflow_steps():
            with self.subTest(workflow=name):
                for step in steps:
                    self.assertNotIn("|| true", str(step.get("run", "")), step)

    def test_every_checkout_drops_credentials(self) -> None:
        for name, steps in every_workflow_steps():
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

    def test_actionlint_installed_before_make_lint(self) -> None:
        i = index_containing(self.steps, "scripts/install-actionlint.sh")
        self.assertLess(i, index_exact(self.steps, "run", "make lint"))
        self.assertIn("${HOME}/.local/bin", self.steps[i]["run"])
        self.assertIn("GITHUB_PATH", self.steps[i]["run"])

    def test_bats_pinned_install_then_version_assert_then_test_hooks(self) -> None:
        install = next(
            i for i, s in enumerate(self.steps) if "install.sh" in str(s.get("run", ""))
        )
        step = self.steps[install]
        run = step["run"]
        env = step.get("env", {})
        text = run.replace("${BATS_VER}", env["BATS_VER"]) + str(env)
        url = f"https://github.com/bats-core/bats-core/archive/refs/tags/v{BATS_VER}.tar.gz"
        self.assertIn(url, text)
        self.assertIn(BATS_SHA256, text)
        self.assertIn("sha256sum -c", run)
        self.assertLess(run.index("sha256sum -c"), run.index("install.sh"))
        self.assertIn("GITHUB_PATH", run)
        check = next(
            i
            for i, s in enumerate(self.steps)
            if "bats --version" in str(s.get("run", ""))
        )
        self.assertIn(f"Bats {BATS_VER}", self.steps[check]["run"])
        hooks = index_exact(self.steps, "run", "make test-hooks")
        self.assertLess(install, check)
        self.assertLess(check, hooks)
        self.assertEqual(
            str(self.steps[hooks].get("env", {}).get("CI")).lower(), "true"
        )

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

    def test_types_are_opened_synchronize_reopened(self) -> None:
        self.assertEqual(
            pull_request_types(self.wf), ["opened", "synchronize", "reopened"]
        )

    def test_lint_installs_actionlint_before_make_lint(self) -> None:
        steps = steps_of(self.wf, "lint")
        i = index_containing(steps, "scripts/install-actionlint.sh")
        self.assertIn("${HOME}/.local/bin", steps[i]["run"])
        self.assertIn("GITHUB_PATH", steps[i]["run"])
        self.assertLess(i, index_exact(steps, "run", "make lint"))

    def test_no_step_merges_or_runs_make_test_make(self) -> None:
        for name, job in self.wf["jobs"].items():
            for step in job["steps"]:
                run = str(step.get("run", ""))
                self.assertNotIn("gh pr merge", run, name)
                self.assertNotRegex(run, r"(?s)gh api.*/merge", name)
                self.assertNotIn("make test-make", run, name)


class CiGateWorkflowTest(unittest.TestCase):
    def setUp(self) -> None:
        self.wf = load("ci-gate.yml")
        self.job = self.wf["jobs"]["ci-gate"]

    def test_trigger_concurrency_permissions(self) -> None:
        trigger = self.wf[TRIGGER_KEY]
        self.assertEqual(list(trigger), ["pull_request"])
        self.assertEqual(trigger["pull_request"]["branches"], ["master"])
        self.assertEqual(
            pull_request_types(self.wf),
            ["opened", "synchronize", "reopened", "edited"],
        )
        self.assertEqual(
            self.wf["concurrency"],
            {
                "group": "${{ github.workflow }}-${{ github.event.pull_request.number }}",
                "cancel-in-progress": True,
            },
        )
        self.assertEqual(self.wf["permissions"], {})

    def test_single_job_shape(self) -> None:
        self.assertEqual(list(self.wf["jobs"]), ["ci-gate"])
        self.assertNotIn("needs", self.job)
        self.assertNotIn("if", self.job)
        self.assertEqual(self.job["timeout-minutes"], 80)
        self.assertEqual(
            self.job["permissions"],
            {
                "actions": "read",
                "checks": "read",
                "contents": "read",
                "pull-requests": "read",
            },
        )

    def test_steps_checkout_title_gate_in_order(self) -> None:
        steps = self.job["steps"]
        self.assertEqual(len(steps), 3)
        self.assertIn("actions/checkout@", steps[0]["uses"])
        self.assertIs(steps[0]["with"]["persist-credentials"], False)
        self.assertIn(
            'gh pr view "${PR_NUMBER}" --json title --jq .title', steps[1]["run"]
        )
        self.assertEqual(steps[2]["run"].strip(), './scripts/ci-gate.sh "${PR_NUMBER}"')
        env = steps[2]["env"]
        self.assertEqual(env["CI_GATE_DEADLINE_SECONDS"], "4200")
        self.assertEqual(env["CI_GATE_POLL_INTERVAL"], "60")
        self.assertIn("GH_TOKEN", env)

    def test_no_expression_inside_run(self) -> None:
        for step in self.job["steps"]:
            self.assertNotIn("${{", str(step.get("run", "")), step)

    def test_checkout_sha_matches_ci_yml(self) -> None:
        ci = steps_of(load("ci.yml"), "lint")[0]["uses"]
        self.assertEqual(self.job["steps"][0]["uses"], ci)


class TitleRuleTest(unittest.TestCase):
    """R20: the pattern is extracted from ci-gate.yml, never restated here."""

    def patterns(self) -> list[re.Pattern[str]]:
        run = load("ci-gate.yml")["jobs"]["ci-gate"]["steps"][1]["run"]
        found = re.findall(r"grep -qE '([^']+)'", run)
        self.assertEqual(len(found), 2, run)
        return [re.compile(p) for p in found]

    def accepts(self, title: str) -> bool:
        return any(p.search(title) for p in self.patterns())

    def test_accepts(self) -> None:
        for title in ("feat: x", "fix(ci)!: x", 'Revert "feat: x"'):
            with self.subTest(title=title):
                self.assertTrue(self.accepts(title))

    def test_rejects(self) -> None:
        for title in ("Feat: x", "feat x", "Revert feat: x"):
            with self.subTest(title=title):
                self.assertFalse(self.accepts(title))


class RepoWideWorkflowPolicyTest(unittest.TestCase):
    """R7, R8, R14 and R15 over every workflow file."""

    def setUp(self) -> None:
        self.files = workflow_files()
        self.loaded = {
            p.name: yaml.safe_load(p.read_text(encoding="utf-8")) for p in self.files
        }

    def test_workflows_exist(self) -> None:
        for name in ("ci-gate.yml", "ci.yml", "scripts.yml"):
            self.assertIn(name, self.loaded)

    def test_only_trigger_is_pull_request(self) -> None:
        for name, wf in self.loaded.items():
            with self.subTest(workflow=name):
                self.assertEqual(list(wf[TRIGGER_KEY]), ["pull_request"])

    def test_type_rules(self) -> None:
        for name, wf in self.loaded.items():
            with self.subTest(workflow=name):
                types = pull_request_types(wf)
                if name != "ci-gate.yml":
                    self.assertNotIn("edited", types)
                self.assertNotIn("ready_for_review", types)
                self.assertNotIn("labeled", types)

    def test_forbidden_workflow_files_absent(self) -> None:
        names = {p.name for p in self.files}
        self.assertFalse(names & {"auto-merge.yml", "pr-title-lint.yml"})

    def test_every_uses_is_local_or_sha_pinned(self) -> None:
        for name, steps in every_workflow_steps():
            with self.subTest(workflow=name):
                for step in steps:
                    ref = step.get("uses")
                    if ref is not None:
                        self.assertTrue(
                            ref.startswith("./") or PINNED_SHA.search(ref + "\n"),
                            f"unpinned: {ref}",
                        )

    def test_no_continue_on_error_or_if_on_jobs(self) -> None:
        for name, wf in self.loaded.items():
            for job_id, job in wf["jobs"].items():
                with self.subTest(workflow=name, job=job_id):
                    self.assertNotIn("continue-on-error", job)
                    self.assertNotIn("if", job)

    def test_top_level_permissions(self) -> None:
        for name, wf in self.loaded.items():
            with self.subTest(workflow=name):
                self.assertIn(wf.get("permissions"), ({}, {"contents": "read"}))

    def test_job_permissions_are_read_or_none(self) -> None:
        for name, wf in self.loaded.items():
            for job_id, job in wf["jobs"].items():
                with self.subTest(workflow=name, job=job_id):
                    if "permissions" not in job:
                        continue
                    perms = job["permissions"]
                    self.assertIsInstance(perms, dict)
                    for scope, value in perms.items():
                        self.assertIn(value, ("read", "none"), scope)

    def test_no_run_merges(self) -> None:
        for name, steps in every_workflow_steps():
            with self.subTest(workflow=name):
                for step in steps:
                    self.assertNotIn("gh pr merge", str(step.get("run", "")))

    def test_required_checks_file_is_exact(self) -> None:
        self.assertEqual(
            required_contexts(), ["lint", "secret-scan", GITGUARDIAN, "ci-gate"]
        )

    def test_each_required_context_is_one_job_check_name(self) -> None:
        names = [
            job.get("name", job_id)
            for wf in self.loaded.values()
            for job_id, job in wf["jobs"].items()
        ]
        for context in required_contexts():
            if context == GITGUARDIAN:
                continue
            with self.subTest(context=context):
                self.assertEqual(names.count(context), 1)

    def test_r14_paths_include_mirror_and_match_scripts_yml(self) -> None:
        self.assertIn(".github/required-status-checks", R14_PATHS)
        self.assertEqual(
            self.loaded["scripts.yml"][TRIGGER_KEY]["pull_request"]["paths"], R14_PATHS
        )


if __name__ == "__main__":
    unittest.main()
