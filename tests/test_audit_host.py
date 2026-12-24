"""audits/host.json: what a machine needs to run the audits.

Another repo's Ansible role reads the file, so each fact the audit code also states is
compared with the code here, and the file holds no Lean, Mathlib or kernel version.
"""

import ast
import importlib.util
import json
import math
import re
import sys
import unittest
from pathlib import Path
from types import SimpleNamespace
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = REPO_ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))  # audit_external imports its siblings
_spec = importlib.util.spec_from_file_location(
    "audit_external_for_host", SCRIPTS / "audit_external.py"
)
assert _spec is not None and _spec.loader is not None
audit_external = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = audit_external
_spec.loader.exec_module(audit_external)
audit_toolchain = audit_external.audit_toolchain

HOST = REPO_ROOT / "audits" / "host.json"
AUDIT_SCRIPTS = (
    "audit_external.py",
    "audit_mathlib.py",
    "audit_toolchain.py",
    "audit_toolchain_cli.py",
)
KEYS = {
    "schema",
    "about",
    "os",
    "apt",
    "commands",
    "path",
    "apparmor_profiles",
    "sysctl",
    "groups",
    "linger",
    "limits",
    "memory",
    "disk",
}
STAGES = {"audit", "build"}
# Lower-case words that start a list in the audit scripts and are not host programs.
NOT_HOST_PROGRAMS = {
    "clone": "a git subcommand's arguments",
    "ir": "a directory of a built tree",
    "lean": "a pinned toolchain's binary, inside the sandbox",
    "leanc": "a pinned toolchain's binary, inside the sandbox",
    "lib": "a directory of a built tree",
}
SHELL_WORDS = {"exit", "printf", "shift"}
# A command word follows the start of a shell text, an operator, `(`, `{` or a keyword.
COMMAND_WORD = re.compile(
    r"(?:^|[;|&({\n]|\b(?:if|then|else|elif|do|while|until|exec)\b)"
    r"\s*(?!(?:if|then|else|elif|do|while|until|exec)\b)([a-z/][a-z0-9_/-]*)\b(?!=)"
)


def _program(word: str) -> str:
    """`/usr/bin/cut` and `cut` are the same program."""
    return word.rsplit("/", 1)[-1] if word.startswith("/") else word


def _shell_programs(text: str) -> set[str]:
    return {_program(word) for word in COMMAND_WORD.findall(text)} - SHELL_WORDS


def load() -> dict[str, Any]:
    return json.loads(HOST.read_text(encoding="utf-8"))


def _entries(doc: dict[str, Any]) -> list[tuple[str, dict[str, Any]]]:
    """Every fact in the file, with the key it sits under."""
    found: list[tuple[str, dict[str, Any]]] = []
    for key, value in doc.items():
        if isinstance(value, dict):
            found.append((key, value))
        elif isinstance(value, list):
            found += [(key, entry) for entry in value]
    return found


class HostFileTests(unittest.TestCase):
    def setUp(self) -> None:
        self.doc = load()

    def names(self, key: str) -> list[str]:
        return [entry["name"] for entry in self.doc[key]]

    def test_shape(self) -> None:
        self.assertEqual(set(self.doc), KEYS)
        self.assertEqual(self.doc["schema"], 1)

    def test_every_entry_says_why(self) -> None:
        entries = _entries(self.doc)
        self.assertGreater(len(entries), 20)
        for key, entry in entries:
            with self.subTest(key=key, entry=entry):
                self.assertIsInstance(entry["why"], str)
                self.assertGreater(len(entry["why"]), 10)

    def test_names_are_unique(self) -> None:
        for key in ("apt", "commands", "sysctl", "groups"):
            names = self.names(key)
            self.assertTrue(names, key)
            self.assertEqual(len(names), len(set(names)), key)

    def test_each_command_has_a_known_provider_and_stage(self) -> None:
        providers = {*self.names("apt"), "elan", "docker"}
        for command in self.doc["commands"]:
            with self.subTest(command["name"]):
                self.assertIn(command["provider"], providers)
                self.assertIn(command["stage"], STAGES)

    def test_no_lean_or_mathlib_version(self) -> None:
        text = HOST.read_text(encoding="utf-8")
        self.assertIsNone(re.search(r"leanprover|\bv4\.\d+|[0-9a-f]{40}", text))


class HostFileMatchesTheCodeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.doc = load()
        self.commands = {entry["name"] for entry in self.doc["commands"]}

    def test_every_self_test_tool_is_listed(self) -> None:
        ctx: Any = SimpleNamespace(sandbox=SimpleNamespace(scope=True))
        tools = set(audit_external._s0_tools(ctx))
        self.assertIn("systemd-run", tools)
        self.assertLessEqual(tools, self.commands)

    def test_every_program_the_scripts_start_is_listed(self) -> None:
        started = set()
        for name in AUDIT_SCRIPTS:
            tree = ast.parse((SCRIPTS / name).read_text(encoding="utf-8"))
            for node in ast.walk(tree):
                if isinstance(node, ast.List) and node.elts:
                    first = node.elts[0]
                    if isinstance(first, ast.Constant) and isinstance(first.value, str):
                        started.add(_program(first.value))
        programs = {word for word in started if re.fullmatch(r"[a-z][a-z0-9-]*", word)}
        self.assertLessEqual(set(NOT_HOST_PROGRAMS), programs)
        self.assertEqual(programs - set(NOT_HOST_PROGRAMS) - self.commands, set())

    def test_every_program_of_the_step_wrapper_is_listed(self) -> None:
        programs = _shell_programs(audit_external.SCOPE_WRAPPER)
        self.assertEqual(programs, {"cat", "cut", "sed"})
        self.assertLessEqual(programs, self.commands)

    def test_the_wrapper_scan_sees_every_command_position(self) -> None:
        cases = {
            "x && awk y": {"x", "awk"},
            "x || awk y": {"x", "awk"},
            "x | tee y": {"x", "tee"},
            "a; sha256sum x": {"a", "sha256sum"},
            "$(dpkg-query -W)": {"dpkg-query"},
            "if test 1; then nproc; else id; fi": {"test", "nproc", "id", "fi"},
            "exec /usr/bin/newtool": {"newtool"},
            "a=1; b=$(cut -d: x)": {"cut"},
        }
        for text, programs in cases.items():
            with self.subTest(text):
                self.assertEqual(_shell_programs(text), programs)

    def test_memory_matches_the_tool(self) -> None:
        source = (SCRIPTS / "audit_external.py").read_text(encoding="utf-8")
        caps = re.findall(r'"MemoryMax=(\d+)G"', source)
        self.assertEqual(caps, [str(self.doc["memory"]["step_cap_gib"])])
        self.assertEqual(
            self.doc["memory"]["gib_per_c10_worker"],
            audit_external.WORKER_MEMORY / 2**30,
        )

    def test_the_recorded_peak_matches_the_published_runs(self) -> None:
        peaks = [
            check["peak_rss_kb"] or 0
            for path in (REPO_ROOT / "docs" / "audits").glob("*/runs/*/results.json")
            for check in json.loads(path.read_text(encoding="utf-8"))["checks"]
        ]
        self.assertGreater(len(peaks), 100)
        self.assertEqual(
            self.doc["memory"]["largest_recorded_step_gib"],
            math.ceil(max(peaks) / 2**20),
        )

    def test_os_matches_the_pinned_build_image(self) -> None:
        dockerfile = REPO_ROOT / "audits" / "toolchain" / "Dockerfile"
        first = dockerfile.read_text(encoding="utf-8").splitlines()[0]
        host = self.doc["os"]
        self.assertTrue(
            first.startswith(f"FROM {host['id']}:{host['version']}@sha256:"), first
        )
        audit_toolchain.check_platform(lambda: (0, host["arch"]))
        with self.assertRaises(audit_toolchain.ToolchainError):
            audit_toolchain.check_platform(lambda: (0, "aarch64"))


if __name__ == "__main__":
    unittest.main()
