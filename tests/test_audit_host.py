"""audits/host.json: what a machine needs to run the audits.

Another repo's Ansible role reads the file, so each fact the audit code also states is
compared with the code here, and the file holds no Lean, Mathlib or kernel version.
"""

import ast
import importlib.util
import json
import math
import re
import subprocess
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
    "systemd",
    "limits",
    "memory",
    "disk",
}
# The reader outside this repo refuses any other stage, and any key it does not know.
# So `make audit-away` has no stage of its own: what it needs is under `audit`.
STAGES = {"audit", "build"}
# Lower-case words that start a list in the audit scripts and are not host programs.
NOT_HOST_PROGRAMS = {
    "clone": "a git subcommand's arguments",
    "ir": "a directory of a built tree",
    "lean": "a pinned toolchain's binary, inside the sandbox",
    "leanc": "a pinned toolchain's binary, inside the sandbox",
    "lib": "a directory of a built tree",
}
# The shell text around every measured step runs cat, cut and sed on the host. When it
# changes, check its programs against host.json by eye, then update this copy.
REVIEWED_WRAPPER = (
    "out=$1; "
    "shift; "
    '"$@"; '
    "rc=$?; "
    "cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); "
    '{ printf "peak=%s\\n" "$(cat "$cg/memory.peak")"; '
    'printf "oom=%s\\n" "$(sed -n "s/^oom_kill //p" "$cg/memory.events")"; '
    '} > "$out"; '
    "exit $rc"
)
WRAPPER_PROGRAMS = {"cat", "cut", "sed"}
# The same for the two shell lines of `make audit-away`: the one in each job's scope
# starts cat, cut and rm on the host; the one in its sandbox is shell builtins only.
REVIEWED_AWAY_COPY = (
    "_out=$1; shift; "
    'exec 3>&2 2>/dev/null; (exec "$@" 2>&3 3>&-); _rc=$?; '
    "_cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); "
    "for _f in memory.peak memory.swap.peak memory.events memory.swap.events; do "
    'cat "$_cg/$_f" > "$_out/$_f" || rm -f "$_out/$_f"; done; '
    "exit $_rc"
)
REVIEWED_AWAY_MARKS = (
    "exec 9>&0 </dev/null; "
    'printf "begin %s %s %s\\n" "$1" "$2" "$3" >&9 || exit 125; '
    "_audit_nonce=$3; shift 3; unset PWD; "
    'exec 3>&2 2>/dev/null; (exec "$@" 2>&3 3>&- 9>&-); _audit_rc=$?; '
    'printf "end %s %s\\n" "$_audit_nonce" "$_audit_rc" >&9; '
    'exit "$_audit_rc"'
)
AWAY_COPY_PROGRAMS = {"cat", "cut", "rm"}
# What `make audit-away` borrows from the home tool, by the name it calls it with.
BORROWED_PROGRAMS = {"_tree_clean": "git", "pressure_killer": "systemctl"}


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

    def test_systemd_entries_have_the_shape_the_ansible_role_reads(self) -> None:
        units = [entry["unit"] for entry in self.doc["systemd"]]
        self.assertEqual(len(units), len(set(units)))
        for entry in self.doc["systemd"]:
            with self.subTest(entry["unit"]):
                self.assertEqual(set(entry), {"unit", "settings", "stage", "why"})
                self.assertTrue(entry["unit"].endswith(".service"))
                self.assertIn(entry["stage"], STAGES)
                self.assertLessEqual(set(entry["settings"].values()), {"auto", "kill"})

    def test_each_command_has_a_known_provider_and_stage(self) -> None:
        providers = {*self.names("apt"), "elan", "docker"}
        for command in self.doc["commands"]:
            with self.subTest(command["name"]):
                self.assertIn(command["provider"], providers)
                self.assertIn(command["stage"], STAGES)

    def test_no_lean_or_mathlib_version(self) -> None:
        text = HOST.read_text(encoding="utf-8")
        self.assertIsNone(re.search(r"leanprover|\bv4\.\d+|[0-9a-f]{40}", text))


def entries_of(family: str) -> set[str]:
    """The checks and modules of a family with a `needs_memory_gib` entry of their own."""
    path = REPO_ROOT / "audits" / family / "audit.json"
    return set(json.loads(path.read_text(encoding="utf-8")).get("needs_memory_gib", {}))


def steps_without_an_entry(
    doc: dict[str, Any], entries: set[str]
) -> list[dict[str, Any]]:
    """A run's checks but those with an entry, C10 by the module its peak is from."""
    return [
        check
        for check in doc["checks"]
        if check["id"] not in entries
        and (check.get("c10") or {}).get("peak_module") not in entries
    ]


def _texts(nodes: list[Any]) -> list[str]:
    """The strings among the literal `nodes`."""
    values = [node.value for node in nodes if isinstance(node, ast.Constant)]
    return [value for value in values if isinstance(value, str)]


def away_programs() -> set[str]:
    """What `make audit-away` starts on its host: the Makefile's shell and recipe, the
    argument lists and `/bin` paths of its script, its shell line and what it borrows."""
    makefile = (REPO_ROOT / "Makefile").read_text(encoding="utf-8")
    shell = re.search(r"^SHELL := /bin/(\w+)$", makefile, re.MULTILINE)
    recipe = re.search(r"^audit-away:\n((?:\t.*\n)+)", makefile, re.MULTILINE)
    assert shell is not None and recipe is not None
    assert "$(NOGIT) python3 scripts/audit_away.py" in recipe[1]
    found = {"make", shell[1], "env", "python3"}
    source = (SCRIPTS / "audit_away.py").read_text(encoding="utf-8")
    nodes = list(ast.walk(ast.parse(source)))
    heads = [n.elts[0] for n in nodes if isinstance(n, ast.List) and n.elts]
    found |= {word for word in _texts(heads) if re.fullmatch(r"[a-z][a-z0-9-]*", word)}
    paths = [word for word in _texts(nodes) if re.fullmatch(r"/bin/[a-z]+", word)]
    found |= {path.removeprefix("/bin/") for path in paths}
    for name, program in BORROWED_PROGRAMS.items():
        assert f"home.{name}(" in source, name
        found.add(program)
    return found | AWAY_COPY_PROGRAMS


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
                        started.add(
                            first.value.rsplit("/", 1)[-1]
                            if first.value.startswith("/")
                            else first.value
                        )
        programs = {word for word in started if re.fullmatch(r"[a-z][a-z0-9-]*", word)}
        self.assertLessEqual(set(NOT_HOST_PROGRAMS), programs)
        self.assertEqual(programs - set(NOT_HOST_PROGRAMS) - self.commands, set())

    def test_the_step_wrapper_is_the_reviewed_one(self) -> None:
        self.assertEqual(audit_external.SCOPE_WRAPPER, REVIEWED_WRAPPER)
        self.assertLessEqual(WRAPPER_PROGRAMS, self.commands)

    def test_every_program_audit_away_starts_is_under_stage_audit(self) -> None:
        programs = away_programs()
        self.assertLessEqual(
            {"bash", "bwrap", "git", "sh", "systemd-run", "true"}, programs
        )
        listed = {
            entry["name"]: entry["provider"]
            for entry in self.doc["commands"]
            if entry["stage"] == "audit"
        }
        self.assertEqual(programs - set(listed), set())
        packages = {entry["name"] for entry in self.doc["apt"]}
        self.assertEqual({listed[name] for name in programs} - packages, set())
        self.assertIn("make audit-away", self.doc["about"])

    def test_the_away_shell_lines_are_the_reviewed_ones(self) -> None:
        # in its own process: importing it here would bind a second `audit_external`
        code = (
            "import json, audit_away; "
            "print(json.dumps([audit_away.SCOPE_COPY, audit_away.SHELL_LINE]))"
        )
        done = subprocess.run(
            [sys.executable, "-B", "-c", code],
            cwd=SCRIPTS,
            capture_output=True,
            text=True,
            timeout=60,
            check=True,
        )
        self.assertEqual(
            json.loads(done.stdout), [REVIEWED_AWAY_COPY, REVIEWED_AWAY_MARKS]
        )

    def test_memory_matches_the_tool(self) -> None:
        source = (SCRIPTS / "audit_external.py").read_text(encoding="utf-8")
        self.assertEqual(
            self.doc["memory"]["step_reserve_gib"],
            audit_external.STEP_RESERVE / 2**30,
        )
        self.assertEqual(
            self.doc["memory"]["swap"], "off for every step that runs in a scope"
        )
        self.assertIn('"MemorySwapMax=0"', source)
        self.assertNotRegex(source, r"MemoryMax=\d+G")
        self.assertEqual(
            self.doc["memory"]["gib_per_c10_worker"],
            audit_external.WORKER_MEMORY / 2**30,
        )
        why = self.doc["memory"]["why"]
        cap = f"fixed {audit_external.WORKER_MEMORY >> 30} GiB"
        for said in (
            cap,
            "local git commands",
            "S0's curl request",
            "S0's allocation probe",
            "before the",
        ):
            self.assertIn(said, why)

    def test_the_recorded_peak_matches_the_published_runs(self) -> None:
        peaks = [
            check["peak_rss_kb"] or 0
            for path in (REPO_ROOT / "docs" / "audits").glob("*/runs/*/results.json")
            for check in steps_without_an_entry(
                json.loads(path.read_text(encoding="utf-8")),
                entries_of(path.parts[-4]),
            )
        ]
        self.assertGreater(len(peaks), 100)
        self.assertEqual(
            self.doc["memory"]["largest_recorded_step_gib"],
            math.ceil(max(peaks) / 2**20),
        )

    def test_a_step_with_an_entry_is_not_compared(self) -> None:
        c10 = {"id": "C10", "c10": {"peak_module": "A.B"}}
        doc = {"checks": [{"id": "C9"}, {"id": "C12"}, c10]}
        self.assertEqual(steps_without_an_entry(doc, {"C9", "A.B"}), [{"id": "C12"}])
        self.assertEqual(steps_without_an_entry(doc, {"A.C"}), doc["checks"])

    def test_the_oomd_settings_are_the_ones_the_tool_requires(self) -> None:
        entries = {entry["unit"]: entry for entry in self.doc["systemd"]}
        wanted = dict.fromkeys(audit_external.PRESSURE_SETTINGS, "auto")
        self.assertEqual(entries["user@.service"]["settings"], wanted)
        self.assertEqual(entries["user@.service"]["stage"], "audit")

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
