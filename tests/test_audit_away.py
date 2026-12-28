"""Tests of scripts/audit_away.py: running a package's jobs on another machine (R24, R25).

The package is built here, and each checker in it is a small shell script. Most tests
put a fake `bwrap` and `systemd-run` on PATH: they take the real argument lists, run the
real shell line and the checker without any sandbox, and write the cgroup files a test
asks for. `RealAwayTests` uses the real tools.
"""

from __future__ import annotations

import contextlib
import dataclasses
import hashlib
import importlib.util
import io
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import unittest
from collections.abc import Callable
from pathlib import Path
from typing import Any
from unittest import mock

from test_audit_external import require_sandbox

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = REPO_ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))  # audit_away imports its siblings


def _load(name: str) -> Any:
    """The script `name`, once: another test module may already hold it."""
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(name, SCRIPTS / f"{name}.py")
        assert spec is not None and spec.loader is not None
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
    return sys.modules[name]


audit_external = _load("audit_external")
audit_pack = _load("audit_pack")
audit_away = _load("audit_away")
audit_jobs = sys.modules["audit_jobs"]

CHECKER = "/audit/toolchain/bin/leanchecker"
L4L = "/audit/bin/lean4lean"
MODULE = "Fib.Basic"
SHA = "a" * 40

# A checker prints what the home rules want of C9, C15 or a module.
PASSING = """#!/bin/sh
printf 'replaying %s with --fresh\\n' "$3"
"""
PASSING_MODULE = """#!/bin/sh
printf 'replaying %s\\nchecked 3 declarations\\n' "$2"
"""

FAKE_BWRAP = """
import os, sys

LOADED = "linux-vdso.so.1 (0x1)\\n\\tlibc.so.6 => {lib} (0x2)\\n"
argv = sys.argv[1:]
if argv == ["--version"]:
    print("bubblewrap 9.9.9")
    sys.exit(0)
cut = argv.index("--")
options, command = argv[:cut], argv[cut + 1:]
env, binds, at = {{}}, {{}}, 0
while at < len(options):
    option = options[at]
    if option == "--setenv":
        env[options[at + 1]] = options[at + 2]
    if option in ("--ro-bind", "--bind"):
        binds[options[at + 2]] = options[at + 1]
    at += 1
if command[0].endswith("ld-linux-x86-64.so.2"):
    print(LOADED.format(lib={lib!r}), end="")
    sys.exit(0)
def host(word):
    for inside in binds:
        if word == inside or word.startswith(inside + "/"):
            return binds[inside] + word[len(inside):]
    return word
with open({log!r}, "a") as log:
    log.write(repr((sys.argv[1:], sorted(binds))) + "\\n")
os.chdir(binds["/audit"])
env["PWD"] = os.getcwd()
os.execve(command[0], [host(word) for word in command], env)
"""

FAKE_SYSTEMD = """
import json, os, subprocess, sys

argv = sys.argv[1:]
if argv == ["--version"]:
    print("systemd 999 (fake)")
    sys.exit(0)
at = argv.index("-c")
out, rest = argv[at + 3], argv[at + 4:]
after = rest[rest.index("--") + 1:]
name = after[4] if len(after) > 4 else "trace"
with open({log!r}, "a") as log:
    log.write(json.dumps([name, sys.argv[1:]]) + "\\n")
done = subprocess.run(rest, check=False)
figures = {{"memory.peak": "4096\\n", "memory.swap.peak": "0\\n",
           "memory.events": "oom 0\\noom_kill 0\\n", "memory.swap.events": "max 0\\n"}}
asked = os.path.join({cgroups!r}, name + ".json")
if os.path.exists(asked):
    with open(asked) as handle:
        figures.update(json.load(handle))
for file, text in figures.items():
    if text is not None:
        with open(os.path.join(out, file), "w") as handle:
            handle.write(text)
sys.exit(done.returncode if done.returncode >= 0 else 128 - done.returncode)
"""


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class Built:
    """A package of jobs written the way `audit-pack` writes one."""

    def __init__(self, root: Path) -> None:
        self.root = root
        self.jobs: dict[str, dict[str, Any]] = {}
        self.expected: dict[str, list[str]] = {"dupskips": [], "dupproofs": []}

    def add(
        self,
        name: str,
        script: str,
        limit_gib: int | None = None,
        seconds: int = 60,
        extra: int = 0,
    ) -> None:
        """A job whose checker is `script`; each job has its own checker path. It lists
        three files and `extra` more."""
        check = name in audit_jobs.MOVABLE_CHECKS
        checker = f"{CHECKER}-{name}" if check else f"{L4L}-{name}"
        args = ("-v", "--fresh", "Fib") if check else ("--verbose", name)
        data = {
            checker: (script.encode(), 0o755),
            "/audit/sol/Fib/Basic.olean": (b"solution", 0o644),
            f"/audit/sol/Own/{name}.olean": (name.encode(), 0o644),
        }
        for at in range(extra):
            data[f"/audit/sol/Own/{name}{at}.olean"] = (b"more", 0o644)
        for inside, (content, mode) in data.items():
            self.write(f"files{inside}", content, mode)
        job = audit_jobs.Job(
            name=name,
            checker=checker,
            args=args,
            search_path=("/audit/sol",),
            env=(("LEAN_PATH", "/audit/sol"), ("HOME", "/home/audit")),
            files=tuple(
                (inside, sha(content)) for inside, (content, _) in data.items()
            ),
        )
        self.write(f"jobs/{name}.job.txt", audit_jobs.render(job).encode(), 0o644)
        self.jobs[name] = {
            "hash": audit_jobs.job_hash(job),
            "limit_gib": limit_gib,
            "seconds": seconds,
        }
        self.document()

    def write(self, rel: str, data: bytes, mode: int) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        path.chmod(mode)

    def document(self) -> None:
        files = {
            path.relative_to(self.root).as_posix(): {
                "size": path.stat().st_size,
                "sha256": sha(path.read_bytes()),
            }
            for path in sorted(self.root.rglob("*"))
            if path.is_file() and path.name != "PACKAGE.json"
        }
        document = {
            "package_version": 1,
            "family": "fib",
            "repo": "https://github.com/brujack/math-proofs.git",
            "sha": SHA,
            "toolchain": "leanprover/lean4:v4.36.0",
            "jobs": self.jobs,
            "expected": self.expected,
            "files": files,
        }
        self.write("PACKAGE.json", audit_pack.render(document), 0o644)


class AwayCase(unittest.TestCase):
    """A package in a temporary directory and `audit_away.main` over it."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()
        self.built = Built(self.base / "package")
        self.out = self.base / "results"
        self.printed, self.warned = io.StringIO(), io.StringIO()
        self.maps = self.base / "max_map_count"
        self.maps.write_text("1048576\n")
        self.patch(audit_away, "MAX_MAP_COUNT", new=self.maps, create=True)
        self.patch(audit_external, "_tree_clean", return_value=True)
        self.patch(audit_external, "pressure_killer", return_value=None)
        self.patch(audit_external, "mem_available_bytes", return_value=64 << 30)
        self.patch(audit_external, "_hostname", return_value="rented-box-7")
        self.patch(Path, "home", return_value=self.base / "home" / "someone")

    def patch(self, target: Any, name: str, **how: Any) -> Any:
        patcher = mock.patch.object(target, name, **how)
        self.addCleanup(patcher.stop)
        return patcher.start()

    def argv(self, *extra: str) -> list[str]:
        return [
            "--package",
            str(self.built.root),
            "--out",
            str(self.out),
            "--host-note",
            "own",
            *extra,
        ]

    def main(self, *extra: str) -> int:
        with (
            contextlib.redirect_stdout(self.printed),
            contextlib.redirect_stderr(self.warned),
        ):
            return audit_away.main(self.argv(*extra))

    def results(self, name: str) -> list[dict[str, Any]]:
        found = sorted(self.out.glob(f"*-{name}/result.json"))
        return [json.loads(path.read_text()) | {"dir": path.parent} for path in found]

    def result(self, name: str) -> dict[str, Any]:
        found = self.results(name)
        self.assertEqual(len(found), 1, self.warned.getvalue())
        return found[0]

    def expected_marks(self, result: dict[str, Any]) -> str:
        name, nonce = result["name"], result["nonce"]
        begin = f"begin {name} {result['job_hash']} {nonce}"
        return f"{begin}\nend {nonce} 0\n"

    def left_beside(self) -> list[str]:
        return sorted(p.name for p in self.base.glob("package.job-*"))


class FakeCase(AwayCase):
    def setUp(self) -> None:
        super().setUp()
        tools = self.base / "tools"
        tools.mkdir()
        self.cgroups = self.base / "cgroups"
        self.cgroups.mkdir()
        self.lib = self.base / "libc.so.6"
        self.lib.write_bytes(b"a library")
        self.bwrap_log = self.base / "bwrap.log"
        self.systemd_log = self.base / "systemd.log"
        scripts = {
            "bwrap": FAKE_BWRAP.format(lib=str(self.lib), log=str(self.bwrap_log)),
            "systemd-run": FAKE_SYSTEMD.format(
                cgroups=str(self.cgroups), log=str(self.systemd_log)
            ),
        }
        for name, body in scripts.items():
            (tools / name).write_text(f"#!{sys.executable}\n{body}")
            (tools / name).chmod(0o755)
        path = f"{tools}:{os.environ['PATH']}"
        patcher = mock.patch.dict(os.environ, {"PATH": path})
        self.addCleanup(patcher.stop)
        patcher.start()
        self.patch(audit_away, "LIBRARY_ROOT", new=self.base, create=True)

    def refused(self, part: str, *extra: str) -> None:
        self.assertEqual(self.main(*extra), 2, self.warned.getvalue())
        self.assertIn(part, self.warned.getvalue())
        self.assertIn("audit-away: refused: ", self.warned.getvalue())
        self.assertFalse(self.systemd_log.exists(), "a job was started")
        self.assertEqual(list(self.out.glob("*/")), [])
        self.assertEqual(self.left_beside(), [])

    def scopes(self) -> list[tuple[str, list[str]]]:
        """(job, `probe` or `trace`, systemd-run's arguments) of each scope started."""
        if not self.systemd_log.exists():
            return []
        lines = self.systemd_log.read_text().splitlines()
        return [(name, argv) for name, argv in map(json.loads, lines)]

    def started(self) -> list[str]:
        return [n for n, _ in self.scopes() if n not in ("probe", "trace")]

    def cgroup(self, name: str, **files: str | None) -> None:
        named = {key.replace("_", "."): value for key, value in files.items()}
        named = {k.replace("swap_", "swap."): v for k, v in named.items()}
        (self.cgroups / f"{name}.json").write_text(json.dumps(named))


class TestResult(FakeCase):
    def test_a_passing_check_and_module(self) -> None:
        self.built.add("C9", PASSING)
        self.built.add(MODULE, PASSING_MODULE)
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        for name in ("C9", MODULE):
            result = self.result(name)
            self.assertEqual((result["status"], result["reason"]), ("pass", ""))
            self.assertEqual(result["job_hash"], self.built.jobs[name]["hash"])
            self.assertEqual(result["package_job_hash"], result["job_hash"])
        self.assertEqual(self.left_beside(), [])

    def test_the_fields_and_the_files(self) -> None:
        self.built.add("C9", PASSING, limit_gib=4)
        self.assertEqual(self.main("--limits", "C9=2"), 0, self.warned.getvalue())
        result = self.result("C9")
        folder = result["dir"]
        document = (self.built.root / "PACKAGE.json").read_bytes()
        self.assertEqual(result["result_version"], 1)
        self.assertEqual(result["package_sha256"], sha(document))
        self.assertEqual(
            (result["name"], result["family"], result["sha"]), ("C9", "fib", SHA)
        )
        self.assertEqual(result["exit_status"], 0)
        self.assertFalse(result["timed_out"])
        self.assertEqual(result["host_note"], "own")
        self.assertEqual(result["limits"]["memory_bytes"], 2 << 30)
        self.assertEqual(result["limits"]["entry_gib"], 4)
        self.assertEqual(result["limits"]["seconds"], 60)
        self.assertEqual(result["limits"]["stream_bytes"], 16 << 20)
        self.assertIn("MemoryMax=2147483648", result["scope"])
        self.assertIn("MemorySwapMax=0", result["scope"])
        self.assertIn("OOMPolicy=continue", result["scope"])
        self.assertIn("--expand-environment=no", result["scope"])
        self.assertIn("--unshare-all", result["sandbox"])
        self.assertNotIn("--share-net", result["sandbox"])
        self.assertNotIn("--bind", result["sandbox"])
        self.assertIn("RuntimeMaxSec=120", result["scope"])
        self.assertIn("KillSignal=SIGKILL", result["scope"])
        self.assertEqual(result["command"][1:], ["-v", "--fresh", "Fib"])
        self.assertRegex(result["started"], r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$")
        self.assertRegex(result["ended"], r"Z$")
        self.assertIn("scripts/audit_away.py", result["scripts"])
        self.assertIn("scripts/audit_external.py", result["scripts"])
        self.assertEqual(result["systemd_version"], "systemd 999 (fake)")
        self.assertEqual(result["bwrap_version"], "bubblewrap 9.9.9")
        for key in ("cpu_model", "mem_total_kb", "kernel", "swaps", "process_limits"):
            self.assertIn(key, result)
        self.assertEqual(result["libraries"]["<parent>/libc.so.6"], sha(b"a library"))
        self.assertIn("/lib64/ld-linux-x86-64.so.2", result["libraries"])
        written = {
            p.relative_to(folder).as_posix(): sha(p.read_bytes())
            for p in folder.rglob("*")
            if p.is_file() and p.name != "result.json"
        }
        self.assertEqual(result["files"], written)
        self.assertEqual(
            sorted(written),
            [
                "cgroup/memory.events",
                "cgroup/memory.peak",
                "cgroup/memory.swap.events",
                "cgroup/memory.swap.peak",
                "job.txt",
                "marks",
                "stderr",
                "stdout",
            ],
        )
        self.assertEqual((folder / "marks").read_text(), self.expected_marks(result))
        self.assertEqual(
            (folder / "job.txt").read_text(),
            (self.built.root / "jobs/C9.job.txt").read_text(),
        )

    def test_the_checker_gets_exactly_the_job(self) -> None:
        script = (
            PASSING
            + "tr '\\0' '\\n' < /proc/$$/environ >&2\nprintf '%s\\n' \"$0\" \"$@\" >&2\n"
        )
        self.built.add("C9", script)
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        result = self.result("C9")
        err = (result["dir"] / "stderr").read_text()
        names = {line.partition("=")[0] for line in err.splitlines() if "=" in line}
        self.assertEqual(names, {"HOME", "LEAN_PATH"})
        self.assertNotIn(result["nonce"], err)
        self.assertNotIn(result["job_hash"], err)

    def test_the_result_is_on_disk_before_the_checker_starts(self) -> None:
        seen = self.base / "seen.json"
        self.built.add("C9", PASSING + f"cp {self.out}/*-C9/result.json {seen}\n")
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        early, final = json.loads(seen.read_text()), self.result("C9")
        self.assertEqual(
            (early["status"], early["reason"]), ("error", "started, not finished")
        )
        self.assertEqual(early["nonce"], final["nonce"])
        self.assertEqual((early["exit_status"], early["ended"]), (None, None))
        self.assertEqual(early["files"], {"job.txt": final["files"]["job.txt"]})

    def test_the_exit_status_survives_our_later_crash(self) -> None:
        self.built.add("C9", PASSING)
        self.built.add("C15", PASSING + "sleep 30\n", seconds=1)
        self.patch(audit_away, "_names_found", side_effect=RuntimeError("late"))
        self.assertEqual(self.main(), 1)
        ended, late = self.result("C9"), self.result("C15")
        # nothing searched the streams, so the reason may not quote anything
        self.assertEqual(ended["reason"], audit_away.HIDDEN_REASON)
        self.assertEqual((ended["exit_status"], ended["timed_out"]), (0, False))
        self.assertEqual((late["exit_status"], late["timed_out"]), (None, True))

    def test_the_nonce_is_new_for_each_start(self) -> None:
        self.built.add("C9", PASSING)
        self.main()
        self.main()
        first, second = self.results("C9")
        self.assertNotEqual(first["nonce"], second["nonce"])
        self.assertGreaterEqual(len(first["nonce"]), 32)

    def test_no_host_name_or_home_path_outside_the_streams(self) -> None:
        home = self.base / "home" / "someone"
        script = PASSING + f"echo on rented-box-7\necho {home}/x >&2\n"
        self.built.add("C9", script)
        self.patch(
            audit_away, "_swaps", return_value=f"{home}/swapfile on rented-box-7\n"
        )
        self.main()
        result = self.result("C9")
        self.assertEqual(result["names_found"], {"stdout": True, "stderr": True})
        self.assertEqual(result["swaps"], "~/swapfile on <host>\n")
        text = (result["dir"] / "result.json").read_text()
        self.assertNotIn("rented-box-7", text)
        self.assertNotIn(str(home), text)
        self.assertNotIn(str(self.base), text)
        self.assertIn("<parent>/package.job-", text)
        self.assertIn("rented-box-7", (result["dir"] / "stdout").read_text())

    def test_a_reason_quotes_nothing_unless_both_streams_are_clear(self) -> None:
        self.patch(audit_external, "_hostname", return_value="rented-box-7")
        self.built.add("C9", PASSING + "echo on rented-box-7 >&2\nexit 1\n")
        self.built.add("C15", PASSING + "exit 1\n")
        self.main()
        self.assertEqual(self.result("C9")["reason"], audit_away.HIDDEN_REASON)
        self.assertEqual(self.result("C9")["status"], "fail")
        self.assertNotEqual(self.result("C15")["reason"], audit_away.HIDDEN_REASON)

    def test_the_scrub_matches_a_host_name_where_the_search_does(self) -> None:
        self.patch(audit_external, "_hostname", return_value="rented-box-7")
        self.patch(audit_away, "_swaps", return_value="/dev/xrented-box-7_swap\n")
        self.built.add("C9", PASSING)
        self.main()
        self.assertEqual(self.result("C9")["swaps"], "/dev/x<host>_swap\n")

    def test_the_job_s_command_is_never_scrubbed(self) -> None:
        self.patch(audit_external, "_hostname", return_value="audit")
        self.built.add("C9", PASSING)
        self.main()
        result = self.result("C9")
        job = (result["dir"] / "job.txt").read_text()
        self.assertIn(f"checker {result['command'][0]}\n", job)
        self.assertNotIn("<host>", json.dumps([result["command"], result["env"]]))

    def test_names_not_in_the_streams(self) -> None:
        self.built.add("C9", PASSING)
        self.main()
        self.assertEqual(
            self.result("C9")["names_found"], {"stdout": False, "stderr": False}
        )

    def test_a_short_host_name_counts_only_alone(self) -> None:
        self.patch(audit_external, "_hostname", return_value="ab")
        self.built.add("C9", PASSING + "echo cabbage /ab/x ab-1\n")
        self.built.add("C15", PASSING + "echo host ab: up >&2\n")
        self.main()
        self.assertFalse(self.result("C9")["names_found"]["stdout"])
        self.assertTrue(self.result("C15")["names_found"]["stderr"])

    def test_an_unreadable_machine_fact_is_null_with_a_reason(self) -> None:
        self.built.add("C9", PASSING)
        self.patch(audit_away, "SWAPS", new=self.base / "absent")
        self.main()
        result = self.result("C9")
        self.assertIsNone(result["swaps"])
        self.assertIn("swaps", result["unavailable"])

    def test_a_host_note_file(self) -> None:
        note = {
            "provider": "p",
            "instance_type": "t",
            "region": "r",
            "zone": "z",
            "image_id": "i",
        }
        (self.base / "note.json").write_text(json.dumps(note))
        self.built.add("C9", PASSING)
        self.main("--host-note", str(self.base / "note.json"))
        self.assertEqual(self.result("C9")["host_note"], note)


class TestStatus(FakeCase):
    def judged(self, script: str, name: str = "C9", **job: Any) -> tuple[str, str]:
        self.built.add(name, script, **job)
        code = self.main()
        result = self.result(name)
        self.assertEqual(code, 0 if result["status"] == "pass" else 1)
        return result["status"], result["reason"]

    def test_a_failing_checker(self) -> None:
        status, reason = self.judged("#!/bin/sh\necho bad >&2\nexit 1\n")
        self.assertEqual(status, "fail")
        self.assertIn("exited 1", reason)

    def test_a_checker_without_its_line(self) -> None:
        self.assertEqual(self.judged("#!/bin/sh\necho done\n")[0], "fail")

    def test_a_kernel_limit_is_no_judgment(self) -> None:
        script = (
            "#!/bin/sh\n"
            "echo \"uncaught exception: while replaying declaration 'x':\" >&2\n"
            "echo '(kernel) deterministic timeout' >&2\nexit 1\n"
        )
        status, reason = self.judged(script)
        self.assertEqual(status, "error")
        self.assertIn("deterministic timeout", reason)

    def test_killed(self) -> None:
        status, reason = self.judged(PASSING + "kill -9 $$\n")
        self.assertEqual((status, reason), ("error", "killed (signal 9)"))
        self.assertEqual(self.result("C9")["exit_status"], 137)
        self.assertEqual((self.result("C9")["dir"] / "stderr").read_text(), "")

    def test_cannot_run(self) -> None:
        status, reason = self.judged("#!/no/such/interpreter\n")
        self.assertEqual(status, "error")
        self.assertIn("could not run", reason)

    def test_out_of_memory(self) -> None:
        self.cgroup("C9", memory_events="oom 1\noom_kill 1\n")
        status, reason = self.judged(PASSING)
        self.assertEqual(
            (status, reason), ("error", "ran out of resources: out of memory")
        )

    def test_swap_used(self) -> None:
        self.cgroup("C9", memory_swap_peak="4096\n")
        status, reason = self.judged(PASSING)
        self.assertEqual(status, "error")
        self.assertIn("swap", reason)

    def test_unreadable_cgroup_files_are_no_pass(self) -> None:
        self.cgroup("C9", memory_swap_peak=None)
        status, reason = self.judged(PASSING)
        self.assertEqual(status, "error")
        self.assertIn("cgroup", reason)

    def test_a_failure_stays_one_without_cgroup_files(self) -> None:
        self.cgroup("C9", memory_peak=None)
        self.assertEqual(self.judged("#!/bin/sh\nexit 1\n")[0], "fail")

    def test_out_of_time(self) -> None:
        status, reason = self.judged(PASSING + "sleep 30\n", seconds=1)
        self.assertEqual((status, reason), ("error", "ran out of resources: timed out"))
        result = self.result("C9")
        self.assertTrue(result["timed_out"])
        self.assertIsNone(result["exit_status"])

    def test_cgroup_files_are_read_before_a_kill(self) -> None:
        group = self.base / "group"
        group.mkdir()
        for at, name in enumerate(audit_away.CGROUP_FILES):
            (group / name).write_text(f"{77 + at}\n")
        self.patch(audit_away, "_cgroup_dir", return_value=group)
        self.cgroup(
            "C9",
            memory_peak=None,
            memory_swap_peak=None,
            memory_events=None,
            memory_swap_events=None,
        )
        self.judged(PASSING + "sleep 30\n", seconds=1)
        folder = self.result("C9")["dir"]
        kept = {p.name: p.read_text() for p in (folder / "cgroup").iterdir()}
        self.assertEqual(
            kept,
            {
                "memory.peak": "77\n",
                "memory.swap.peak": "78\n",
                "memory.events": "79\n",
                "memory.swap.events": "80\n",
            },
        )
        self.assertIn("1", (group / "cgroup.kill").read_text())

    def test_a_stream_over_the_limit(self) -> None:
        self.patch(audit_away, "STREAM_MAX", new=1000)
        script = PASSING + "while :; do echo 0123456789012345678901234567890; done\n"
        status, reason = self.judged(script)
        self.assertEqual(status, "error")
        self.assertIn("stream", reason)

    def test_a_stream_over_the_limit_of_a_finished_checker(self) -> None:
        self.patch(audit_away, "STREAM_MAX", new=10)
        self.patch(audit_away, "POLL", new=0.5)
        status, reason = self.judged(PASSING)
        self.assertEqual(status, "error")
        self.assertIn("stream", reason)

    def test_a_checker_cannot_reach_the_marks(self) -> None:
        script = (
            PASSING
            + "echo x 2>/dev/null > /marks/marks\n"
            + "echo x 2>/dev/null > ../marks/marks\n"
            + "(echo forged >&9) 2>/dev/null\ntrue\n"
        )
        self.built.add("C9", script)
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        result = self.result("C9")
        self.assertEqual(
            (result["dir"] / "marks").read_text(), self.expected_marks(result)
        )

    def test_the_marks_can_only_be_added_to_through_the_shell(self) -> None:
        script = PASSING + "echo x 2>/dev/null > /proc/$PPID/fd/9\ntrue\n"
        status, reason = self.judged(script)
        self.assertEqual(status, "error")
        self.assertIn("mark", reason)
        marks = (self.result("C9")["dir"] / "marks").read_text()
        self.assertTrue(marks.startswith("begin C9 "), marks)

    def test_the_file_size_limit_of_the_child(self) -> None:
        self.built.add("C9", PASSING + "cat /proc/self/limits >&2\n")
        self.main()
        err = (self.result("C9")["dir"] / "stderr").read_text()
        limit = str((16 << 20) + (1 << 20))
        line = next(x for x in err.splitlines() if x.startswith("Max file size"))
        self.assertEqual(line.split()[3:5], [limit, limit])

    def test_a_full_disk_is_no_failure(self) -> None:
        flag = self.base / "full"
        real = shutil.disk_usage

        def usage(path: Any) -> Any:
            found = real(path)
            return found._replace(free=1 << 20) if flag.exists() else found

        self.patch(shutil, "disk_usage", side_effect=usage)
        status, reason = self.judged(f"#!/bin/sh\ntouch {flag}\nexit 1\n")
        self.assertEqual(status, "error")
        self.assertIn("disk", reason)

    def test_a_file_outside_the_list_is_not_there(self) -> None:
        self.built.add("C15", PASSING)  # brings sol/Own/C15.olean into the package
        self.built.add(
            "C9", "#!/bin/sh\ncat sol/Own/C15.olean || exit 1\n" + PASSING[10:]
        )
        self.assertEqual(self.main(), 1)
        self.assertEqual(self.result("C9")["status"], "fail")
        self.assertEqual(self.result("C15")["status"], "pass")

    def test_a_failing_beside_a_passing_job_together(self) -> None:
        self.built.add("C9", "#!/bin/sh\nsleep 0.3\nexit 1\n")
        self.built.add("C15", PASSING + "sleep 0.3\n")
        self.assertEqual(
            self.main("--together", "--limits", "C9=2,C15=2"),
            1,
            self.warned.getvalue(),
        )
        self.assertEqual(self.result("C9")["status"], "fail")
        self.assertEqual(self.result("C15")["status"], "pass")
        self.assertNotEqual(self.result("C9")["nonce"], self.result("C15")["nonce"])

    def test_together_runs_at_the_same_time(self) -> None:
        meet = self.base / "meet"
        meet.mkdir()
        wait = "#!/bin/sh\ntouch {0}/{1}\nwhile [ ! -e {0}/{2} ]; do sleep 0.05; done\n"
        self.built.add("C9", wait.format(meet, "a", "b") + PASSING[10:], seconds=20)
        self.built.add("C15", wait.format(meet, "b", "a") + PASSING[10:], seconds=20)
        self.assertEqual(self.main("--together", "--limits", "C9=2,C15=2"), 0)

    def test_an_earlier_attempt_gives_no_pass(self) -> None:
        flag = self.base / "second"
        script = f"#!/bin/sh\n[ -e {flag} ] && exit 1\ntouch {flag}\n" + PASSING[10:]
        self.built.add("C9", script)
        self.assertEqual(self.main(), 0)
        self.assertEqual(self.main(), 1)
        first, second = self.results("C9")
        self.assertEqual((first["status"], second["status"]), ("pass", "fail"))


class TestModuleRule(FakeCase):
    def judged(self, *lines: str) -> str:
        body = "".join(f"echo '{line}'\n" for line in lines)
        self.built.add(MODULE, f"#!/bin/sh\n{body}")
        self.main()
        return self.result(MODULE)["status"]

    def test_checked_nothing(self) -> None:
        self.assertEqual(
            self.judged(f"replaying {MODULE}", "checked 0 declarations"), "fail"
        )

    def test_checked_nothing_but_duplicates(self) -> None:
        self.built.expected["dupskips"] = ["a"]
        status = self.judged(
            f"replaying {MODULE}",
            "dupskip: skipped identical duplicate a",
            "checked 0 declarations",
        )
        self.assertEqual(status, "pass")

    def test_an_unexpected_duplicate(self) -> None:
        status = self.judged(
            f"replaying {MODULE}",
            "dupskip: skipped identical duplicate a",
            "checked 2 declarations",
        )
        self.assertEqual(status, "fail")

    def test_an_expected_proof_that_is_missing(self) -> None:
        self.built.expected["dupproofs"] = [f"{MODULE}: a", "Other: b"]
        status = self.judged(f"replaying {MODULE}", "checked 2 declarations")
        self.assertEqual(status, "fail")

    def test_the_expected_proofs_of_this_module(self) -> None:
        self.built.expected["dupproofs"] = [f"{MODULE}: a", "Other: b"]
        status = self.judged(
            f"replaying {MODULE}",
            "dupproof: checked second proof of a",
            "checked 2 declarations",
        )
        self.assertEqual(status, "pass")

    def test_a_second_proof_nobody_expects(self) -> None:
        status = self.judged(
            f"replaying {MODULE}",
            "dupproof: checked second proof of a",
            "checked 2 declarations",
        )
        self.assertEqual(status, "fail")

    def test_another_module_replayed(self) -> None:
        self.assertEqual(
            self.judged("replaying Other", "checked 2 declarations"), "fail"
        )


class TestRefusals(FakeCase):
    def setUp(self) -> None:
        super().setUp()
        self.built.add("C9", PASSING, limit_gib=40)
        self.built.add(MODULE, PASSING_MODULE)

    def test_an_altered_file(self) -> None:
        (self.built.root / "files/audit/sol/Fib/Basic.olean").write_bytes(b"solutioN")
        self.refused("different: files/audit/sol/Fib/Basic.olean")

    def test_a_missing_file(self) -> None:
        (self.built.root / "files/audit/sol/Own/C9.olean").unlink()
        self.refused("missing: files/audit/sol/Own/C9.olean")

    def test_an_extra_file(self) -> None:
        self.built.write("files/audit/sol/More.olean", b"x", 0o644)
        self.refused("extra: files/audit/sol/More.olean")

    def test_a_checkout_with_changes(self) -> None:
        self.patch(audit_external, "_tree_clean", return_value=False)
        self.refused("uncommitted changes")

    def test_a_job_not_in_the_package(self) -> None:
        self.refused("C15 is not a job of this package", "--only", "C15")
        self.refused("C15 is not a job of this package", "--limits", "C15=1")

    def test_bad_lists(self) -> None:
        for flag, value in (
            ("--only", "C9,C9"),
            ("--only", "C9,"),
            ("--limits", "C9"),
            ("--limits", "C9=0"),
            ("--limits", "C9=x"),
            ("--limits", "C9=1,C9=2"),
        ):
            with self.subTest(value=value):
                self.refused(flag.lstrip("-").upper(), flag, value)

    def test_a_limit_above_the_entry(self) -> None:
        self.refused("above its entry of 40 GiB", "--limits", "C9=41")

    def test_one_job_larger_than_the_machine(self) -> None:
        self.patch(audit_external, "mem_available_bytes", return_value=47 << 30)
        self.refused("MemAvailable")

    def test_one_job_that_just_fits(self) -> None:
        self.patch(audit_external, "mem_available_bytes", return_value=48 << 30)
        self.assertEqual(self.main(), 0, self.warned.getvalue())

    def test_jobs_too_large_together(self) -> None:
        self.patch(audit_external, "mem_available_bytes", return_value=55 << 30)
        self.refused("MemAvailable", "--together")

    def test_a_check_without_a_figure(self) -> None:
        self.built.add("C15", PASSING)
        self.patch(audit_external, "mem_available_bytes", return_value=49 << 30)
        self.refused("MemAvailable", "--together", "--only", "C9,C15")

    def test_the_default_figures(self) -> None:
        self.built.add("C15", PASSING)
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        self.assertEqual(
            self.result(MODULE)["limits"]["memory_bytes"], audit_external.WORKER_MEMORY
        )
        self.assertEqual(self.result("C15")["limits"]["memory_bytes"], (64 - 8) << 30)

    def test_oomd(self) -> None:
        self.patch(audit_external, "pressure_killer", return_value="oomd may kill")
        self.refused("oomd may kill")

    def test_an_out_inside_the_package(self) -> None:
        self.out = self.built.root / "out"
        self.refused("inside the package")
        self.assertFalse(self.out.exists())

    def test_a_second_run_on_the_same_out(self) -> None:
        self.out.mkdir()
        with audit_away._locked(self.out):
            self.refused("another audit-away")

    def test_too_little_disk(self) -> None:
        usage = shutil.disk_usage(self.base)._replace(free=1 << 20)
        self.patch(shutil, "disk_usage", return_value=usage)
        self.refused("free")

    def test_a_link_that_cannot_be_made(self) -> None:
        real = os.link
        calls: list[object] = []

        def link(source: Any, target: Any) -> None:
            calls.append(target)
            if len(calls) > 4:
                raise OSError(18, "Invalid cross-device link")
            real(source, target)

        self.patch(os, "link", side_effect=link)
        self.refused("cannot be linked")

    def test_a_host_note_with_the_wrong_fields(self) -> None:
        for text in ("{}", "[]", "not json", '{"provider": 1}'):
            (self.base / "note.json").write_text(text)
            with self.subTest(text):
                self.refused("HOST_NOTE", "--host-note", str(self.base / "note.json"))
        self.refused("HOST_NOTE", "--host-note", str(self.base / "absent.json"))

    def test_memory_available_is_read_once(self) -> None:
        self.built.add("C15", PASSING)
        read = self.patch(audit_external, "mem_available_bytes", side_effect=[64 << 30])
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        self.assertEqual(read.call_count, 1)

    def test_only_runs_the_named_job(self) -> None:
        self.assertEqual(self.main("--only", MODULE), 0, self.warned.getvalue())
        self.assertEqual(self.results("C9"), [])


class TestMapLimit(FakeCase):
    """The checker maps every `.olean*` file of its job, so a kernel that allows too
    few mappings would make it exit 1, which reads as a failed proof."""

    def setUp(self) -> None:
        super().setUp()
        self.built.add("C9", PASSING)
        self.built.add(MODULE, PASSING_MODULE, extra=4)  # seven files

    def test_twice_the_largest_job_s_files_is_enough_and_is_recorded(self) -> None:
        self.maps.write_text("14\n")
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        for name in ("C9", MODULE):
            self.assertEqual(self.result(name)["max_map_count"], 14)

    def test_one_less_is_refused(self) -> None:
        self.maps.write_text("13\n")
        self.refused(
            "vm.max_map_count is 13 and the largest job has 7 files, which need at "
            "least 14: raise the sysctl vm.max_map_count"
        )

    def test_only_the_selected_jobs_count(self) -> None:
        self.maps.write_text("6\n")
        self.assertEqual(self.main("--only", "C9"), 0, self.warned.getvalue())

    def test_a_value_that_cannot_be_read_is_refused(self) -> None:
        for text in (None, "", "many\n"):
            with self.subTest(text=text):
                self.maps.unlink(missing_ok=True)
                if text is not None:
                    self.maps.write_text(text)
                self.refused(
                    "vm.max_map_count cannot be read as a number and the largest job "
                    "has 7 files, which need at least 14"
                )


class TestOneJobBroken(FakeCase):
    def setUp(self) -> None:
        super().setUp()
        self.built.add("C9", PASSING)
        self.built.add("C15", PASSING)

    def change_after_the_check(self, change: Callable[[], object]) -> None:
        real = audit_pack.check_package

        def check(path: Path) -> list[str]:
            problems = real(path)
            change()
            return problems

        self.patch(audit_pack, "check_package", side_effect=check)

    def test_a_file_that_differs_from_the_list_refuses_its_job(self) -> None:
        own = self.built.root / "files/audit/sol/Own/C9.olean"
        self.change_after_the_check(lambda: own.write_bytes(b"other"))
        self.assertEqual(self.main(), 1)
        refused = self.result("C9")
        self.assertEqual(refused["status"], "error")
        self.assertIn("differs from the package", refused["reason"])
        self.assertNotEqual(refused["job_hash"], refused["package_job_hash"])
        self.assertIsNone(refused["exit_status"])
        self.assertIn("/audit/sol/Own/C9.olean", refused["reason"])
        self.assertEqual(
            refused["files"]["job.txt"],
            sha((refused["dir"] / "job.txt").read_bytes()),
        )
        self.assertIn(sha(b"other"), (refused["dir"] / "job.txt").read_text())
        self.assertEqual(self.result("C15")["status"], "pass")

    def test_arguments_and_environment_are_in_the_hash(self) -> None:
        job = audit_jobs.parse((self.built.root / "jobs/C9.job.txt").read_text())
        files = dict(job.files)
        env = dict(job.env)
        checker = [job.checker, *job.args]
        want = self.built.jobs["C9"]["hash"]

        def hashed(argv: list[str], variables: dict[str, str]) -> str:
            handed = audit_away._handed(job, argv, variables, files)
            return audit_jobs.job_hash(handed)

        self.assertEqual(hashed(checker, env), want)
        for argv, variables in (
            ([*checker, "More"], env),
            (checker, env | {"EXTRA": "1"}),
        ):
            self.assertNotEqual(hashed(argv, variables), want)

    def refused_with_a_list_of(self, change: Callable[[Any], Any]) -> None:
        """The list of C9 changes after the package check: C9 alone does not run."""
        listed = self.built.root / "jobs/C9.job.txt"
        other = change(audit_jobs.parse(listed.read_text()))
        text = audit_jobs.render(other)
        self.change_after_the_check(lambda: listed.write_text(text))
        self.assertEqual(self.main(), 1)
        refused = self.result("C9")
        self.assertEqual(refused["status"], "error")
        self.assertIn("differs from the package", refused["reason"])
        self.assertEqual(refused["job_hash"], audit_jobs.job_hash(other))
        self.assertNotEqual(refused["job_hash"], refused["package_job_hash"])
        self.assertIsNone(refused["exit_status"])
        self.assertEqual(self.result("C15")["status"], "pass")

    def test_an_added_argument_refuses_its_job(self) -> None:
        self.refused_with_a_list_of(
            lambda job: dataclasses.replace(job, args=(*job.args, "More"))
        )

    def test_an_added_variable_refuses_its_job(self) -> None:
        self.refused_with_a_list_of(
            lambda job: dataclasses.replace(job, env=(*job.env, ("EXTRA", "1")))
        )

    def test_our_own_crash_loses_no_other_result(self) -> None:
        real = audit_away._system_libraries

        def libraries(planned: Any, out: Path, stop: Any) -> Any:
            if planned.job.name == "C9":
                raise RuntimeError("broken on rented-box-7")
            return real(planned, out, stop)

        self.patch(audit_away, "_system_libraries", side_effect=libraries)
        self.assertEqual(self.main(), 1)
        broken = self.result("C9")
        self.assertEqual(broken["status"], "error")
        self.assertEqual(
            broken["reason"], "our runner failed: RuntimeError: broken on <host>"
        )
        self.assertEqual(self.result("C15")["status"], "pass")
        self.assertIn("RuntimeError", self.warned.getvalue())
        self.assertEqual(self.left_beside(), [])

    def test_a_signal_while_a_job_is_hashed(self) -> None:
        real = audit_away._hashed

        def hashed(work: Path, job: Any, stop: Any) -> Any:
            os.kill(os.getpid(), signal.SIGTERM)
            self.assertTrue(stop.event.wait(10))
            return real(work, job, stop)

        self.patch(audit_away, "_hashed", side_effect=hashed)
        self.assertEqual(self.main(), 1)
        for name in ("C9", "C15"):
            self.assertEqual(
                self.result(name)["reason"], "not started: stopped by SIGTERM"
            )
        self.assertEqual(self.started(), [])
        self.assertEqual(self.left_beside(), [])

    def test_a_loader_that_cannot_list_gives_null_with_a_reason(self) -> None:
        self.patch(audit_external, "LOADER", new="/no/such/loader")
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        result = self.result("C9")
        self.assertIsNone(result["libraries"])
        self.assertIn("exited", result["unavailable"]["libraries"])

    def test_signals(self) -> None:
        for name in ("SIGTERM", "SIGHUP", "SIGINT"):
            with self.subTest(name):
                self.assert_stopped_by(name)

    def assert_stopped_by(self, name: str) -> None:
        shutil.rmtree(self.built.root)
        shutil.rmtree(self.out, ignore_errors=True)
        started = self.base / f"started-{name}"
        self.built = Built(self.built.root)
        self.built.add("C9", PASSING + f"touch {started}\nsleep 30\n")
        self.built.add("C15", PASSING)
        number = getattr(signal, name)
        before = signal.getsignal(number)

        def send() -> None:
            while not started.exists():
                threading.Event().wait(0.02)
            os.kill(os.getpid(), number)

        sender = threading.Thread(target=send, daemon=True)
        sender.start()
        self.assertEqual(self.main(), 1)
        sender.join(10)
        running = self.result("C9")
        self.assertEqual(
            (running["status"], running["reason"]), ("error", f"stopped by {name}")
        )
        self.assertFalse(running["timed_out"])
        waiting = self.result("C15")
        self.assertEqual(waiting["status"], "error")
        self.assertEqual(waiting["reason"], f"not started: stopped by {name}")
        self.assertEqual(self.left_beside(), [])
        self.assertIs(signal.getsignal(number), before)


class TestNotAttested(unittest.TestCase):
    def test_no_attested_script_imports_the_away_side(self) -> None:
        for name in (
            "audit_external.py",
            "audit_jobs.py",
            "audit_sources.py",
            "audit_toolchain.py",
            "audit_mathlib.py",
        ):
            with self.subTest(name):
                text = (SCRIPTS / name).read_text()
                self.assertNotRegex(text, r"(?m)^\s*(import|from) audit_(away|pack)")


class TestProbe(FakeCase):
    """A trial run before any job: the same scope, sandbox and marks."""

    def setUp(self) -> None:
        super().setUp()
        self.built.add("C9", PASSING, limit_gib=4)

    def trial_refused(self, part: str) -> None:
        self.assertEqual(self.main(), 2, self.warned.getvalue())
        self.assertIn("audit-away: refused: a trial run failed", self.warned.getvalue())
        self.assertIn(part, self.warned.getvalue())
        self.assertEqual(self.started(), [])
        self.assertEqual(list(self.out.iterdir()), [])
        self.assertEqual(self.left_beside(), [])

    def test_the_trial_has_the_shape_of_a_job(self) -> None:
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        names = [name for name, _ in self.scopes()]
        self.assertEqual(names, ["probe", "trace", "C9"])
        for _, argv in self.scopes():
            self.assertIn("MemoryMax=4294967296", argv)
            self.assertIn("MemorySwapMax=0", argv)
            self.assertIn("--unshare-all", argv)

    def test_a_cgroup_file_that_cannot_be_read(self) -> None:
        for name in audit_away.CGROUP_FILES:
            with self.subTest(name):
                key = name.replace("swap.", "swap_").replace(".", "_")
                self.cgroup("probe", **{key: None})
                self.trial_refused(name)

    def test_marks_that_do_not_work(self) -> None:
        self.patch(audit_away, "SHELL_LINE", new="exit 0")
        self.trial_refused("mark")

    def test_a_signal_during_the_trial(self) -> None:
        real = audit_away._probe

        def probe(out: Path, planned: Any, stop: Any) -> None:
            os.kill(os.getpid(), signal.SIGTERM)
            self.assertTrue(stop.event.wait(10))
            real(out, planned, stop)

        self.patch(audit_away, "_probe", side_effect=probe)
        self.assertEqual(self.main(), 1, self.warned.getvalue())
        self.assertEqual(self.result("C9")["reason"], "not started: stopped by SIGTERM")


class TestLibraries(FakeCase):
    def libraries(self) -> tuple[Any, str]:
        self.built.add("C9", PASSING)
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        result = self.result("C9")
        return result["libraries"], result["unavailable"].get("libraries", "")

    def not_hashed(self, part: str) -> None:
        libraries, why = self.libraries()
        self.assertIsNone(libraries["<parent>/libc.so.6"])
        self.assertIn(part, why)

    def test_a_path_outside_usr_is_not_hashed(self) -> None:
        self.patch(audit_away, "LIBRARY_ROOT", new=Path("/usr"))
        self.not_hashed("not under")

    def test_a_link_out_of_the_root_is_not_hashed(self) -> None:
        self.lib.unlink()
        self.lib.symlink_to(self.base.parent)
        self.not_hashed("libc.so.6")

    def test_a_file_that_is_too_large(self) -> None:
        self.patch(audit_away, "LIBRARY_MAX", new=3)
        self.not_hashed("too large")

    def test_a_trace_that_is_too_long(self) -> None:
        self.patch(audit_away, "TRACE_MAX", new=10)
        libraries, why = self.libraries()
        self.assertIsNone(libraries)
        self.assertIn("too long", why)


class TestMake(unittest.TestCase):
    def make(self, *variables: str) -> subprocess.CompletedProcess[str]:
        names = ("PACKAGE", "HOST_NOTE", "ONLY", "LIMITS", "TOGETHER", "OUT")
        env = {k: v for k, v in os.environ.items() if k not in names}
        env.pop("MAKEFLAGS", None)
        cmd = ["make", "-s", "-C", str(REPO_ROOT), "audit-away", *variables]
        return subprocess.run(cmd, env=env, capture_output=True, text=True, check=False)

    def test_values_are_checked(self) -> None:
        both = ("PACKAGE=p", "HOST_NOTE=own")
        for variables, part in (
            ((), "PACKAGE=<directory> is required"),
            (("PACKAGE=p",), "HOST_NOTE=<own or a JSON file> is required"),
            (("PACKAGE=a'b", "HOST_NOTE=own"), "PACKAGE must not contain"),
            (("PACKAGE=p", "HOST_NOTE=a'b"), "HOST_NOTE must not contain"),
            ((*both, "OUT=a'b"), "OUT must not contain"),
            ((*both, "ONLY=a b"), "ONLY must match"),
            ((*both, "LIMITS=C9:1"), "LIMITS must match"),
            ((*both, "TOGETHER=yes"), "TOGETHER must be 1"),
        ):
            with self.subTest(variables):
                done = self.make(*variables)
                self.assertNotEqual(done.returncode, 0)
                self.assertIn(part, done.stderr)

    def test_the_values_reach_the_script(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            done = self.make(
                f"PACKAGE={tmp}/none",
                "HOST_NOTE=own",
                "ONLY=C9",
                "LIMITS=C9=1",
                "TOGETHER=1",
                f"OUT={tmp}/out",
            )
        self.assertNotEqual(done.returncode, 0)
        self.assertIn("audit-away: refused: ", done.stderr)


class TestWithoutTheCache(unittest.TestCase):
    def test_help_needs_no_elan_and_no_cache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            done = subprocess.run(
                [sys.executable, str(SCRIPTS / "audit_away.py"), "--help"],
                env={"HOME": tmp, "PATH": "/usr/bin:/bin"},
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(list(Path(tmp).iterdir()), [])
        self.assertEqual(done.returncode, 0, done.stderr)


class TestRealToolsRequired(unittest.TestCase):
    """`RealAwayTests` may skip on a developer's machine and never in CI."""

    def run_real(self, environ: dict[str, str]) -> unittest.TestResult:
        shared = sys.modules["test_audit_external"]
        result = unittest.TestResult()
        with (
            mock.patch.object(shared, "scope_works", return_value=False),
            mock.patch.dict(os.environ, environ, clear=True),
        ):
            RealAwayTests("test_out_of_memory").run(result)
        return result

    def test_no_user_scope_fails_under_ci(self) -> None:
        result = self.run_real({"CI": "true"})
        self.assertEqual((len(result.failures), result.skipped), (1, []))
        self.assertIn("required under CI=true", result.failures[0][1])

    def test_no_user_scope_skips_without_ci(self) -> None:
        result = self.run_real({})
        self.assertEqual((result.failures, len(result.skipped)), ([], 1))


class RealAwayTests(AwayCase):
    """Real bwrap and user scopes; the memory limits here are far below 1 GiB."""

    def setUp(self) -> None:
        require_sandbox()
        super().setUp()

    def status(self, name: str) -> tuple[str, str]:
        result = self.result(name)
        return result["status"], result["reason"]

    def test_a_pass_with_its_marks_figures_and_environment(self) -> None:
        self.built.add(
            "C9",
            PASSING
            + "tr '\\0' '\\n' < /proc/$$/environ >&2\ntest ! -e /home/audit || exit 1\n",
        )
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        result = self.result("C9")
        err = (result["dir"] / "stderr").read_text()
        self.assertEqual(
            sorted(err.split()), ["HOME=/home/audit", "LEAN_PATH=/audit/sol"]
        )
        self.assertGreater(int((result["dir"] / "cgroup/memory.peak").read_text()), 0)

    def test_the_checker_sees_only_its_list_and_cannot_write_it(self) -> None:
        self.built.add("C15", PASSING)
        script = "#!/bin/sh\ncat /audit/sol/Own/C15.olean && exit 1\n"
        script += "touch /audit/sol/Own/C9.olean && exit 1\n"
        self.built.add("C9", script + PASSING[10:])
        self.assertEqual(self.main(), 0, self.warned.getvalue())

    def test_a_failing_beside_a_passing_job_together(self) -> None:
        self.built.add("C9", "#!/bin/sh\nexit 1\n")
        self.built.add("C15", PASSING)
        self.assertEqual(self.main("--together", "--limits", "C9=1,C15=1"), 1)
        self.assertEqual(self.status("C9")[0], "fail")
        self.assertEqual(self.status("C15"), ("pass", ""))

    def test_out_of_memory(self) -> None:
        self.patch(audit_away, "_memory_bytes", return_value=64 << 20)
        self.built.add(
            "C9", "#!/bin/sh\ndd if=/dev/zero of=/dev/null bs=200M count=1\n"
        )
        self.assertEqual(self.main(), 1)
        self.assertEqual(
            self.status("C9"), ("error", "ran out of resources: out of memory")
        )

    def test_out_of_time_keeps_the_figures(self) -> None:
        self.built.add("C9", PASSING + "sleep 30\n", seconds=2)
        self.assertEqual(self.main(), 1)
        self.assertEqual(
            self.status("C9"), ("error", "ran out of resources: timed out")
        )
        folder = self.result("C9")["dir"]
        self.assertGreater(int((folder / "cgroup/memory.peak").read_text()), 0)

    def test_killed_and_a_stream_over_the_limit(self) -> None:
        self.patch(audit_away, "STREAM_MAX", new=1000)
        self.built.add("C9", "#!/bin/sh\nkill -9 $$\n")
        self.built.add("C15", "#!/bin/sh\nwhile :; do echo 0123456789; done\n")
        self.assertEqual(self.main(), 1)
        self.assertEqual(self.status("C9"), ("error", "killed (signal 9)"))
        self.assertIn("stream", self.status("C15")[1])

    def test_the_marks_and_the_network(self) -> None:
        script = (
            PASSING
            + "echo x 2>/dev/null > /marks/marks\n"
            + "(echo forged >&9) 2>/dev/null\n"
            + "cat /proc/net/dev >&2\ncat /proc/self/limits >&2\ntrue\n"
        )
        self.built.add("C9", script)
        self.assertEqual(self.main(), 0, self.warned.getvalue())
        result = self.result("C9")
        self.assertEqual(
            (result["dir"] / "marks").read_text(), self.expected_marks(result)
        )
        err = (result["dir"] / "stderr").read_text().splitlines()
        devices = [x.partition(":")[0].strip() for x in err if ":" in x]
        self.assertEqual(devices, ["lo"])
        size = next(x for x in err if x.startswith("Max file size"))
        self.assertEqual(size.split()[3], str((16 << 20) + (1 << 20)))

    def test_the_marks_through_the_shell_give_no_pass(self) -> None:
        script = PASSING + "echo x 2>/dev/null > /proc/$PPID/fd/9\ntrue\n"
        self.built.add("C9", script)
        self.main()
        result = self.result("C9")
        marks = (result["dir"] / "marks").read_text()
        self.assertTrue(marks.startswith("begin C9 "), marks)
        if marks != self.expected_marks(result):
            self.assertEqual(result["status"], "error")

    def test_the_scope_ends_without_its_runner(self) -> None:
        self.patch(audit_away, "RUNTIME_MARGIN", new=0)
        group = self.base / "group"
        group.mkdir()
        argv = audit_away._scope(audit_away._unit(), 64 << 20, group, 1)
        done = subprocess.run(
            [*argv, "sleep", "30"], capture_output=True, timeout=20, check=False
        )
        self.assertNotEqual(done.returncode, 0)


if __name__ == "__main__":
    unittest.main()
