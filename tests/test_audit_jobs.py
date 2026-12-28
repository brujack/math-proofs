"""Tests of scripts/audit_jobs.py: what a movable job is, its text and its hash."""

from __future__ import annotations

import dataclasses
import hashlib
import importlib.util
import sys
import unittest
from pathlib import Path
from typing import Any

SCRIPT = Path(__file__).resolve().parent.parent / "scripts" / "audit_jobs.py"
_spec = importlib.util.spec_from_file_location("audit_jobs", SCRIPT)
assert _spec is not None and _spec.loader is not None
jobs = importlib.util.module_from_spec(_spec)
sys.modules["audit_jobs"] = jobs  # dataclass looks its module up here
_spec.loader.exec_module(jobs)

A, B, C = "a" * 64, "b" * 64, "0" * 64
CHECKER = "/audit/bin/lean4lean"
OLEAN = "/audit/sol/OAI/X.olean"
LIB = "/audit/toolchain/lib/libc++.so.1"


def job(**changes: Any) -> Any:
    fields: dict[str, Any] = {
        "name": "C9",
        "checker": CHECKER,
        "args": ("OAI.X", "--verbose"),
        "search_path": ("/audit/sol", "/audit/toolchain/lib/lean"),
        "env": (
            ("LEAN_PATH", "/audit/sol:/audit/toolchain/lib/lean"),
            ("LEAN_SYSROOT", "/audit/toolchain"),
        ),
        "files": ((CHECKER, A), (OLEAN, B), (LIB, C)),
    }
    return jobs.Job(**(fields | changes))


TEXT = f"""math-proofs audit job 1
name C9
checker {CHECKER}
arg OAI.X
arg --verbose
search /audit/sol
search /audit/toolchain/lib/lean
env LEAN_PATH=/audit/sol:/audit/toolchain/lib/lean
env LEAN_SYSROOT=/audit/toolchain
{A}  {CHECKER}
{B}  {OLEAN}
{C}  {LIB}
"""


class ConstantTests(unittest.TestCase):
    def test_fixed_paths_and_movable_checks(self) -> None:
        self.assertEqual(
            [
                str(path)
                for path in (
                    jobs.ROOT,
                    jobs.TOOLCHAIN,
                    jobs.SOURCE,
                    jobs.PACKAGES,
                    jobs.SOL,
                    jobs.LEAN4LEAN,
                )
            ],
            [
                "/audit",
                "/audit/toolchain",
                "/audit/source",
                "/audit/packages",
                "/audit/sol",
                CHECKER,
            ],
        )
        self.assertEqual(jobs.MOVABLE_CHECKS, ("C9", "C15"))


class RenderTests(unittest.TestCase):
    def test_text(self) -> None:
        self.assertEqual(jobs.render(job()), TEXT)

    def test_order_of_files_and_env_does_not_matter(self) -> None:
        other = job(env=job().env[::-1], files=job().files[::-1])
        self.assertEqual(other, job())
        self.assertEqual(jobs.render(other), TEXT)
        self.assertEqual(jobs.job_hash(other), jobs.job_hash(job()))

    def test_parse_reads_what_render_writes(self) -> None:
        for label, changes in (
            ("full", {}),
            ("no arguments", {"args": ()}),
            ("a module", {"name": "OAI.NumberTheory.BSD_1"}),
            ("a space and an empty value", {"args": (" a  b ",)}),
            ("empty env value", {"env": (*job().env, ("EMPTY", ""))}),
        ):
            with self.subTest(label):
                made = job(**changes)
                self.assertEqual(jobs.parse(jobs.render(made)), made)
                self.assertEqual(
                    jobs.render(jobs.parse(jobs.render(made))), jobs.render(made)
                )

    def test_hash_is_the_sha256_of_the_text(self) -> None:
        self.assertEqual(
            jobs.job_hash(job()), hashlib.sha256(TEXT.encode()).hexdigest()
        )


def _changes() -> list[tuple[str, dict[str, Any], list[str]]]:
    """Label, changed fields, and the entries `differences` names."""
    env = job().env
    moved = "/audit/sol/OAI/Y.olean"
    return [
        ("name", {"name": "C15"}, ["name"]),
        ("checker", {"checker": OLEAN}, ["checker"]),
        ("argument", {"args": ("OAI.Y", "--verbose")}, ["args"]),
        ("argument order", {"args": ("--verbose", "OAI.X")}, ["args"]),
        (
            "search path order",
            {
                "search_path": job().search_path[::-1],
                "env": (("LEAN_PATH", "/audit/toolchain/lib/lean:/audit/sol"), env[1]),
            },
            ["search_path", "env LEAN_PATH"],
        ),
        (
            "variable",
            {"env": (env[0], ("LEAN_SYSROOT", "/audit/source"))},
            ["env LEAN_SYSROOT"],
        ),
        ("new variable", {"env": (*env, ("X", ""))}, ["env X"]),
        ("file hash", {"files": ((CHECKER, A), (OLEAN, C), (LIB, C))}, [OLEAN]),
        ("path", {"files": ((CHECKER, A), (moved, B), (LIB, C))}, [OLEAN, moved]),
    ]


class DifferenceTests(unittest.TestCase):
    def test_each_change_changes_the_hash_and_is_named(self) -> None:
        for label, changes, named in _changes():
            with self.subTest(label):
                other = job(**changes)
                self.assertNotEqual(jobs.job_hash(other), jobs.job_hash(job()))
                self.assertEqual(jobs.differences(job(), other), named)
                self.assertEqual(jobs.differences(other, job()), named)

    def test_equal_jobs_differ_in_nothing(self) -> None:
        self.assertEqual(jobs.differences(job(), job()), [])


class JobRefusalTests(unittest.TestCase):
    def test_a_job_is_refused(self) -> None:
        env, files = job().env, job().files
        for label, changes in (
            ("LEAN_PATH differs", {"env": (("LEAN_PATH", "/audit/sol"), env[1])}),
            ("no LEAN_PATH", {"env": (env[1],)}),
            ("no search path", {"search_path": (), "env": (("LEAN_PATH", ""),)}),
            ("repeated variable", {"env": (*env, env[1])}),
            ("bad variable name", {"env": (*env, ("A=B", "c"))}),
            ("newline in a variable", {"env": (*env, ("X", "a\nb"))}),
            ("newline in an argument", {"args": ("a\nb",)}),
            ("line separator", {"args": ("a\u2028b",)}),
            ("empty argument", {"args": ("",)}),
            ("repeated path", {"files": (*files, (OLEAN, B))}),
            ("path twice with two digests", {"files": (*files, (OLEAN, C))}),
            ("checker not listed", {"files": files[1:]}),
            ("outside", {"files": (*files, ("/usr/lib/x.so", A))}),
            ("the root", {"files": (*files, ("/audit", A))}),
            ("a sibling", {"files": (*files, ("/auditx/y", A))}),
            ("relative", {"files": (*files, ("audit/y", A))}),
            ("dot dot", {"files": (*files, ("/audit/sol/../y", A))}),
            ("dot", {"files": (*files, ("/audit/./y", A))}),
            ("double slash", {"files": (*files, ("/audit//y", A))}),
            ("leading double slash", {"files": (*files, ("//audit/y", A))}),
            ("trailing slash", {"files": (*files, ("/audit/y/", A))}),
            ("space in a path", {"files": (*files, ("/audit/a b", A))}),
            ("non-ASCII path", {"files": (*files, ("/audit/\u00e9", A))}),
            (
                "search outside",
                {"search_path": ("/tmp",), "env": (("LEAN_PATH", "/tmp"),)},
            ),
            ("checker outside", {"checker": "/bin/sh"}),
            ("short digest", {"files": (*files, ("/audit/y", "a" * 63))}),
            ("upper digest", {"files": (*files, ("/audit/y", "A" * 64))}),
            ("name", {"name": "../x"}),
        ):
            with self.subTest(label), self.assertRaises(jobs.JobError):
                job(**changes)


class ParseRefusalTests(unittest.TestCase):
    def test_text_render_does_not_write_is_refused(self) -> None:
        lines = TEXT.splitlines(keepends=True)

        def without(start: str) -> str:
            return "".join(x for x in lines if not x.startswith(start))

        def swapped(at: int) -> str:
            return "".join([*lines[:at], lines[at + 1], lines[at], *lines[at + 2 :]])

        for label, text in (
            ("empty", ""),
            ("another version", TEXT.replace("job 1", "job 2")),
            ("no name", without("name ")),
            ("no checker", without("checker ")),
            ("no search path", without("search ")),
            ("no LEAN_PATH", without("env LEAN_PATH")),
            ("unknown key", TEXT.replace("name C9\n", "name C9\nhost x\n")),
            ("repeated name", TEXT.replace("name C9\n", "name C9\nname C9\n")),
            ("keys out of order", swapped(1)),
            ("variables out of order", swapped(7)),
            ("files out of order", swapped(9)),
            ("repeated path", TEXT + f"{C}  {LIB}\n"),
            ("one space", TEXT.replace(f"{B}  ", f"{B} ")),
            ("no final newline", TEXT[:-1]),
            ("blank line", TEXT + "\n"),
            ("trailing text", TEXT + "end"),
            ("carriage return", TEXT.replace("\n", "\r\n")),
            ("key without value", TEXT.replace("arg OAI.X", "arg")),
            ("variable without =", TEXT.replace("LEAN_SYSROOT=", "LEAN_SYSROOT ")),
        ):
            with self.subTest(label), self.assertRaises(jobs.JobError):
                jobs.parse(text)


class FileNameTests(unittest.TestCase):
    def test_a_check_or_a_module(self) -> None:
        for name in ("C9", "C15", "OAI", "OAI.NumberTheory.BSD_1.Weak"):
            with self.subTest(name):
                self.assertEqual(jobs.file_name(name), f"{name}.job.txt")

    def test_anything_else_is_refused(self) -> None:
        for name in ("", ".", "..", "a..b", ".a", "a.", "a/b", "a-b", "a b", "a\n",
                     "\u00e9", "1a", "a'"):  # fmt: skip
            with self.subTest(name=name), self.assertRaises(jobs.JobError):
                jobs.file_name(name)


class PurityTests(unittest.TestCase):
    def test_no_file_system_or_process_modules(self) -> None:
        imported = {
            line.split()[1].split(".")[0]
            for line in SCRIPT.read_text().splitlines()
            if line.startswith(("import ", "from "))
        }
        self.assertLessEqual(
            imported, {"__future__", "hashlib", "re", "dataclasses", "pathlib"}
        )
        self.assertEqual(dataclasses.fields(jobs.Job)[0].name, "name")


if __name__ == "__main__":
    unittest.main()
