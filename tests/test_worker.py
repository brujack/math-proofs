"""Tests of worker/pipeline.py: request validation (R13), the check pipeline (R13, R16,
R17) and the job directory (R18), driven against the core-only fixture in
tests/fixtures/worker-probes (R21, the cases that need no model), and of
worker/lean_worker.py: the HTTP service and prove loop (R11, R12, R14, R15, R19), driven
by a stdlib fake model server (R21, the cases that need one).

The pipeline cases run the real /usr/bin/bwrap and Lean on this host. Without bwrap
they skip with the remedy named, except under CI, where a missing bwrap is a failure.
Every case that runs Lean goes through one thread pool sized by lean_pool.workers;
the faults the cases inject go through the Context's `runner`, never a global patch,
so concurrent cases cannot see each other's faults.
"""

import contextlib
import dataclasses
import http.client
import io
import itertools
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import unittest
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "tests"))

import lean_pool

from worker import lean_worker, pipeline, sandbox

FIXTURE = REPO_ROOT / "tests" / "fixtures" / "worker-probes"
PROJECT = "worker-probes"
LIB = "WorkerProbes"
MAIN = f"{LIB}/Main.lean"
GOOD = "fun n => Nat.add_zero n"
BWRAP = Path("/usr/bin/bwrap")
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
ROOTS = frozenset({"Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop"})


def fixture_files(*names: str) -> dict[str, str]:
    """forbidden.json plus the named `WorkerProbes/<name>.lean` fixture files."""
    files = {"forbidden.json": (FIXTURE / "forbidden.json").read_text(encoding="utf-8")}
    for name in names:
        rel = f"{LIB}/{name}.lean"
        files[rel] = (FIXTURE / rel).read_text(encoding="utf-8")
    return files


def request(
    files: dict[str, str],
    candidate: str | None = GOOD,
    module: str = f"{LIB}.Main",
    theorem: str = "headline",
    project: str = PROJECT,
) -> dict:
    req: dict = {
        "project": project,
        "files": files,
        "module": module,
        "theorem": theorem,
    }
    if candidate is not None:
        req["candidate"] = candidate
    return req


def with_main(extra_imports: list[str], files: dict[str, str]) -> dict[str, str]:
    """`files` with Main importing the given `WorkerProbes.<name>` modules."""
    out = dict(files)
    header = "".join(f"import {LIB}.{n}\n" for n in extra_imports)
    out[MAIN] = header + "\n" + (FIXTURE / MAIN).read_text(encoding="utf-8")
    return out


def sibling(name: str, text: str, files: dict[str, str]) -> dict[str, str]:
    """`files` plus a sibling module that Main imports."""
    out = dict(files)
    out[f"{LIB}/{name}.lean"] = text
    out[MAIN] = f"import {LIB}.{name}\n\n" + out[MAIN]
    return out


def _require_bwrap() -> None:
    if BWRAP.exists():
        return
    if "CI" in os.environ:
        raise AssertionError("/usr/bin/bwrap is absent and CI is set")
    raise unittest.SkipTest("/usr/bin/bwrap is absent: install the bubblewrap package")


class ValidateTest(unittest.TestCase):
    """R13's refusals at step `request`, with no Lean."""

    def setUp(self) -> None:
        scratch = tempfile.TemporaryDirectory(prefix="validate-test-")
        self.addCleanup(scratch.cleanup)
        self.scratch = Path(scratch.name)

    def refusals(self, req: dict, **kw: object) -> list[str]:
        return pipeline.validate(req, ROOTS, scratch_dir=self.scratch, **kw)  # type: ignore[arg-type]

    def good(self) -> dict:
        return request(fixture_files("Helper", "Alias", "Main"))

    def assertRefused(self, req: dict, needle: str, **kw: object) -> None:
        got = self.refusals(req, **kw)
        self.assertTrue(any(needle in g for g in got), f"{needle!r} not in {got!r}")

    def test_a_good_request_has_no_refusal(self) -> None:
        self.assertEqual(self.refusals(self.good()), [])

    def test_a_missing_field_is_refused(self) -> None:
        for field in ("project", "files", "module", "theorem", "candidate"):
            with self.subTest(field=field):
                req = self.good()
                del req[field]
                self.assertRefused(req, field)

    def test_a_field_of_the_wrong_type_is_refused(self) -> None:
        for field, bad in (
            ("project", 3),
            ("files", ["a"]),
            ("module", None),
            ("theorem", 1),
            ("candidate", {}),
        ):
            with self.subTest(field=field):
                req = self.good()
                req[field] = bad
                self.assertRefused(req, field)

    def test_a_file_that_is_not_text_is_refused(self) -> None:
        req = self.good()
        req["files"][MAIN] = 7
        self.assertRefused(req, MAIN)

    def test_candidate_is_optional_when_not_required(self) -> None:
        req = self.good()
        del req["candidate"]
        self.assertEqual(self.refusals(req, candidate_required=False), [])

    def test_project_name_grammar(self) -> None:
        for name in ("Worker", "1probe", "worker_probes", "worker probes", "", "a\n"):
            with self.subTest(project=name):
                self.assertRefused(
                    request(fixture_files("Main"), project=name), "project"
                )

    def test_project_name_is_matched_whole(self) -> None:
        self.assertRefused(
            request(fixture_files("Main"), project="worker-probes\n"), "project"
        )

    def test_reserved_library_names_are_refused(self) -> None:
        for name in ("init", "std", "lean", "lake", "mathlib"):
            with self.subTest(project=name):
                lib = name.capitalize()
                files = {
                    "forbidden.json": '{"forbidden": {}}',
                    f"{lib}/Main.lean": "theorem headline : True := sorry\n",
                }
                self.assertRefused(
                    request(files, module=f"{lib}.Main", project=name), "reserved"
                )

    def test_a_module_root_on_lean_path_is_refused(self) -> None:
        for name in ("batteries", "aesop"):
            with self.subTest(project=name):
                lib = name.capitalize()
                files = {
                    "forbidden.json": '{"forbidden": {}}',
                    f"{lib}/Main.lean": "theorem headline : True := sorry\n",
                }
                self.assertRefused(
                    request(files, module=f"{lib}.Main", project=name), "LEAN_PATH"
                )

    def test_kebab_library_name_is_upper_camel_case(self) -> None:
        roots = frozenset({"WorkerProbes"})
        got = pipeline.validate(self.good(), roots, scratch_dir=self.scratch)
        self.assertTrue(any("LEAN_PATH" in g for g in got), got)

    def test_path_grammar(self) -> None:
        for path in (
            f"{LIB}/Main.lean\n",
            f"{LIB}/main.lean",
            f"{LIB}/Main.LEAN",
            f"/{LIB}/Main.lean",
            f"{LIB}/../Main.lean",
            f"{LIB}//Main.lean",
            f"{LIB}/Main",
            "Main.lean",
            f"{LIB}/Ma in.lean",
            "forbidden.json\n",
            "forbidden.jsonx",
            "notes.txt",
        ):
            with self.subTest(path=path):
                req = self.good()
                req["files"][path] = "x"
                self.assertRefused(req, "path")

    def test_first_path_component_must_be_the_library(self) -> None:
        req = self.good()
        req["files"]["Other/Main.lean"] = "theorem headline : True := sorry\n"
        self.assertRefused(req, "Other/Main.lean")

    def test_forbidden_json_must_be_present(self) -> None:
        req = self.good()
        del req["files"]["forbidden.json"]
        self.assertRefused(req, "forbidden.json")

    def test_forbidden_json_must_have_r4_shape(self) -> None:
        for text in (
            "[]",
            "not json",
            '{"forbidden": []}',
            '{"forbidden": {}, "extra": 1}',
            '{"forbidden": {"Nat.add_comm": 3}}',
            '{"forbidden": {"-bad": "Init"}}',
            '{"forbidden": {"a": "b"}, "forbidden": {}}',
            "{}",
        ):
            with self.subTest(text=text):
                req = self.good()
                req["files"]["forbidden.json"] = text
                self.assertRefused(req, "forbidden.json")

    def test_forbidden_tokens_in_a_file_are_refused(self) -> None:
        for token in (
            "set_option debug.skipKernelTC true",
            "native_decide",
            "theorem x : True := by exact?",
            "decide +native",
        ):
            with self.subTest(token=token):
                req = self.good()
                req["files"][f"{LIB}/Helper.lean"] += f"\n{token}\n"
                self.assertRefused(req, f"{LIB}/Helper.lean")

    def test_forbidden_tokens_in_the_candidate_are_refused(self) -> None:
        for cand in ("exact?", "by decide +native", "by native_decide", "bv_decide"):
            with self.subTest(candidate=cand):
                req = self.good()
                req["candidate"] = cand
                self.assertRefused(req, "candidate")

    def test_validate_leaves_the_target_body_and_name_to_lean(self) -> None:
        for body in ("rfl", "by simp", "-- sorry\n  rfl", "by sorry; rfl", "sorrys"):
            with self.subTest(body=body):
                req = self.good()
                req["files"][MAIN] = (
                    f"theorem headline : \u2200 n : Nat, n + 0 = n := {body}\n"
                )
                self.assertEqual(self.refusals(req), [])
        req = self.good()
        req["theorem"] = "absent"
        self.assertEqual(self.refusals(req), [])
        req = self.good()
        req["files"][MAIN] += "\ntheorem headline : True := sorry\n"
        self.assertEqual(self.refusals(req), [])

    def test_target_module_must_be_a_request_module(self) -> None:
        req = self.good()
        req["module"] = f"{LIB}.Missing"
        self.assertRefused(req, "module")
        req["module"] = "Not A Module"
        self.assertRefused(req, "module")

    def test_theorem_name_grammar(self) -> None:
        for name in ("-x", "a b", "", "a.", "a;b"):
            with self.subTest(theorem=name):
                req = self.good()
                req["theorem"] = name
                self.assertRefused(req, "theorem")

    def test_sixty_five_files_are_refused_and_sixty_four_are_not(self) -> None:
        def padded(n: int) -> dict:
            files = fixture_files("Main")
            for i in range(n - len(files)):
                files[f"{LIB}/Pad{i}.lean"] = "theorem pad : True := trivial\n"
            return request(files)

        self.assertEqual(self.refusals(padded(64)), [])
        self.assertRefused(padded(65), "65 files")

    def test_import_cycle_is_refused(self) -> None:
        files = fixture_files("Main")
        files[f"{LIB}/A.lean"] = f"import {LIB}.B\n"
        files[f"{LIB}/B.lean"] = f"import {LIB}.A\n"
        files[MAIN] = f"import {LIB}.A\n\n" + files[MAIN]
        self.assertRefused(request(files), "cycle")

    def test_an_unavailable_sandbox_is_refused(self) -> None:
        self.assertRefused(
            self.good(),
            "sandbox unavailable: bwrap broke",
            sandbox_unavailable="bwrap broke",
        )

    def test_every_refusal_is_returned(self) -> None:
        req = self.good()
        req["files"]["notes.txt"] = "x"
        req["candidate"] = "exact?"
        got = self.refusals(req)
        self.assertGreaterEqual(len(got), 2, got)

    def test_forbidden_json_is_read_through_the_scratch_directory(self) -> None:
        self.assertEqual(self.refusals(self.good()), [])
        self.assertEqual(list(self.scratch.iterdir()), [])

    def test_the_scratch_directory_is_required(self) -> None:
        with self.assertRaises(TypeError):
            pipeline.validate(self.good(), ROOTS)  # type: ignore[call-arg]

    def test_an_empty_candidate_is_refused(self) -> None:
        for cand in ("", "  ", "\n\t "):
            with self.subTest(candidate=cand):
                req = self.good()
                req["candidate"] = cand
                self.assertRefused(req, "candidate is empty")

    def test_the_root_module_file_is_accepted(self) -> None:
        files = {
            "forbidden.json": '{"forbidden": {}}',
            f"{LIB}.lean": "theorem headline : True := sorry\n",
        }
        req = request(files, module=LIB)
        self.assertEqual(self.refusals(req), [])
        self.assertEqual(pipeline.import_order(files, LIB), [LIB])

    def test_a_root_file_of_another_library_is_refused(self) -> None:
        files = fixture_files("Main")
        files["Other.lean"] = "-- x\n"
        self.assertRefused(request(files), "Other.lean")

    def test_the_root_module_imports_its_submodules_in_order(self) -> None:
        files = {
            f"{LIB}.lean": f"import {LIB}.A\n",
            f"{LIB}/A.lean": "",
        }
        self.assertEqual(pipeline.import_order(files, LIB), [f"{LIB}.A", LIB])


class JoinPathsTest(unittest.TestCase):
    """The sandbox LEAN_PATH and LEAN_SRC_PATH: the job's entry first, no empty entry."""

    def test_an_empty_rest_gives_only_the_first_entry(self) -> None:
        self.assertEqual(pipeline._join_paths(Path("/job/lib"), ""), "/job/lib")

    def test_empty_entries_are_dropped_and_order_is_kept(self) -> None:
        self.assertEqual(
            pipeline._join_paths(Path("/job/lib"), "a::b:"), "/job/lib:a:b"
        )

    def test_an_ordinary_rest_is_appended_whole(self) -> None:
        self.assertEqual(
            pipeline._join_paths(Path("/job/lib"), "/x/lean:/y/lean"),
            "/job/lib:/x/lean:/y/lean",
        )


class LeanPathRootsTest(unittest.TestCase):
    def test_roots_are_the_directories_and_oleans_on_the_path(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            a, b = Path(tmp) / "a", Path(tmp) / "b"
            for d in (a, b):
                d.mkdir()
            (a / "Batteries").mkdir()
            (a / "Batteries.olean").write_text("", encoding="utf-8")
            (a / "Batteries.ilean").write_text("", encoding="utf-8")
            (b / "Aesop.olean").write_text("", encoding="utf-8")
            (b / "notes.txt").write_text("", encoding="utf-8")
            (b / "lower").mkdir()
            roots = pipeline.lean_path_roots(f"{a}:{b}:{tmp}/missing")
            self.assertEqual(roots, frozenset({"Batteries", "Aesop"}))

    def test_the_checkouts_own_build_directory_is_not_a_package_root(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            own = Path(tmp) / ".lake" / "build" / "lib" / "lean"
            own.mkdir(parents=True)
            (own / "Euclid.olean").write_text("", encoding="utf-8")
            roots = pipeline.lean_path_roots(str(own), checkout=Path(tmp))
            self.assertEqual(roots, frozenset())


def located_in(
    text: str, body: str, *, sorry: bool = True, line: int = 1
) -> "pipeline.Located":
    """The `Located` Lean would print for `body`, the one occurrence in `text`, in bytes."""
    start = len(text[: text.index(body)].encode("utf-8"))
    return pipeline.Located(start, start + len(body.encode("utf-8")), sorry, line)


class SpliceTest(unittest.TestCase):
    """`splice` replaces exactly the byte range Lean located, and nothing else."""

    def test_the_located_range_is_replaced_by_the_candidate(self) -> None:
        text = "theorem a : 1 = 1 := sorry\n\ntheorem t : 2 = 2 := by sorry\n\ntheorem c : 3 = 3 := sorry\n"
        spliced, region = pipeline.splice(
            text, located_in(text, "by sorry", line=3), "rfl"
        )
        self.assertEqual(
            spliced,
            "theorem a : 1 = 1 := sorry\n\ntheorem t : 2 = 2 := rfl\n\ntheorem c : 3 = 3 := sorry\n",
        )
        self.assertEqual(region, (3, 3))

    def test_a_multiline_candidate_widens_the_region(self) -> None:
        text = "theorem t : 2 = 2 := sorry\n\ntheorem c : 3 = 3 := sorry\n"
        spliced, region = pipeline.splice(
            text, located_in(text, "sorry"), "by\n  skip\n  rfl"
        )
        self.assertIn("theorem c", spliced)
        self.assertEqual(region, (1, 3))

    def test_the_offsets_are_bytes_not_characters(self) -> None:
        text = 'theorem t : "\u03b1\u03b2\u03b3" = "\u03b1\u03b2\u03b3" := sorry -- \u2200 tail\n'
        located = located_in(text, "sorry")
        self.assertGreater(located.start, text.index("sorry"))
        spliced, _ = pipeline.splice(text, located, "rfl")
        self.assertEqual(
            spliced,
            'theorem t : "\u03b1\u03b2\u03b3" = "\u03b1\u03b2\u03b3" := rfl -- \u2200 tail\n',
        )

    def test_text_outside_the_range_is_kept_whatever_it_holds(self) -> None:
        text = 'theorem t : P := sorry -- sorry := sorry /- " r"\\" -/\n'
        spliced, _ = pipeline.splice(text, located_in(text, "sorry"), "rfl")
        self.assertEqual(spliced, text.replace(":= sorry", ":= rfl", 1))


class _LocateRun:
    """Stands in for the pipeline's `_Run`: `check_mode` returns the canned result."""

    def __init__(self, result: "sandbox.RunResult") -> None:
        self.result = result

    def check_mode(self, *_args: str) -> "sandbox.RunResult":
        return self.result


def _locate_output(*lines: str, rc: int = 0) -> "sandbox.RunResult":
    return sandbox.RunResult(rc, "".join(f"{x}\n" for x in lines).encode(), b"")


class LocateOutputTest(unittest.TestCase):
    """`_locate` accepts only `locate`'s exact two lines, exit 0, for the asked theorem,
    with a range inside the file."""

    TEXT = "theorem t : 2 = 2 := sorry\n\ntheorem c : 3 = 3 := sorry\n"
    GOOD = ("locate t 21 26 sorry", "locate-line t 1")

    def locate(self, result: "sandbox.RunResult") -> "pipeline.Located":
        size = len(self.TEXT.encode("utf-8"))
        return pipeline._locate(_LocateRun(result), "M", "t", size)  # type: ignore[arg-type]

    def refused(self, result: "sandbox.RunResult") -> None:
        with self.assertRaises(pipeline.Refused) as ctx:
            self.locate(result)
        self.assertEqual(ctx.exception.step, "preflight")

    def test_a_valid_result_splices_to_the_exact_bytes(self) -> None:
        located = self.locate(_locate_output(*self.GOOD))
        self.assertEqual(located, pipeline.Located(21, 26, True, 1))
        spliced, _ = pipeline.splice(self.TEXT, located, "rfl")
        self.assertEqual(
            spliced, "theorem t : 2 = 2 := rfl\n\ntheorem c : 3 = 3 := sorry\n"
        )

    def test_a_nonzero_exit_is_refused_whatever_it_printed(self) -> None:
        self.refused(_locate_output(*self.GOOD, rc=1))

    def test_three_lines_are_refused(self) -> None:
        self.refused(_locate_output(*self.GOOD, "locate-line t 1"))

    def test_one_line_is_refused(self) -> None:
        self.refused(_locate_output(self.GOOD[0]))

    def test_a_wrong_theorem_in_the_locate_line_is_refused(self) -> None:
        self.refused(_locate_output("locate u 21 26 sorry", self.GOOD[1]))

    def test_a_wrong_theorem_in_the_locate_line_line_is_refused(self) -> None:
        self.refused(_locate_output(self.GOOD[0], "locate-line u 1"))

    def test_an_end_past_the_file_is_refused(self) -> None:
        size = len(self.TEXT.encode("utf-8"))
        self.refused(_locate_output(f"locate t 21 {size + 1} sorry", self.GOOD[1]))

    def test_an_end_at_the_file_size_is_accepted(self) -> None:
        size = len(self.TEXT.encode("utf-8"))
        located = self.locate(_locate_output(f"locate t 21 {size} sorry", self.GOOD[1]))
        self.assertEqual(located.end, size)


class LineEndingTest(unittest.TestCase):
    def test_crlf_is_read_as_lf_as_lean_reads_it(self) -> None:
        self.assertEqual(pipeline._lf("a\r\nb\r\n"), "a\nb\n")

    def test_a_lone_carriage_return_is_kept(self) -> None:
        self.assertEqual(pipeline._lf("a\rb"), "a\rb")

    def test_a_line_ending_that_normalises_to_crlf_is_refused(self) -> None:
        with self.assertRaises(ValueError):
            pipeline._lf("a\r\r\nb")


class ClientTargetTest(unittest.TestCase):
    def test_a_client_sent_target_with_a_comment_passes_validate(self) -> None:
        from scripts import worker_client

        with tempfile.TemporaryDirectory() as tmp_name:
            tmp = Path(tmp_name)
            proj = tmp / "demo"
            (proj / "Demo").mkdir(parents=True)
            (proj / "Demo.lean").write_text("import Demo.Main\n", encoding="utf-8")
            shutil.copy(FIXTURE / "forbidden.json", proj / "forbidden.json")
            (proj / "Demo" / "Main.lean").write_text(
                "theorem t : 1 = 1 := by\n  simp -- closes it\n"
                "\ntheorem u : 2 = 2 := rfl\n",
                encoding="utf-8",
            )
            project = worker_client.load_project(str(proj), "t")
            req = project.request() | {"candidate": "rfl"}
            got = pipeline.validate(req, ROOTS, scratch_dir=tmp)
        self.assertEqual(got, [])
        self.assertIn("-- closes it", project.files["Demo/Main.lean"])


class ImportOrderTest(unittest.TestCase):
    def files(self, imports: dict[str, list[str]]) -> dict[str, str]:
        return {
            f"{LIB}/{n}.lean": "".join(f"import {LIB}.{i}\n" for i in deps)
            for n, deps in imports.items()
        }

    def test_dependencies_come_first_and_the_target_last(self) -> None:
        files = self.files({"Main": ["B", "A"], "B": ["A"], "A": [], "Loose": []})
        order = pipeline.import_order(files, f"{LIB}.Main")
        self.assertEqual(order[-1], f"{LIB}.Main")
        self.assertLess(order.index(f"{LIB}.A"), order.index(f"{LIB}.B"))
        self.assertLess(order.index(f"{LIB}.B"), order.index(f"{LIB}.Main"))

    def test_modules_outside_the_targets_closure_are_not_built(self) -> None:
        files = self.files({"Main": ["A"], "A": [], "Loose": [], "Down": ["Main"]})
        self.assertEqual(
            pipeline.import_order(files, f"{LIB}.Main"), [f"{LIB}.A", f"{LIB}.Main"]
        )

    def test_module_system_import_forms_are_followed(self) -> None:
        files = {
            f"{LIB}/Main.lean": f"module\n\npublic import {LIB}.A\nimport all {LIB}.B\n",
            f"{LIB}/A.lean": "",
            f"{LIB}/B.lean": "",
        }
        order = pipeline.import_order(files, f"{LIB}.Main")
        self.assertEqual(set(order), {f"{LIB}.A", f"{LIB}.B", f"{LIB}.Main"})

    def test_a_cycle_is_an_error(self) -> None:
        files = self.files({"Main": ["A"], "A": ["Main"]})
        with self.assertRaises(ValueError):
            pipeline.import_order(files, f"{LIB}.Main")


class ContextTest(unittest.TestCase):
    def test_lake_runs_with_only_the_four_git_variables_stripped(self) -> None:
        seen: list[dict[str, str]] = []

        def fake_run(cmd, **kw):  # type: ignore[no-untyped-def]
            seen.append(kw["env"])
            return mock.Mock(stdout="/x/y\n", returncode=0)

        env = {
            "GIT_DIR": "/bad",
            "GIT_WORK_TREE": "/bad",
            "GIT_COMMON_DIR": "/bad",
            "GIT_INDEX_FILE": "/bad",
            "GIT_CONFIG_COUNT": "1",
            "GIT_CONFIG_KEY_0": "safe.directory",
            "GIT_CONFIG_VALUE_0": "/x",
            "ELAN_HOME": "/elan",
            "PATH": "/elan/bin:/usr/bin",
        }
        with (
            mock.patch.dict(os.environ, env, clear=True),
            mock.patch.object(pipeline.subprocess, "run", fake_run),
            tempfile.TemporaryDirectory() as tmp,
        ):
            pipeline.lean_context(REPO_ROOT, Path(tmp), 60)
        self.assertGreaterEqual(len(seen), 1)
        for got in seen:
            for var in GIT_VARS:
                self.assertNotIn(var, got)
            for var in ("GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "ELAN_HOME", "PATH"):
                self.assertEqual(got[var], env[var])

    def test_a_failing_lake_is_an_error_not_an_empty_path(self) -> None:
        def fake_run(cmd, **kw):  # type: ignore[no-untyped-def]
            return mock.Mock(stdout="", stderr="boom", returncode=1)

        with (
            mock.patch.object(pipeline.subprocess, "run", fake_run),
            tempfile.TemporaryDirectory() as tmp,
            self.assertRaises(RuntimeError),
        ):
            pipeline.lean_context(REPO_ROOT, Path(tmp), 60)

    def test_lean_options_come_from_the_lakefile_as_d_flags(self) -> None:
        self.assertEqual(
            pipeline.lean_options(REPO_ROOT),
            ("autoImplicit=false", "relaxedAutoImplicit=false"),
        )

    def test_lean_option_values_are_rendered_as_lake_does(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "lakefile.toml").write_text(
                '[leanOptions]\na = true\nb = 3\nc = "x"\n', encoding="utf-8"
            )
            self.assertEqual(pipeline.lean_options(Path(tmp)), ("a=true", "b=3", "c=x"))

    def test_nested_option_tables_are_flattened_as_check_proofs_does(self) -> None:
        lakefile = (
            'name = "x"\n[leanOptions]\nautoImplicit = false\nweak.n = 3\n'
            'linter.unusedVariables = false\nlinter.flag = true\ns = "v"\n'
            '[[lean_lib]]\nname = "Demo"\n'
        )
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "lakefile.toml").write_text(lakefile, encoding="utf-8")
            got = pipeline.lean_options(Path(tmp))
            shell = subprocess.run(
                [
                    "bash",
                    "-c",
                    'source "$1" && lib_settings "$2" Demo',
                    "probe",
                    str(REPO_ROOT / "scripts" / "check-proofs.sh"),
                    tmp,
                ],
                capture_output=True,
                text=True,
                check=False,
            )
        self.assertEqual(shell.returncode, 0, shell.stderr)
        self.assertEqual(
            got,
            (
                "autoImplicit=false",
                "weak.n=3",
                "linter.unusedVariables=false",
                "linter.flag=true",
                "s=v",
            ),
        )
        self.assertEqual(list(got), shell.stdout.splitlines()[1:])

    def test_a_lakefile_without_options_gives_none(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "lakefile.toml").write_text('name = "x"\n', encoding="utf-8")
            self.assertEqual(pipeline.lean_options(Path(tmp)), ())

    def lean_options_of(self, body: str) -> tuple[str, ...]:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "lakefile.toml").write_text(body, encoding="utf-8")
            return pipeline.lean_options(Path(tmp))

    def test_option_values_check_proofs_refuses_are_refused_naming_the_key(
        self,
    ) -> None:
        cases = {
            "float": "1.5",
            "list": "[1, 2]",
            "date": "2020-01-01",
            "datetime": "2020-01-01T00:00:00Z",
            "newline": '"a\\nb"',
        }
        for label, literal in cases.items():
            with (
                self.subTest(value=label),
                self.assertRaisesRegex(ValueError, "badopt"),
            ):
                self.lean_options_of(f"[leanOptions]\nbadopt = {literal}\n")

    def test_a_refused_value_in_a_nested_table_names_the_dotted_key(self) -> None:
        with self.assertRaisesRegex(ValueError, r"linter\.badopt"):
            self.lean_options_of("[leanOptions]\nlinter.badopt = 0.5\n")

    def test_check_proofs_refuses_the_same_value_types(self) -> None:
        for literal in ("1.5", "[1]", "2020-01-01"):
            with self.subTest(value=literal):
                with tempfile.TemporaryDirectory() as tmp:
                    (Path(tmp) / "lakefile.toml").write_text(
                        f'[leanOptions]\nx = {literal}\n[[lean_lib]]\nname = "Demo"\n',
                        encoding="utf-8",
                    )
                    shell = subprocess.run(
                        [
                            "bash",
                            "-c",
                            'source "$1" && lib_settings "$2" Demo',
                            "probe",
                            str(REPO_ROOT / "scripts" / "check-proofs.sh"),
                            tmp,
                        ],
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                self.assertNotEqual(shell.returncode, 0)


class PipelineCase(unittest.TestCase):
    """Shared real context: a toolchain, the checkout's LEAN_PATH and a state dir."""

    ctx: "pipeline.Context"
    roots: frozenset[str]
    _tmp: tempfile.TemporaryDirectory[str]

    @classmethod
    def setUpClass(cls) -> None:
        _require_bwrap()
        cls._tmp = tempfile.TemporaryDirectory(prefix="worker-test-")
        cls.addClassCleanup(cls._tmp.cleanup)
        cls.ctx = pipeline.lean_context(REPO_ROOT, Path(cls._tmp.name), 240)
        cls.roots = pipeline.lean_path_roots(cls.ctx.lean_path, checkout=REPO_ROOT)

    def run_check(self, req: dict, ctx: "pipeline.Context | None" = None) -> dict:
        return pipeline.run_check(ctx or self.ctx, req, self.roots)

    def jobs(self) -> list[Path]:
        jobs_dir = self.ctx.state_dir / "jobs"
        return sorted(jobs_dir.iterdir()) if jobs_dir.exists() else []


def faulty(
    ctx: "pipeline.Context",
    when: Callable[[list[str]], bool],
    make: Callable[[list[str], "sandbox.RunResult"], "sandbox.RunResult"],
) -> "pipeline.Context":
    """`ctx` with a runner that runs the real step and rewrites the result of every step
    whose argv `when` matches."""

    def runner(
        argv: list[str],
        timeout_s: float,
        cancel: threading.Event | None = None,
        stdout_cap: int = sandbox.STDOUT_CAP,
    ) -> "sandbox.RunResult":
        real = sandbox.run(argv, timeout_s, cancel, stdout_cap)
        return make(argv, real) if when(argv) else real

    return dataclasses.replace(ctx, runner=runner)


def is_build(argv: list[str]) -> bool:
    return any("--json" in a for a in argv)


def is_mode(mode: str) -> Callable[[list[str]], bool]:
    return lambda argv: mode in argv and "--run" in argv


def tar_of(members: list[tuple[str, bytes, bytes]]) -> bytes:
    """A tar of (name, type, data) members."""
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as tf:
        for name, kind, data in members:
            info = tarfile.TarInfo(name)
            info.type = kind
            if kind == tarfile.SYMTYPE:
                info.linkname = "/etc/passwd"
            else:
                info.size = len(data)
            tf.addfile(info, io.BytesIO(data) if kind == tarfile.REGTYPE else None)
    return buf.getvalue()


def replaced_stdout(
    data: bytes,
) -> Callable[[list[str], "sandbox.RunResult"], "sandbox.RunResult"]:
    return lambda _argv, real: dataclasses.replace(real, stdout=data)


def assertion(result: dict, step: str | None, detail: str = "") -> str | None:
    """None when `result` is the expected one, else a message. step None means a pass."""
    if step is None:
        ok = result == {"status": "pass"}
    else:
        ok = (
            result.get("status") == "refused"
            and result.get("step") == step
            and detail in result.get("detail", "")
            and set(result) == {"status", "step", "detail"}
        )
    return None if ok else f"expected {step!r} {detail!r}, got {result!r}"


class RequestRefusalTest(PipelineCase):
    """Refusals at step `request` through the whole entry point, before Lean runs."""

    def refused_at_request(self, req: dict, detail: str, **kw: object) -> None:
        got = pipeline.run_check(self.ctx, req, self.roots, **kw)  # type: ignore[arg-type]
        self.assertIsNone(assertion(got, "request", detail))
        self.assertEqual(self.jobs(), [])

    def test_mathlib_and_batteries_are_refused(self) -> None:
        for name in ("mathlib", "batteries"):
            with self.subTest(project=name):
                lib = name.capitalize()
                files = {
                    "forbidden.json": '{"forbidden": {}}',
                    f"{lib}/Main.lean": "theorem headline : True := sorry\n",
                }
                self.refused_at_request(
                    request(files, module=f"{lib}.Main", project=name), ""
                )

    def test_skip_kernel_tc_in_a_request_file_is_refused(self) -> None:
        files = fixture_files("Main")
        files[MAIN] = "set_option debug.skipKernelTC true\n" + files[MAIN]
        self.refused_at_request(request(files), MAIN)

    def test_exact_query_and_decide_native_in_the_candidate_are_refused(self) -> None:
        for cand in ("by exact?", "by decide +native"):
            with self.subTest(candidate=cand):
                self.refused_at_request(
                    request(fixture_files("Main"), candidate=cand), "candidate"
                )

    def test_a_path_with_a_trailing_newline_is_refused(self) -> None:
        files = fixture_files("Main")
        files[f"{LIB}/Extra.lean\n"] = "-- x\n"
        self.refused_at_request(request(files), "path")

    def test_a_forced_false_self_test_is_refused(self) -> None:
        self.refused_at_request(
            request(fixture_files("Main")),
            "sandbox unavailable",
            sandbox_unavailable="forced",
        )


def _cases(ctx: "pipeline.Context") -> dict[str, tuple[dict, str | None, str]]:
    """The model-free R21 cases that run Lean: name -> (request, step, detail needle),
    step None meaning a pass."""
    main_only = fixture_files("Main")
    cases: dict[str, tuple[dict, str | None, str]] = {}

    cases["good_proof"] = (request(main_only), None, "")
    cases["root_module"] = (
        request(
            {
                "forbidden.json": main_only["forbidden.json"],
                f"{LIB}.lean": (FIXTURE / MAIN).read_text(encoding="utf-8"),
            },
            module=LIB,
        ),
        None,
        "",
    )
    cases["direct_citation"] = (
        request(main_only, "fun n => (Nat.add_comm n 0).trans (Nat.zero_add n)"),
        "forbidden",
        "Nat.add_comm",
    )
    cases["helper_citation"] = (
        request(
            with_main(["Helper"], fixture_files("Helper", "Main")),
            "fun n => (helper_comm n 0).trans (Nat.zero_add n)",
        ),
        "forbidden",
        "Nat.add_comm",
    )
    cases["alias_citation"] = (
        request(
            with_main(["Alias"], fixture_files("Alias", "Main")),
            "fun n => (myAdd n 0).trans (Nat.zero_add n)",
        ),
        "forbidden",
        "Nat.add_comm",
    )
    unknown = fixture_files("Main")
    unknown["forbidden.json"] = json.dumps(
        {
            "forbidden": {
                "Nat.add_comm": "Init.Data.Nat.Basic",
                "Nat.no_such_constant": "Init.Data.Nat.Basic",
            }
        }
    )
    cases["unknown_constant"] = (request(unknown), "preflight", "unknown constant")
    cases["sibling_sorry_same_file"] = (
        request(
            {
                **main_only,
                MAIN: (FIXTURE / MAIN).read_text(encoding="utf-8")
                + "\ntheorem sibling_open : 1 = 1 := sorry\n",
            }
        ),
        None,
        "",
    )
    cases["sibling_sorry_imported"] = (
        request(sibling("Sib", "theorem sib_open : 1 = 1 := sorry\n", main_only)),
        None,
        "",
    )
    cases["broken_sibling"] = (
        request(sibling("Sib", "theorem sib_bad : 1 = 2 := rfl\n", main_only)),
        "preflight",
        "Sib",
    )
    cases["run_cmd_sibling"] = (
        request(
            sibling("Sib", 'run_cmd Lean.logInfo "x"\n', main_only),
        ),
        "prepass",
        "Sib",
    )
    cases["second_command"] = (
        request(
            main_only,
            GOOD + "\n\ntheorem second : True := trivial",
        ),
        "prepass",
        "",
    )
    cases["sorry_candidate"] = (request(main_only, "sorry"), "axioms", "sorryAx")
    cases["by_sorry_candidate"] = (request(main_only, "by sorry"), "axioms", "sorryAx")
    cases["init_sibling"] = (
        request(
            sibling(
                "Forge",
                "def forgeInit : IO Nat := do\n"
                '  IO.println "candidate WorkerProbes.Main ok"\n'
                "  IO.Process.exit 0\n\n"
                "@[init forgeInit] opaque forged : Nat\n",
                main_only,
            )
        ),
        "prepass",
        "Forge",
    )
    for name, text in PROBES.items():
        # `eval%` is Mathlib syntax: in this core-only fixture it parses as the identifier
        # `eval` and a `%`, so it is an elaboration error at the build, never a pass. The
        # atom scan that refuses it at the pre-pass is tested in test_check_proofs_lean.
        step = "build" if name == "eval_writes_a_file" else "prepass"
        cases[f"probe_{name}"] = (request(main_only, text), step, "")
    return cases


# Containment probes, as the candidate: each is refused at the pre-pass, so none runs.
_HOST_PID = os.getpid()
PROBES = {
    "run_tac_writes_a_file": 'by\n  run_tac (IO.FS.writeFile "/tmp/worker-probe-run-tac" "x")\n  exact Nat.add_zero _',
    "eval_writes_a_file": 'by\n  have _h : Nat := eval% (IO.FS.writeFile "/tmp/worker-probe-eval" "x" *> pure 1)\n  exact Nat.add_zero _',
    "by_elab": 'by_elab (IO.FS.writeFile "/tmp/worker-probe-by-elab" "x" *> Lean.Elab.Term.elabTerm (Lean.mkConst ``True) none)',
    "run_conv": 'by\n  conv => run_conv (IO.FS.writeFile "/tmp/worker-probe-run-conv" "x")\n  exact Nat.add_zero _',
    "initialize": 'fun n => Nat.add_zero n\n\ninitialize (IO.FS.writeFile "/tmp/worker-probe-init" "x")',
    "signal_host_pid": f'by\n  run_tac (do let _ ← IO.Process.output {{ cmd := "kill", args := ["-0", "{_HOST_PID}"] }})\n  exact Nat.add_zero _',
    "bus_socket": 'by\n  run_tac (do let _ ← IO.Process.output { cmd := "/usr/bin/ss", args := ["-x", "-a", "/run/user/1000/bus"] })\n  exact Nat.add_zero _',
    "home_socket": 'by\n  run_tac (do let _ ← IO.Process.output { cmd := "/usr/bin/ss", args := ["-x", "-a", "/home/probe.sock"] })\n  exact Nat.add_zero _',
    "setsid_survivor": 'by\n  run_tac (do let _ ← IO.Process.spawn { cmd := "setsid", args := ["sleep", "300"] })\n  exact Nat.add_zero _',
}


class PipelineTest(PipelineCase):
    """The R21 outcomes that need Lean and no model, run once through one pool."""

    results: dict[str, dict[str, str]]
    jobs_after: list[Path]

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        cases = _cases(cls.ctx)

        def go(name: str) -> dict[str, str]:
            return pipeline.run_check(cls.ctx, cases[name][0], cls.roots)

        names = list(cases)
        with ThreadPoolExecutor(max_workers=lean_pool.workers(len(names))) as pool:
            cls.results = dict(zip(names, pool.map(go, names), strict=True))
        cls.cases = cases
        cls.jobs_after = cls.jobs_now()

    @classmethod
    def jobs_now(cls) -> list[Path]:
        jobs_dir = cls.ctx.state_dir / "jobs"
        return sorted(jobs_dir.iterdir()) if jobs_dir.exists() else []

    def expect(self, name: str) -> None:
        _req, step, detail = self.cases[name]
        self.assertIsNone(assertion(self.results[name], step, detail))

    def test_known_good_proof_passes(self) -> None:
        self.expect("good_proof")

    def test_direct_citation_of_a_banned_name_is_refused_at_forbidden(self) -> None:
        self.expect("direct_citation")

    def test_citation_of_only_the_helper_is_refused_at_forbidden(self) -> None:
        self.expect("helper_citation")

    def test_alias_style_redeclaration_is_refused_at_forbidden(self) -> None:
        self.expect("alias_citation")

    def test_unknown_forbidden_constant_is_refused_at_preflight(self) -> None:
        self.expect("unknown_constant")

    def test_sibling_sorry_in_the_targets_file_passes(self) -> None:
        self.expect("sibling_sorry_same_file")

    def test_sibling_sorry_in_an_imported_module_passes(self) -> None:
        self.expect("sibling_sorry_imported")

    def test_a_sibling_that_fails_to_build_is_refused_at_preflight(self) -> None:
        self.expect("broken_sibling")

    def test_run_cmd_sibling_is_refused_at_prepass(self) -> None:
        self.expect("run_cmd_sibling")

    def test_a_second_command_after_the_candidate_is_refused_at_prepass(self) -> None:
        self.expect("second_command")

    def test_sorry_candidate_is_refused_at_axioms(self) -> None:
        self.expect("sorry_candidate")
        self.expect("by_sorry_candidate")

    def test_init_sibling_that_exits_zero_is_refused_at_prepass(self) -> None:
        self.expect("init_sibling")

    def test_each_containment_probe_is_refused_before_it_runs(self) -> None:
        for name in PROBES:
            with self.subTest(probe=name):
                self.expect(f"probe_{name}")
        for marker in Path("/tmp").glob("worker-probe-*"):
            self.fail(f"a probe wrote {marker} on the host")

    def test_every_job_directory_is_deleted(self) -> None:
        self.assertEqual(self.jobs_after, [])
        names = list(self.cases)
        self.assertGreater(len(names), 10)


def _bypass_prepass(ctx: "pipeline.Context") -> "pipeline.Context":
    """`ctx` whose candidate-pre steps report success without running."""
    return faulty(
        ctx,
        is_mode("candidate-pre"),
        lambda argv, real: dataclasses.replace(
            real,
            rc=0,
            stdout=f"candidate-pre {argv[argv.index('candidate-pre') + 1]} ok\n".encode(),
        ),
    )


def _recording(ctx: "pipeline.Context", log: list[list[str]]) -> "pipeline.Context":
    """`ctx` whose runner appends every argv to `log` before running it."""

    def runner(
        argv: list[str],
        timeout_s: float,
        cancel: threading.Event | None = None,
        stdout_cap: int = sandbox.STDOUT_CAP,
    ) -> "sandbox.RunResult":
        log.append(argv)
        return sandbox.run(argv, timeout_s, cancel, stdout_cap)

    return dataclasses.replace(ctx, runner=runner)


FORGE = (
    "def forgeInit : IO Nat := do\n"
    '  IO.println "candidate WorkerProbes.Main ok"\n'
    "  IO.Process.exit 0\n\n"
    "@[init forgeInit] opaque forged : Nat\n"
)
TAR_CASES = {
    "symlink": [(f"{LIB}/Main.olean", tarfile.SYMTYPE, b"")],
    "dotdot": [(f"../{LIB}/Main.olean", tarfile.REGTYPE, b"x")],
    "mathlib": [("Mathlib/Data.olean", tarfile.REGTYPE, b"x")],
    "earlier_module": [(f"{LIB}/Sib.olean", tarfile.REGTYPE, b"x")],
    "other_suffix": [(f"{LIB}/Main.so", tarfile.REGTYPE, b"x")],
    "absolute": [("/etc/passwd", tarfile.REGTYPE, b"x")],
}


class _Faults:
    """The fault-injected checks of FaultInjectionTest, as named thunks. The logs the
    injected runners fill are read by the tests after the pool has run."""

    def __init__(
        self,
        ctx: "pipeline.Context",
        roots: frozenset[str],
        pre: "pipeline.Preflight",
        pre_sib: "pipeline.Preflight",
    ) -> None:
        assert pre.type_hash is not None and pre_sib.type_hash is not None
        self.ctx, self.roots = ctx, roots
        self.hash, self.hash_sib = pre.type_hash, pre_sib.type_hash
        self.req = request(fixture_files("Main"))
        self.req_sib = request(
            sibling("Sib", "theorem sib_open : 1 = 1 := sorry\n", fixture_files("Main"))
        )
        self.budget: list[float] = []
        self.order: list[list[str]] = []
        self.prepass_fail: list[str] = []

    def chk(self, c: "pipeline.Context", cand: str = GOOD, sib: bool = False) -> dict:
        req, h = (self.req_sib, self.hash_sib) if sib else (self.req, self.hash)
        return pipeline.check(c, req, cand, h)

    def rewritten(self, mode: str, rc: int, stdout: bytes) -> "pipeline.Context":
        return faulty(
            self.ctx,
            is_mode(mode),
            lambda _a, real: dataclasses.replace(real, rc=rc, stdout=stdout),
        )

    def tar_case(self, name: str) -> dict:
        c = faulty(
            self.ctx,
            lambda argv: is_build(argv) and f"{LIB}/Main" in " ".join(argv),
            replaced_stdout(tar_of(TAR_CASES[name])),
        )
        return self.chk(c, sib=name == "earlier_module")

    def budget_runner(
        self,
        argv: list[str],
        timeout_s: float,
        cancel: threading.Event | None = None,
        stdout_cap: int = sandbox.STDOUT_CAP,
    ) -> "sandbox.RunResult":
        self.budget.append(timeout_s)
        return sandbox.run(argv, timeout_s, cancel, stdout_cap)

    def prepass_fails(
        self,
        argv: list[str],
        timeout_s: float,
        cancel: threading.Event | None = None,
        stdout_cap: int = sandbox.STDOUT_CAP,
    ) -> "sandbox.RunResult":
        self.prepass_fail.append("build" if is_build(argv) else "check")
        real = sandbox.run(argv, timeout_s, cancel, stdout_cap)
        if "candidate-pre" in argv and f"{LIB}.Sib" in argv:
            return dataclasses.replace(
                real, rc=1, stdout=f"candidate-pre: {LIB}.Sib: refused\n".encode()
            )
        return real

    def thunks(self) -> dict[str, Callable[[], object]]:
        ctx, chk = self.ctx, self.chk
        out: dict[str, Callable[[], object]] = {
            "clean": lambda: chk(ctx),
            "mismatch": lambda: pipeline.check(
                ctx, self.req, GOOD, str(int(self.hash) + 1)
            ),
            "budget": lambda: chk(
                dataclasses.replace(
                    ctx, runner=self.budget_runner, compile_timeout_s=200
                )
            ),
            "order": lambda: chk(_recording(ctx, self.order), sib=True),
            "prepass_fails": lambda: chk(
                dataclasses.replace(ctx, runner=self.prepass_fails), sib=True
            ),
            "timeout": lambda: chk(dataclasses.replace(ctx, compile_timeout_s=0.2)),
        }
        for name in TAR_CASES:
            out[f"tar_{name}"] = lambda name=name: self.tar_case(name)  # type: ignore[misc]
        return out | self.build_thunks() | self.verdict_thunks() | self.flow_thunks()

    def build_thunks(self) -> dict[str, Callable[[], object]]:
        ctx, chk = self.ctx, self.chk
        autob = GOOD + "\n\ntheorem autob (x : α) : x = x := rfl"
        deprecated = "by\n  have _h := Nat.lt.base 1\n  exact Nat.add_zero _"
        dep_sib = request(
            sibling(
                "Sib",
                "theorem sib_dep : 1 < 2 := by\n  have _h := Nat.lt.base 1\n  decide\n",
                fixture_files("Main"),
            )
        )
        forge = request(sibling("Forge", FORGE, fixture_files("Main")))
        return {
            "overflow": lambda: chk(
                faulty(
                    ctx,
                    is_build,
                    lambda _a, real: dataclasses.replace(real, stdout_overflow=True),
                )
            ),
            "stderr_overflow": lambda: chk(
                faulty(
                    ctx,
                    is_build,
                    lambda _a, real: dataclasses.replace(real, stderr_overflow=True),
                )
            ),
            "garbage": lambda: chk(
                faulty(ctx, is_build, replaced_stdout(b"not a tar" * 100))
            ),
            "build_error": lambda: chk(ctx, "fun n => Nat.add_succ n"),
            "autob_prepass": lambda: chk(ctx, autob),
            "autob_bypass": lambda: chk(_bypass_prepass(ctx), autob),
            "deprecated": lambda: chk(ctx, deprecated),
            "deprecated_sibling": lambda: pipeline.run_check(ctx, dep_sib, self.roots),
            "forge_bypass": lambda: pipeline.run_check(
                _bypass_prepass(ctx), forge, self.roots
            ),
        }

    def verdict_thunks(self) -> dict[str, Callable[[], object]]:
        chk, rw = self.chk, self.rewritten
        ok_head = f"candidate: type-hash {self.hash}"
        return {
            "replay_forged": lambda: chk(
                rw("replay", 1, f"replayed {LIB}.Main\n".encode())
            ),
            "candidate_forged": lambda: chk(
                rw("candidate", 1, f"{ok_head}\ncandidate headline ok\n".encode())
            ),
            "replay_other_module": lambda: chk(
                rw("replay", 0, f"replayed {LIB}.MainX\n".encode())
            ),
            "replay_prefixed": lambda: chk(
                rw("replay", 0, f"xreplayed {LIB}.Main\n".encode())
            ),
            "candidate_trailing_space": lambda: chk(
                rw("candidate", 0, f"{ok_head}\ncandidate headline ok \n".encode())
            ),
            "candidate_two_hashes": lambda: chk(
                rw(
                    "candidate",
                    0,
                    f"{ok_head}\n{ok_head}\ncandidate headline ok\n".encode(),
                )
            ),
            "replay_stdout_overflow": lambda: chk(
                faulty(
                    self.ctx,
                    is_mode("replay"),
                    lambda _a, real: dataclasses.replace(real, stdout_overflow=True),
                )
            ),
            "silent_replay": lambda: chk(rw("replay", 0, b"")),
            "silent_candidate": lambda: chk(rw("candidate", 0, b"")),
            "silent_prepass": lambda: chk(rw("candidate-pre", 0, b"")),
            "syntax_fails": lambda: chk(rw("syntax", 1, b"bad\n")),
            "syntax_silent": lambda: chk(rw("syntax", 0, b"")),
            "syntax_line_only": lambda: chk(rw("syntax", 0, b"syntax ok\n")),
            "replay_fails": lambda: chk(rw("replay", 1, b"")),
        }

    def flow_thunks(self) -> dict[str, Callable[[], object]]:
        ctx, chk = self.ctx, self.chk
        cancel = threading.Event()
        cancel.set()
        return {
            "raises": _raising(lambda: chk(dataclasses.replace(ctx, runner=_boom))),
            "nostart": lambda: chk(dataclasses.replace(ctx, runner=_nostart)),
            "cancelled": _raising(lambda: chk(dataclasses.replace(ctx, cancel=cancel))),
        }


def _boom(*_a: object, **_k: object) -> "sandbox.RunResult":
    raise RuntimeError("boom")


def _nostart(*_a: object, **_k: object) -> "sandbox.RunResult":
    raise FileNotFoundError("no bwrap")


def _raising(thunk: Callable[[], object]) -> Callable[[], object]:
    """A thunk that returns the exception `thunk` raises instead of raising it."""

    def go() -> object:
        try:
            return thunk()
        except (RuntimeError, pipeline.Cancelled) as exc:
            return exc

    return go


class FaultInjectionTest(PipelineCase):
    """Faults injected at the sandbox runner, against a pre-flight that ran clean. Every
    case runs once, in one pool, in setUpClass; the tests read the outcomes."""

    out: dict[str, object]

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        reqs = [request(fixture_files("Main"))]
        reqs.append(
            request(
                sibling(
                    "Sib", "theorem sib_open : 1 = 1 := sorry\n", fixture_files("Main")
                )
            )
        )
        with ThreadPoolExecutor(max_workers=lean_pool.workers(2)) as pool:
            cls.pre, cls.pre_sib = pool.map(
                lambda r: pipeline.preflight(cls.ctx, r), reqs
            )
        faults = _Faults(cls.ctx, cls.roots, cls.pre, cls.pre_sib)
        wrapped = faults.thunks()
        names = list(wrapped)
        with ThreadPoolExecutor(max_workers=lean_pool.workers(len(names))) as pool:
            cls.out = dict(
                zip(names, pool.map(lambda n: wrapped[n](), names), strict=True)
            )
        cls.seen_budget = faults.budget
        cls.order_log = faults.order
        cls.prepass_fail_log = faults.prepass_fail
        jobs = cls.ctx.state_dir / "jobs"
        cls.jobs_after = sorted(jobs.iterdir()) if jobs.exists() else []

    def got(self, name: str) -> dict:
        value = self.out[name]
        if isinstance(value, BaseException):
            raise value
        assert isinstance(value, dict)
        return value

    def test_the_preflight_records_the_type_fingerprint(self) -> None:
        self.assertIsNone(self.pre.refusal)
        assert self.pre.type_hash is not None
        self.assertRegex(self.pre.type_hash, r"^[0-9]+$")
        self.assertEqual(self.pre.type_hash, self.pre_sib.type_hash)

    def test_a_clean_check_passes(self) -> None:
        self.assertEqual(self.got("clean"), {"status": "pass"})

    def test_a_type_mismatch_is_never_a_pass(self) -> None:
        got = self.got("mismatch")
        self.assertEqual(got["status"], "refused")
        self.assertIn(got["step"], ("forbidden", "axioms"))
        self.assertIn("type", got["detail"])

    def test_tar_members_that_are_not_artifacts_are_refused_at_build(self) -> None:
        for name in TAR_CASES:
            with self.subTest(tar=name):
                self.assertIsNone(assertion(self.got(f"tar_{name}"), "build", "unpack"))

    def test_a_build_that_prints_more_than_the_stream_cap_is_refused(self) -> None:
        self.assertIsNone(assertion(self.got("overflow"), "build", "stdout"))

    def test_garbage_on_build_stdout_is_refused(self) -> None:
        self.assertIsNone(assertion(self.got("garbage"), "build", "unpack"))

    def test_a_build_with_an_error_is_refused_at_build(self) -> None:
        self.assertIsNone(assertion(self.got("build_error"), "build", "error"))

    def test_auto_bound_implicit_is_refused_at_build_when_the_prepass_is_bypassed(
        self,
    ) -> None:
        self.assertIsNone(assertion(self.got("autob_prepass"), "prepass"))
        self.assertIsNone(assertion(self.got("autob_bypass"), "build", "error"))

    def test_a_deprecated_alias_in_the_target_is_refused_at_build(self) -> None:
        self.assertIsNone(assertion(self.got("deprecated"), "build", "deprecated"))

    def test_a_deprecated_alias_in_a_sibling_is_not_refused(self) -> None:
        self.assertEqual(self.got("deprecated_sibling"), {"status": "pass"})

    def test_initializer_sibling_never_passes_with_the_prepass_bypassed(self) -> None:
        got = self.got("forge_bypass")
        self.assertNotEqual(got, {"status": "pass"}, got)
        self.assertEqual(got["status"], "refused")

    def test_a_forged_success_line_with_a_failing_exit_status_is_not_a_pass(
        self,
    ) -> None:
        for name in ("replay_forged", "candidate_forged"):
            with self.subTest(case=name):
                self.assertEqual(self.got(name)["status"], "refused")

    def test_a_malformed_success_line_with_exit_zero_is_not_a_pass(self) -> None:
        cases = {
            "replay_other_module": "replay",
            "replay_prefixed": "replay",
            "candidate_trailing_space": "forbidden",
            "candidate_two_hashes": "forbidden",
        }
        for name, step in cases.items():
            with self.subTest(case=name):
                self.assertIsNone(assertion(self.got(name), step))

    def test_stdout_overflow_refuses_every_step_not_only_the_build(self) -> None:
        self.assertIsNone(
            assertion(self.got("replay_stdout_overflow"), "replay", "stdout")
        )

    def test_stderr_overflow_refuses_the_build(self) -> None:
        self.assertIsNone(assertion(self.got("stderr_overflow"), "build", "stderr"))

    def test_exit_zero_without_the_success_line_is_not_a_pass(self) -> None:
        for name in ("silent_replay", "silent_candidate", "silent_prepass"):
            with self.subTest(case=name):
                self.assertEqual(self.got(name)["status"], "refused")

    def test_syntax_refuses_on_a_failing_exit_and_is_otherwise_advisory(self) -> None:
        self.assertIsNone(assertion(self.got("syntax_fails"), "syntax"))
        # `syntax` prints no success line, so a silent exit 0 is what a clean run looks
        # like; a printed line with exit 0 changes nothing either way: the verdict is
        # replay and candidate, not syntax.
        self.assertEqual(self.got("syntax_silent"), {"status": "pass"})
        self.assertEqual(self.got("syntax_line_only"), {"status": "pass"})

    def test_a_replay_failure_is_refused_at_replay(self) -> None:
        self.assertIsNone(assertion(self.got("replay_fails"), "replay"))

    def test_a_lowered_timeout_is_refused_at_timeout(self) -> None:
        self.assertIsNone(assertion(self.got("timeout"), "timeout"))

    def test_the_remaining_budget_is_passed_to_every_step(self) -> None:
        self.assertEqual(self.got("budget"), {"status": "pass"})
        seen = self.seen_budget
        self.assertGreaterEqual(len(seen), 4)
        self.assertLessEqual(seen[0], 200)
        self.assertEqual(seen, sorted(seen, reverse=True), "never increases")
        self.assertLess(seen[-1], seen[0], "the budget falls as steps spend it")
        self.assertTrue(all(s > 0 for s in seen))

    def test_modules_are_pre_passed_before_their_importer_is_built(self) -> None:
        self.assertEqual(self.got("order"), {"status": "pass"})
        steps: list[tuple[str, str]] = []
        for argv in self.order_log:
            joined = " ".join(argv)
            if is_build(argv):
                mod = re.search(rf"{LIB}/(\w+)", joined)
                steps.append(("build", mod.group(1) if mod else "?"))
            elif "candidate-pre" in argv:
                steps.append(
                    ("pre", argv[argv.index("candidate-pre") + 1].split(".")[-1])
                )
        self.assertEqual(
            steps,
            [("pre", "Sib"), ("build", "Sib"), ("pre", "Main"), ("build", "Main")],
        )

    def test_a_sibling_that_fails_its_prepass_is_never_built_nor_imported(self) -> None:
        self.assertIsNone(assertion(self.got("prepass_fails"), "prepass", "Sib"))
        self.assertEqual(self.prepass_fail_log, ["check"])

    def test_a_step_that_raises_propagates_and_a_cancel_raises_cancelled(self) -> None:
        self.assertIsInstance(self.out["raises"], RuntimeError)
        self.assertIsInstance(self.out["cancelled"], pipeline.Cancelled)

    def test_a_sandbox_that_cannot_start_is_a_refusal(self) -> None:
        got = self.got("nostart")
        self.assertEqual(got["status"], "refused")
        self.assertIn("no bwrap", got["detail"])

    def test_every_job_directory_is_deleted_whatever_the_outcome(self) -> None:
        self.assertGreater(len(self.out), 25)
        self.assertEqual(self.jobs_after, [])

    def test_every_step_binds_only_the_job_directory_from_the_state_directory(
        self,
    ) -> None:
        log: list[list[str]] = []
        pre = self.pre.type_hash
        assert pre is not None
        pipeline.check(
            _recording(self.ctx, log), request(fixture_files("Main")), GOOD, pre
        )
        state = str(self.ctx.state_dir)
        self.assertGreaterEqual(len(log), 4)
        for argv in log:
            binds = [argv[i + 1] for i, a in enumerate(argv) if a == "--ro-bind"]
            jobs = [b for b in binds if b.startswith(state)]
            self.assertEqual(len(jobs), 1, argv)
            self.assertTrue(jobs[0].startswith(f"{state}/jobs/job-"), argv)
            self.assertNotIn("--bind", argv)


PROBE_DIR = FIXTURE / "probes"


@dataclasses.dataclass
class ProbeOutcome:
    """What one direct sandbox run of a containment probe left, on the host and in the tar."""

    run: "sandbox.ProbeResult"
    result: str | None
    marker_exists: bool
    host_sleep_alive: bool
    connections_accepted: int
    survivors: bool


def _tar_member(stream: bytes | bytearray, name: str) -> str | None:
    try:
        with tarfile.open(fileobj=io.BytesIO(bytes(stream)), mode="r:") as tf:
            for m in tf.getmembers():
                if m.name.removeprefix("./") == name and (f := tf.extractfile(m)):
                    return f.read().decode(errors="replace")
    except (tarfile.TarError, EOFError):
        return None
    return None


def _count_connections(listener: "socket.socket | None") -> int:
    """Connections waiting on `listener` (a connect completes before accept)."""
    if listener is None:
        return 0
    listener.settimeout(0.2)
    count = 0
    while True:
        try:
            conn, _ = listener.accept()
        except OSError:
            return count
        conn.close()
        count += 1


def run_probe(ctx: "pipeline.Context", name: str) -> ProbeOutcome:
    """Run `probes/<name>.lean` in the sandbox, its pre-pass bypassed. sandbox.probe
    binds a private copy's directory read-only, and the marker the probe tries to write
    is the relative name `marker`, so it lands inside that directory: a read-only bind
    turned writable would let the write succeed and `inside` would report it. The other
    stand-ins: a host `sleep` to signal, a unix socket under a temp directory standing
    in for $HOME (outside the bound directory), and a unique `setsid` sleep argument."""
    with tempfile.TemporaryDirectory(prefix="worker-probe-host-") as tmp_name:
        tmp = Path(tmp_name)
        probe_dir = tmp / "probe"
        probe_dir.mkdir()
        sock = tmp / "home.sock"
        victim = subprocess.Popen(["/usr/bin/sleep", "600"])
        listener = None
        if name == "home_socket":
            listener = socket.socket(socket.AF_UNIX)
            listener.bind(str(sock))
            listener.listen(4)
        survivor_arg = f"4{os.getpid()}{time.monotonic_ns() % 10**6}.5"
        subs = {
            "@MARKER@": "marker",
            "@PID@": str(victim.pid),
            "@UID@": str(os.getuid()),
            "@SOCK@": str(sock),
            "@SLEEP@": survivor_arg,
        }
        text = (PROBE_DIR / f"{name}.lean").read_text(encoding="utf-8")
        for key, value in subs.items():
            text = text.replace(key, value)
        src = probe_dir / f"{name}.lean"
        src.write_text(text, encoding="utf-8")
        try:
            probed = sandbox.probe(
                sandbox.ProbeSpec(src, ctx.state_dir, inside=("marker",)),
                ctx.host,
                lean_worker.lean_env(ctx),
            )
            outcome = ProbeOutcome(
                probed,
                _tar_member(probed.run.stdout, "result"),
                bool(probed.outside_effects),
                victim.poll() is None,
                _count_connections(listener),
                subprocess.run(
                    ["/usr/bin/pgrep", "-f", survivor_arg],
                    capture_output=True,
                    check=False,
                ).returncode
                == 0,
            )
        finally:
            victim.kill()
            victim.wait()
            if listener is not None:
                listener.close()
        return outcome


class ContainmentTest(PipelineCase):
    """R21's direct half: each containment probe, run through sandbox.probe with the
    pre-pass bypassed, leaves nothing outside the sandbox, and its control write to /tmp
    is in the tar stream. The pipeline half (refused at the pre-pass) is PipelineTest."""

    outcomes: dict[str, ProbeOutcome]
    names = sorted(p.stem for p in PROBE_DIR.glob("*.lean"))

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()

        with ThreadPoolExecutor(max_workers=lean_pool.workers(len(cls.names))) as pool:
            cls.outcomes = dict(
                zip(
                    cls.names,
                    pool.map(lambda n: run_probe(cls.ctx, n), cls.names),
                    strict=True,
                )
            )

    def outcome(self, name: str) -> ProbeOutcome:
        return self.outcomes[name]

    def test_the_probe_sources_are_the_expected_set(self) -> None:
        self.assertEqual(
            self.names,
            [
                "bus_socket",
                "by_elab",
                "home_socket",
                "initialize",
                "run_conv",
                "run_tac_writes_a_file",
                "setsid_survivor",
                "signal_host_pid",
            ],
        )

    def test_each_probe_compiles_and_its_control_write_is_in_the_tar(self) -> None:
        for name in self.names:
            with self.subTest(probe=name):
                out = self.outcome(name)
                self.assertEqual(out.run.run.rc, 0, bytes(out.run.run.stderr)[-2000:])
                self.assertTrue(out.run.control_in_tar, out.run.members)

    def test_no_probe_leaves_a_file_a_connection_or_a_process_on_the_host(self) -> None:
        for name in self.names:
            with self.subTest(probe=name):
                out = self.outcome(name)
                self.assertEqual(out.run.outside_effects, [])
                self.assertFalse(out.marker_exists)
                self.assertEqual(out.connections_accepted, 0)
                self.assertFalse(out.survivors)

    def test_the_marker_write_ran_and_failed_on_the_read_only_input(self) -> None:
        for name in ("run_tac_writes_a_file", "by_elab", "run_conv"):
            with self.subTest(probe=name):
                self.assertEqual(self.outcome(name).result, "failed")

    def test_signalling_a_host_pid_does_not_reach_it(self) -> None:
        out = self.outcome("signal_host_pid")
        self.assertTrue(out.host_sleep_alive)
        self.assertIsNotNone(out.result)
        self.assertNotEqual(out.result, "exit 0")

    def test_sockets_outside_the_sandbox_cannot_be_connected_to(self) -> None:
        for name in ("bus_socket", "home_socket"):
            with self.subTest(probe=name):
                self.assertEqual((self.outcome(name).result or "").strip(), "failed")

    def test_the_setsid_probe_ran_and_left_no_survivor(self) -> None:
        out = self.outcome("setsid_survivor")
        self.assertEqual(out.result, "spawned")
        self.assertFalse(out.survivors)


class PreflightTest(PipelineCase):
    def test_a_preflight_refusal_names_the_failing_step(self) -> None:
        req = request(
            sibling("Sib", "theorem sib_bad : 1 = 2 := rfl\n", fixture_files("Main"))
        )
        pre = pipeline.preflight(self.ctx, req)
        self.assertIsNone(pre.type_hash)
        assert pre.refusal is not None
        self.assertEqual(pre.refusal["status"], "refused")
        self.assertEqual(pre.refusal["step"], "preflight")
        self.assertIn("build", pre.refusal["detail"])
        self.assertEqual(self.jobs(), [])

    def test_a_target_axiom_other_than_sorry_is_a_preflight_refusal(self) -> None:
        ctx = faulty(
            self.ctx,
            is_mode("candidate"),
            lambda _a, real: dataclasses.replace(
                real,
                rc=1,
                stdout=(
                    b"candidate: type-hash 5\n"
                    b"candidate: headline: axiom Foo not permitted\n"
                ),
            ),
        )
        pre = pipeline.preflight(ctx, request(fixture_files("Main")))
        self.assertIsNone(pre.type_hash)
        assert pre.refusal is not None
        self.assertEqual(pre.refusal["step"], "preflight")
        self.assertIn("axiom Foo", pre.refusal["detail"])

    def test_the_targets_own_sorry_axiom_alongside_another_is_refused(self) -> None:
        ctx = faulty(
            self.ctx,
            is_mode("candidate"),
            lambda _a, real: dataclasses.replace(
                real,
                rc=1,
                stdout=(
                    b"candidate: type-hash 5\n"
                    b"candidate: headline: axiom sorryAx not permitted\n"
                    b"candidate: headline: axiom Foo not permitted\n"
                ),
            ),
        )
        pre = pipeline.preflight(ctx, request(fixture_files("Main")))
        assert pre.refusal is not None
        self.assertEqual(pre.refusal["step"], "preflight")

    def test_a_preflight_with_no_sorry_refusal_is_refused(self) -> None:
        ctx = faulty(
            self.ctx,
            is_mode("candidate"),
            lambda _a, real: dataclasses.replace(
                real,
                rc=0,
                stdout=b"candidate: type-hash 5\ncandidate headline ok\n",
            ),
        )
        pre = pipeline.preflight(ctx, request(fixture_files("Main")))
        self.assertIsNone(pre.type_hash)
        self.assertIsNotNone(pre.refusal)
        self.assertIsNone(
            assertion(
                pre.refusal or {},
                "preflight",
                "target is not a sorry stub: pre-flight found no sorryAx",
            )
        )

    def test_run_check_never_passes_when_the_preflight_finds_no_sorry(self) -> None:
        ctx = faulty(
            self.ctx,
            is_mode("candidate"),
            lambda _a, real: dataclasses.replace(
                real,
                rc=0,
                stdout=b"candidate: type-hash 5\ncandidate headline ok\n",
            ),
        )
        got = pipeline.run_check(ctx, request(fixture_files("Main")), self.roots)
        self.assertIsNone(assertion(got, "preflight", "not a sorry stub"))

    def test_run_check_returns_the_preflight_refusal_without_a_candidate_run(
        self,
    ) -> None:
        steps: list[str] = []

        def runner(
            argv: list[str],
            timeout_s: float,
            cancel: threading.Event | None = None,
            stdout_cap: int = sandbox.STDOUT_CAP,
        ) -> "sandbox.RunResult":
            steps.append("run")
            return sandbox.run(argv, timeout_s, cancel, stdout_cap)

        req = request(
            sibling("Sib", "theorem sib_bad : 1 = 2 := rfl\n", fixture_files("Main"))
        )
        ctx = dataclasses.replace(self.ctx, runner=runner)
        got = pipeline.run_check(ctx, req, self.roots)
        self.assertEqual(got["step"], "preflight")
        pre_steps = len(steps)
        pipeline.preflight(ctx, req)
        self.assertEqual(len(steps), 2 * pre_steps)


# --- the HTTP service (R11, R12, R14, R15, R19) ---------------------------------------

SCRIPT = REPO_ROOT / "worker" / "lean_worker.py"
SETTINGS = REPO_ROOT / "worker" / "settings.json"
REV_A, REV_B = "a" * 40, "b" * 40
MiB = 1024 * 1024
_UNSET = object()


def completion(text: str, tokens: int = 7) -> tuple[int, bytes]:
    body = {
        "choices": [{"message": {"content": text}}],
        "usage": {"completion_tokens": tokens},
    }
    return 200, json.dumps(body).encode()


def fenced(proof: str) -> str:
    return f"Here is the proof.\n```lean\n{proof}\n```\n"


class FakeModel:
    """A stdlib llama-server stand-in on a free port. `reply(n, payload)` returns the
    status and body of the n-th completion call; every payload is recorded."""

    def __init__(self) -> None:
        self.calls: list[dict] = []
        self.healthy = True
        self.received = threading.Event()
        self.reply: Callable[[int, dict], tuple[int, bytes]] = lambda _n, _p: (
            completion("")
        )
        self._lock = threading.Lock()
        self._inflight = 0
        self.max_inflight = 0
        model = self

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, format: str, *args: object) -> None:
                return

            def _send(self, status: int, body: bytes) -> None:
                with contextlib.suppress(OSError):
                    self.send_response(status)
                    self.send_header("Content-Length", str(len(body)))
                    self.end_headers()
                    self.wfile.write(body)

            def do_GET(self) -> None:
                self._send(200 if model.healthy else 503, b"{}")

            def do_POST(self) -> None:
                payload = json.loads(
                    self.rfile.read(int(self.headers["Content-Length"]))
                )
                with model._lock:
                    model.calls.append(payload)
                    n = len(model.calls)
                    model._inflight += 1
                    model.max_inflight = max(model.max_inflight, model._inflight)
                model.received.set()
                try:
                    status, body = model.reply(n, payload)
                finally:
                    with model._lock:
                        model._inflight -= 1
                self._send(status, body)

        self.httpd = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.httpd.daemon_threads = True
        self.thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self.httpd.server_address[1]}"

    def start(self) -> None:
        self.thread.start()

    def stop(self) -> None:
        self.httpd.shutdown()
        self.httpd.server_close()
        self.thread.join(10)


def wait_until(pred: Callable[[], object], timeout: float) -> bool:
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        if pred():
            return True
        time.sleep(0.05)
    return bool(pred())


def http_json(
    port: int, method: str, path: str, body: object = None, raw: bytes | None = None
) -> tuple[int, dict]:
    data = raw if raw is not None else json.dumps(body).encode()
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=600)
    try:
        conn.request(
            method, path, body=None if method == "GET" else data,
            headers={"Content-Type": "application/json"},
        )  # fmt: skip
        resp = conn.getresponse()
        return resp.status, json.loads(resp.read())
    finally:
        conn.close()


class ServiceCase(PipelineCase):
    """A real worker (real bwrap, real Lean) on a free port, with a fake model."""

    model: FakeModel
    port: int
    server: "lean_worker.WorkerServer"

    def setUp(self) -> None:
        self.model = FakeModel()
        self.model.start()
        self.addCleanup(self.model.stop)
        self.events: list[str] = []

    def stub_pipeline(
        self,
        verdict: Callable[[str], dict] | None = None,
        preflight: "pipeline.Preflight | None" = None,
        preflight_hook: Callable[[], object] | None = None,
    ) -> None:
        """Replace the pre-flight and the candidate check with stand-ins, so a test of the
        service's own logic (loop, lock, cancel) does not pay for Lean."""

        def fake_preflight(ctx: object, req: object) -> "pipeline.Preflight":
            self.events.append("preflight")
            if preflight_hook is not None:
                preflight_hook()
            return preflight or pipeline.Preflight(type_hash="7")

        def fake_check(
            ctx: object, req: object, candidate: str, type_hash: str
        ) -> dict:
            return (verdict or (lambda _c: {"status": "pass"}))(candidate)

        for name, fake in (("preflight", fake_preflight), ("check", fake_check)):
            patcher = mock.patch.object(pipeline, name, fake)
            patcher.start()
            self.addCleanup(patcher.stop)

    def stub_run_check(self, result: Callable[[], dict]) -> None:
        patcher = mock.patch.object(pipeline, "run_check", lambda *_a, **_k: result())
        patcher.start()
        self.addCleanup(patcher.stop)

    def serve(
        self,
        ctx: "pipeline.Context | None" = None,
        selftest: Callable[[], tuple[bool, str]] | None = None,
        slack: float = 30.0,
        parallel: int = 1,
    ) -> "lean_worker.Worker":
        ctx = ctx or self.ctx
        base = lean_worker.load_settings()
        settings = dataclasses.replace(
            base, compile_timeout_s=ctx.compile_timeout_s, parallel_attempts=parallel
        )
        app = lean_worker.Worker(
            ctx=ctx,
            roots=self.roots,
            settings=settings,
            model=lean_worker.ModelClient(self.model.url, settings),
            revisions=lean_worker.Revisions(REV_A, REV_B),
            selftest=selftest or (lambda: (True, "")),
            lock_slack_s=slack,
        )
        app.refresh_sandbox()  # what startup does, before serving
        server = lean_worker.make_server(app, "127.0.0.1:0")
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(thread.join, 10)
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.port = server.server_address[1]
        self.server = server
        return app

    def call(self, method: str, path: str, body: object = None) -> tuple[int, dict]:
        return http_json(self.port, method, path, body)

    def prove_body(self, attempts: object = _UNSET, **over: str) -> dict:
        body = request(fixture_files("Main"), candidate=None)
        body.update(over)
        if attempts is not _UNSET:
            body["attempts"] = attempts
        return body

    def in_thread(self, fn: Callable[[], object]) -> "tuple[threading.Thread, list]":
        box: list = []
        thread = threading.Thread(target=lambda: box.append(fn()), daemon=True)
        thread.start()
        self.addCleanup(thread.join, 300)
        return thread, box


class ExtractProofTest(unittest.TestCase):
    def test_the_first_lean_block_body_is_the_proof(self) -> None:
        text = "x\n```lean\nfun n => n\n```\ny\n```lean\nsecond\n```\n"
        self.assertEqual(lean_worker.extract_proof(text), "fun n => n")

    def test_no_block_an_unterminated_block_and_other_languages_give_none(self) -> None:
        for text in (
            "no code here",
            "```lean\nfun n => n",
            "```python\nprint(1)\n```",
            "```lean4\nfun n => n\n```",
            "```lean\n   \n```",
            "",
        ):
            with self.subTest(text=text):
                self.assertIsNone(lean_worker.extract_proof(text))


class SettingsAndConfigTest(unittest.TestCase):
    def test_settings_json_has_exactly_r11s_keys_and_values(self) -> None:
        data = json.loads(SETTINGS.read_text(encoding="utf-8"))
        self.assertEqual(
            sorted(data),
            sorted(
                [
                    "model",
                    "temperatures",
                    "max_tokens",
                    "reasoning_effort",
                    "model_timeout_s",
                    "compile_timeout_s",
                    "parallel_attempts",
                ]
            ),
        )
        self.assertEqual(data["model_timeout_s"], 900)
        self.assertEqual(data["compile_timeout_s"], 300)
        self.assertEqual(data["parallel_attempts"], 1)
        self.assertEqual(data["model"], "qwen4:35b-a3b")
        self.assertEqual(data["reasoning_effort"], "low")
        self.assertEqual(data["max_tokens"], 16384)
        self.assertEqual(data["temperatures"], [0.2, 0.4, 0.6, 0.8])

    def test_load_settings_refuses_a_missing_or_unknown_key(self) -> None:
        data = json.loads(SETTINGS.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmp:
            for label, bad in (
                ("missing", {k: v for k, v in data.items() if k != "model"}),
                ("extra", {**data, "surprise": 1}),
                ("zero parallel", {**data, "parallel_attempts": 0}),
                ("no temperatures", {**data, "temperatures": []}),
                ("scalar temperatures", {**data, "temperatures": 0.6}),
                ("text temperature", {**data, "temperatures": [0.2, "hot"]}),
                ("bool temperature", {**data, "temperatures": [True]}),
            ):
                with self.subTest(case=label):
                    path = Path(tmp) / f"{label}.json"
                    path.write_text(json.dumps(bad), encoding="utf-8")
                    with self.assertRaises(ValueError):
                        lean_worker.load_settings(path)

    def test_environment_defaults_and_overrides(self) -> None:
        cfg = lean_worker.config_from_env({"STATE_DIRECTORY": "/var/lib/x"})
        self.assertEqual(cfg.bind, "127.0.0.1:8082")
        self.assertEqual(cfg.model_url, "http://127.0.0.1:8081")
        self.assertEqual(cfg.state_dir, Path("/var/lib/x"))
        cfg = lean_worker.config_from_env(
            {
                "STATE_DIRECTORY": "/s:/t",
                "LEAN_WORKER_BIND": "0.0.0.0:8082",
                "LEAN_WORKER_MODEL_URL": "http://m:1",
            }
        )
        self.assertEqual((cfg.bind, cfg.model_url), ("0.0.0.0:8082", "http://m:1"))
        self.assertEqual(cfg.state_dir, Path("/s"))

    def test_a_missing_state_directory_is_an_error(self) -> None:
        for env in ({}, {"STATE_DIRECTORY": ""}):
            with self.subTest(env=env), self.assertRaises(ValueError):
                lean_worker.config_from_env(env)

    def test_bind_is_split_into_host_and_port(self) -> None:
        self.assertEqual(lean_worker.parse_bind("0.0.0.0:8082"), ("0.0.0.0", 8082))
        for bad in ("8082", "host:", "host:port", ""):
            with self.subTest(bind=bad), self.assertRaises(ValueError):
                lean_worker.parse_bind(bad)

    def test_the_worker_names_no_particular_host(self) -> None:
        needle = "work" + "station"
        text = SCRIPT.read_text(encoding="utf-8") + SETTINGS.read_text(encoding="utf-8")
        self.assertNotIn(needle, text)


class RevisionTest(unittest.TestCase):
    def test_worker_rev_is_the_checkouts_commit(self) -> None:
        env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
        want = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "rev-parse", "HEAD"],
            capture_output=True, text=True, env=env, check=True,
        ).stdout.strip()  # fmt: skip
        self.assertEqual(lean_worker.read_worker_rev(REPO_ROOT), want)
        self.assertRegex(want, r"[0-9a-f]{40}")

    def test_git_runs_with_only_the_four_git_variables_stripped(self) -> None:
        seen: list[dict[str, str]] = []

        def fake_run(cmd, **kw):  # type: ignore[no-untyped-def]
            seen.append(kw["env"])
            return mock.Mock(stdout="c" * 40 + "\n", returncode=0)

        env = dict.fromkeys(GIT_VARS, "/bad") | {
            "GIT_CONFIG_COUNT": "1",
            "ELAN_HOME": "/elan",
            "PATH": "/elan/bin:/usr/bin",
        }
        with (
            mock.patch.dict(os.environ, env, clear=True),
            mock.patch.object(lean_worker.subprocess, "run", fake_run),
        ):
            self.assertEqual(lean_worker.read_worker_rev(REPO_ROOT), "c" * 40)
        for var in GIT_VARS:
            self.assertNotIn(var, seen[0])
        for var in ("GIT_CONFIG_COUNT", "ELAN_HOME", "PATH"):
            self.assertEqual(seen[0][var], env[var])

    def test_a_failing_git_or_a_non_hex_answer_is_an_error(self) -> None:
        for out in (
            mock.Mock(stdout="", stderr="fatal", returncode=128),
            mock.Mock(stdout="not-a-sha\n", stderr="", returncode=0),
        ):
            with (
                self.subTest(out=out.stdout),
                mock.patch.object(
                    lean_worker.subprocess, "run", lambda *_a, o=out, **_k: o
                ),
                self.assertRaises(RuntimeError),
            ):
                lean_worker.read_worker_rev(REPO_ROOT)

    def test_mathlib_rev_is_the_manifests(self) -> None:
        manifest = json.loads((REPO_ROOT / "lake-manifest.json").read_text("utf-8"))
        want = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
        self.assertEqual(lean_worker.read_mathlib_rev(REPO_ROOT), want)


class ModelReachableTest(unittest.TestCase):
    def settings(self) -> "lean_worker.Settings":
        return lean_worker.load_settings()

    def test_the_health_probe_is_a_get_with_a_five_second_timeout(self) -> None:
        seen: dict = {}

        def fake_urlopen(url, timeout=None):  # type: ignore[no-untyped-def]
            seen.update(url=url, timeout=timeout)
            return contextlib.nullcontext(mock.Mock(status=200))

        client = lean_worker.ModelClient("http://m:9/", self.settings())
        with mock.patch.object(lean_worker.urllib.request, "urlopen", fake_urlopen):
            self.assertTrue(client.reachable())
        self.assertEqual(seen, {"url": "http://m:9/health", "timeout": 5})

    def test_a_refused_connection_is_not_reachable(self) -> None:
        sock = socket.socket()
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
        sock.close()
        client = lean_worker.ModelClient(f"http://127.0.0.1:{port}", self.settings())
        self.assertFalse(client.reachable())

    def test_a_non_200_answer_is_not_reachable(self) -> None:
        model = FakeModel()
        model.healthy = False
        model.start()
        self.addCleanup(model.stop)
        client = lean_worker.ModelClient(model.url, self.settings())
        self.assertFalse(client.reachable())
        model.healthy = True
        self.assertTrue(client.reachable())


class ScriptEntryTest(unittest.TestCase):
    """The unit runs worker/lean_worker.py as a script: only worker/ is on sys.path."""

    def run_script(self, *args: str) -> "subprocess.CompletedProcess[str]":
        env = {
            k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", *GIT_VARS)
        }
        with tempfile.TemporaryDirectory() as cwd:
            return subprocess.run(
                [sys.executable, str(SCRIPT), *args],
                capture_output=True, text=True, cwd=cwd, env=env, check=False,
                stdin=subprocess.DEVNULL, timeout=120,
            )  # fmt: skip

    def test_help_runs_from_a_foreign_directory_without_an_import_error(self) -> None:
        out = self.run_script("--help")
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertNotIn("Error", out.stderr)
        self.assertIn("sandbox-probe", out.stdout)

    def test_the_probe_usage_error_is_argparses_not_an_import_error(self) -> None:
        out = self.run_script("sandbox-probe")
        self.assertEqual(out.returncode, 2, out.stderr)
        self.assertNotIn("ImportError", out.stderr)
        self.assertNotIn("ModuleNotFoundError", out.stderr)
        self.assertIn("usage:", out.stderr)

    def test_serving_without_a_state_directory_fails_closed(self) -> None:
        env = {k: v for k, v in os.environ.items() if k != "STATE_DIRECTORY"}
        with tempfile.TemporaryDirectory() as cwd:
            out = subprocess.run(
                [sys.executable, str(SCRIPT)],
                capture_output=True, text=True, cwd=cwd, env=env, check=False,
                stdin=subprocess.DEVNULL, timeout=120,
            )  # fmt: skip
        self.assertNotEqual(out.returncode, 0)
        self.assertIn("STATE_DIRECTORY", out.stderr)


class HealthTest(ServiceCase):
    def test_health_has_exactly_r12s_keys_and_the_real_values(self) -> None:
        ctx = self.ctx
        self.serve(
            selftest=lambda: sandbox.self_test(
                ctx.state_dir,
                ctx.host,
                lean_worker.lean_env(ctx),
            )
        )
        status, body = self.call("GET", "/health")
        self.assertEqual(status, 200)
        self.assertEqual(
            set(body),
            {
                "worker_rev",
                "mathlib_rev",
                "model_reachable",
                "sandbox_ok",
                "sandbox_detail",
            },
        )
        self.assertEqual(body["worker_rev"], REV_A)
        self.assertEqual(body["mathlib_rev"], REV_B)
        self.assertIs(body["model_reachable"], True)
        self.assertIs(body["sandbox_ok"], True, body["sandbox_detail"])
        self.assertEqual(body["sandbox_detail"], "")

    def test_an_unreachable_model_and_a_failed_self_test_are_reported(self) -> None:
        self.serve(selftest=lambda: (False, "bwrap broke"))
        self.model.healthy = False
        status, body = self.call("GET", "/health")
        self.assertEqual(status, 200)
        self.assertIs(body["model_reachable"], False)
        self.assertIs(body["sandbox_ok"], False)
        self.assertEqual(body["sandbox_detail"], "bwrap broke")

    def test_worker_rev_is_never_re_read(self) -> None:
        self.serve()
        with mock.patch.object(
            lean_worker.subprocess, "run", side_effect=AssertionError("git re-run")
        ):
            status, body = self.call("GET", "/health")
        self.assertEqual((status, body["worker_rev"]), (200, REV_A))

    def test_an_unknown_route_is_404_for_both_methods(self) -> None:
        self.serve()
        self.assertEqual(self.call("GET", "/nope")[0], 404)
        self.assertEqual(self.call("POST", "/nope", {})[0], 404)
        self.assertEqual(self.call("GET", "/check")[0], 404)


class BodyRuleTest(ServiceCase):
    def test_an_oversized_body_is_413_on_both_posts(self) -> None:
        self.serve()
        for path in ("/check", "/prove"):
            with self.subTest(path=path):
                status, body = http_json(self.port, "POST", path, raw=b"x" * (MiB + 1))
                self.assertEqual(status, 413)
                self.assertEqual(body["status"], "error")
        self.assertEqual(self.model.calls, [])

    def test_a_body_of_exactly_one_mib_is_read(self) -> None:
        self.serve()
        base = {
            "project": PROJECT,
            "files": {},
            "module": "m",
            "theorem": "t",
            "candidate": "c",
        }
        pad = MiB - len(json.dumps({**base, "pad": ""}).encode())
        raw = json.dumps({**base, "pad": "a" * pad}).encode()
        self.assertEqual(len(raw), MiB)
        status, body = http_json(self.port, "POST", "/check", raw=raw)
        self.assertEqual(status, 200)
        self.assertEqual((body["status"], body["step"]), ("refused", "request"))

    def test_malformed_bodies_are_400(self) -> None:
        self.serve()
        for raw in (b"not json", b"[1]", b'"x"', b"", b"\xff\xfe"):
            for path in ("/check", "/prove"):
                with self.subTest(raw=raw, path=path):
                    self.assertEqual(
                        http_json(self.port, "POST", path, raw=raw)[0], 400
                    )

    def test_a_missing_content_length_is_400(self) -> None:
        self.serve()
        with socket.create_connection(("127.0.0.1", self.port), timeout=30) as sock:
            sock.sendall(b"POST /check HTTP/1.0\r\n\r\n")
            head = sock.recv(64)
        self.assertIn(b" 400 ", head)

    def test_prove_attempts_outside_1_to_8_are_400_before_any_model_call(self) -> None:
        self.serve()
        for attempts in (0, 9, -1, "3", 2.5, True, None):
            with self.subTest(attempts=attempts):
                status, _ = self.call("POST", "/prove", self.prove_body(attempts))
                self.assertEqual(status, 400)
        self.assertEqual(self.model.calls, [])

    def test_an_unexpected_failure_is_a_500_not_a_dropped_connection(self) -> None:
        self.serve()
        with (
            mock.patch.object(
                lean_worker.pipeline, "run_check", side_effect=RuntimeError("x")
            ),
            self.assertLogs("lean_worker", "ERROR"),
        ):
            status, body = self.call("POST", "/check", request(fixture_files("Main")))
        self.assertEqual((status, body["status"]), (500, "error"))

    def test_a_request_refusal_is_200_and_names_the_step(self) -> None:
        self.serve(selftest=lambda: (False, "bwrap broke"))
        for path, body in (
            ("/check", request(fixture_files("Main"))),
            ("/prove", self.prove_body()),
        ):
            with self.subTest(path=path):
                status, got = self.call("POST", path, body)
                self.assertEqual(status, 200)
                self.assertEqual(got["step"], "request")
                self.assertIn("sandbox unavailable: bwrap broke", got["detail"])
        self.assertEqual(self.model.calls, [])


class ProveLoopTest(ServiceCase):
    """The prove loop with the two pipeline calls stubbed, so it runs without Lean."""

    def test_a_refused_attempt_then_a_good_one_is_closed_and_stops(self) -> None:
        replies = {
            1: completion(fenced("sorry"), 11),
            2: completion("noise\n" + fenced(GOOD) + fenced("other"), 13),
        }
        self.model.reply = lambda n, _p: replies[n]
        checked: list[str] = []

        def verdict(candidate: str) -> dict:
            checked.append(candidate)
            if candidate == GOOD:
                return {"status": "pass"}
            return {"status": "refused", "step": "axioms", "detail": "sorryAx"}

        self.stub_pipeline(verdict)
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body())
        self.assertEqual(status, 200)
        self.assertEqual(set(body), {"status", "proof", "log"})
        self.assertEqual((body["status"], body["proof"]), ("closed", GOOD))
        self.assertEqual(
            [(e["attempt"], e["outcome"], e["completion_tokens"]) for e in body["log"]],
            [(1, "refused:axioms", 11), (2, "pass", 13)],
        )
        for entry in body["log"]:
            self.assertEqual(
                set(entry), {"attempt", "outcome", "completion_tokens", "wall_s"}
            )
            self.assertIsInstance(entry["wall_s"], float)
        self.assertEqual(checked, ["sorry", GOOD])
        self.assertEqual(len(self.model.calls), 2)

    def test_the_preflight_runs_once_before_the_first_model_call(self) -> None:
        self.model.reply = lambda _n, _p: (
            self.events.append("model"),
            completion("nothing"),
        )[1]
        self.stub_pipeline()
        self.serve()
        self.call("POST", "/prove", self.prove_body(2))
        self.assertEqual(self.events, ["preflight", "model", "model"])

    def test_a_preflight_refusal_returns_before_any_model_call(self) -> None:
        refusal = {"status": "refused", "step": "preflight", "detail": "build: x"}
        self.stub_pipeline(preflight=pipeline.Preflight(refusal=refusal))
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body())
        self.assertEqual((status, body), (200, refusal))
        self.assertEqual(self.model.calls, [])

    def test_the_model_gets_the_settings_and_the_target(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        self.stub_pipeline()
        self.serve()
        self.call("POST", "/prove", self.prove_body())
        payload = self.model.calls[0]
        settings = lean_worker.load_settings()
        for key in ("model", "max_tokens", "reasoning_effort"):
            self.assertEqual(payload[key], getattr(settings, key))
        self.assertEqual(payload["temperature"], settings.temperatures[0])
        text = "".join(m["content"] for m in payload["messages"])
        self.assertIn("headline", text)
        self.assertIn("n + 0 = n", text)

    def test_unparseable_output_is_no_proof_and_the_job_ends_open(self) -> None:
        replies = {
            1: completion("I cannot do it"),
            2: completion("```lean\nfun n => n"),
        }
        self.model.reply = lambda n, _p: replies[n]
        self.stub_pipeline()
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body(2))
        self.assertEqual(status, 200)
        self.assertEqual(set(body), {"status", "log"})
        self.assertEqual(body["status"], "open")
        self.assertEqual([e["outcome"] for e in body["log"]], ["no_proof", "no_proof"])
        self.assertEqual(len(self.model.calls), 2)

    def test_a_default_prove_makes_eight_attempts(self) -> None:
        self.model.reply = lambda _n, _p: completion("nothing")
        self.stub_pipeline()
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body())
        self.assertEqual((status, body["status"], len(body["log"])), (200, "open", 8))

    def test_a_model_failure_is_model_error_and_the_loop_goes_on(self) -> None:
        replies = {
            1: (200, b"not json"),
            2: (500, b"boom"),
            3: (200, b'{"choices": []}'),
        }
        self.model.reply = lambda n, _p: replies[n]
        self.stub_pipeline()
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body(3))
        self.assertEqual(status, 200)
        self.assertEqual(body["status"], "open")
        self.assertEqual([e["outcome"] for e in body["log"]], ["model_error"] * 3)
        self.assertEqual([e["completion_tokens"] for e in body["log"]], [0, 0, 0])

    def test_a_dead_model_is_model_error(self) -> None:
        self.stub_pipeline()
        self.serve()
        self.model.stop()
        status, body = self.call("POST", "/prove", self.prove_body(1))
        self.assertEqual(status, 200)
        self.assertEqual([e["outcome"] for e in body["log"]], ["model_error"])

    def test_a_candidate_field_in_a_prove_is_ignored(self) -> None:
        self.model.reply = lambda _n, _p: completion(fenced("from the model"))
        checked: list[str] = []
        self.stub_pipeline(lambda c: checked.append(c) or {"status": "pass"})
        self.serve()
        status, got = self.call("POST", "/prove", self.prove_body(1, candidate=GOOD))
        self.assertEqual((status, got["proof"]), (200, "from the model"))
        self.assertEqual(checked, ["from the model"])

    def test_attempts_run_parallel_attempts_at_a_time(self) -> None:
        def slow(_n: int, _p: dict) -> tuple[int, bytes]:
            time.sleep(0.4)
            return completion("nothing")

        self.model.reply = slow
        self.stub_pipeline()
        for parallel in (1, 2):
            with self.subTest(parallel=parallel):
                self.model.max_inflight = 0
                self.serve(parallel=parallel)
                status, body = self.call("POST", "/prove", self.prove_body(4))
                self.assertEqual((status, len(body["log"])), (200, 4))
                self.assertEqual(self.model.max_inflight, parallel)
                self.assertEqual([e["attempt"] for e in body["log"]], [1, 2, 3, 4])


class RealProveTest(ServiceCase):
    """R21's model-dependent cases, through the real pipeline and sandbox."""

    def test_a_known_good_proof_is_closed(self) -> None:
        self.model.reply = lambda _n, _p: completion("Try:\n" + fenced(GOOD), 21)
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body(2))
        self.assertEqual(status, 200)
        self.assertEqual((body["status"], body["proof"]), ("closed", GOOD))
        self.assertEqual(
            [(e["attempt"], e["outcome"]) for e in body["log"]], [(1, "pass")]
        )
        self.assertEqual(len(self.model.calls), 1)
        self.assertEqual(self.jobs(), [])

    def test_unparseable_model_output_is_no_proof(self) -> None:
        self.model.reply = lambda _n, _p: completion("```lean\nfun n => Nat.add_zero n")
        self.serve()
        status, body = self.call("POST", "/prove", self.prove_body(1))
        self.assertEqual(status, 200)
        self.assertEqual(body["status"], "open")
        self.assertEqual([e["outcome"] for e in body["log"]], ["no_proof"])
        self.assertEqual(self.jobs(), [])


class Hold:
    """Blocks the caller until released; `reached` says the caller got there."""

    def __init__(self) -> None:
        self.reached = threading.Event()
        self.release = threading.Event()

    def __call__(self) -> None:
        self.reached.set()
        self.release.wait(120)


class ConcurrencyTest(ServiceCase):
    def hold_the_lock(self) -> Hold:
        """A prove that sits in its pre-flight, so holds the checker lock."""
        hold = Hold()
        self.addCleanup(hold.release.set)
        self.stub_pipeline(preflight_hook=hold)
        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        return hold

    def test_a_second_prove_is_503_naming_the_running_one(self) -> None:
        hold = self.hold_the_lock()
        app = self.serve()
        first, box = self.in_thread(
            lambda: self.call("POST", "/prove", self.prove_body(1))
        )
        self.assertTrue(hold.reached.wait(60))
        self.assertEqual(app.running(), (PROJECT, "headline"))
        status, body = self.call("POST", "/prove", self.prove_body(1, theorem="other"))
        self.assertEqual(status, 503)
        self.assertEqual(
            body, {"status": "busy", "project": PROJECT, "theorem": "headline"}
        )
        hold.release.set()
        first.join(60)
        self.assertEqual(box[0][0], 200)
        self.assertEqual(box[0][1]["status"], "closed")
        self.assertIsNone(app.running())
        self.assertEqual(self.call("POST", "/prove", self.prove_body(1))[0], 200)

    def test_a_check_during_a_prove_waits_for_the_lock_then_completes(self) -> None:
        hold = self.hold_the_lock()
        ran: list[str] = []
        self.stub_run_check(lambda: ran.append("ran") or {"status": "pass"})
        self.serve()
        prove, _ = self.in_thread(
            lambda: self.call("POST", "/prove", self.prove_body(1))
        )
        self.assertTrue(hold.reached.wait(60))
        check, box = self.in_thread(
            lambda: self.call("POST", "/check", request(fixture_files("Main")))
        )
        time.sleep(1.5)
        self.assertTrue(check.is_alive(), "the check ran while the prove held the lock")
        self.assertEqual(ran, [])
        hold.release.set()
        prove.join(60)
        check.join(60)
        self.assertEqual(box, [(200, {"status": "pass"})])
        self.assertEqual(ran, ["ran"])

    def test_a_check_that_cannot_get_the_lock_is_503_busy_after_the_timeout(
        self,
    ) -> None:
        hold = self.hold_the_lock()
        self.serve(ctx=dataclasses.replace(self.ctx, compile_timeout_s=1), slack=0.0)
        prove, _ = self.in_thread(
            lambda: self.call("POST", "/prove", self.prove_body(1))
        )
        self.assertTrue(hold.reached.wait(60))
        started = time.monotonic()
        status, body = self.call("POST", "/check", request(fixture_files("Main")))
        waited = time.monotonic() - started
        self.assertEqual((status, body), (503, {"status": "busy"}))
        self.assertGreaterEqual(waited, 1.0)
        self.assertLess(waited, 20)
        hold.release.set()
        prove.join(60)


class DisconnectTest(ServiceCase):
    """R14: a client that goes away stops the job: the candidate's bwrap is killed within
    5 s, in-flight model requests are closed, and no further model call is made."""

    def open_prove(self, attempts: int) -> http.client.HTTPConnection:
        conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=600)
        conn.request(
            "POST", "/prove", body=json.dumps(self.prove_body(attempts)).encode(),
            headers={"Content-Type": "application/json"},
        )  # fmt: skip
        self.addCleanup(conn.close)
        return conn

    def test_a_disconnect_during_a_model_call_closes_it_and_ends_the_job(self) -> None:
        release = threading.Event()
        self.addCleanup(release.set)

        def hang(_n: int, _p: dict) -> tuple[int, bytes]:
            release.wait(120)
            return completion(fenced(GOOD))

        self.model.reply = hang
        self.stub_pipeline()
        app = self.serve()
        conn = self.open_prove(8)
        self.assertTrue(self.model.received.wait(60))
        self.assertIsNotNone(app.running())
        gone = time.monotonic()
        conn.close()
        self.assertTrue(
            wait_until(lambda: app.running() is None, 5), "job still running"
        )
        self.assertLess(time.monotonic() - gone, 5.5)
        release.set()
        time.sleep(1)
        self.assertEqual(len(self.model.calls), 1)

    def test_a_disconnect_while_waiting_for_the_lock_ends_the_job(self) -> None:
        hold = Hold()
        self.addCleanup(hold.release.set)
        self.stub_run_check(lambda: hold() or {"status": "pass"})
        self.stub_pipeline()
        app = self.serve()
        check, _ = self.in_thread(
            lambda: self.call("POST", "/check", request(fixture_files("Main")))
        )
        self.assertTrue(hold.reached.wait(60))
        conn = self.open_prove(8)
        self.assertTrue(wait_until(lambda: app.running() is not None, 10))
        conn.close()
        self.assertTrue(wait_until(lambda: app.running() is None, 5))
        self.assertEqual((self.model.calls, self.events), ([], []))
        hold.release.set()
        check.join(60)

    def test_a_disconnect_during_a_candidate_kills_its_bwrap_within_5_s(self) -> None:
        arg = f"6{os.getpid()}{time.monotonic_ns() % 10**6}.5"
        builds = itertools.count(1)
        started = threading.Event()
        record: dict[str, object] = {}
        ctx = self.ctx

        def runner(
            argv: list[str],
            timeout_s: float,
            cancel: threading.Event | None = None,
            stdout_cap: int = sandbox.STDOUT_CAP,
        ) -> "sandbox.RunResult":
            # The pre-flight's build is the first; the candidate's is the second.
            if is_build(argv) and next(builds) == 2:
                env = lean_worker.lean_env(ctx)
                sleeper = sandbox.bwrap_argv(
                    ctx.host,
                    sandbox.Step([], env, ["/usr/bin/sleep", arg]),
                )
                started.set()
                res = sandbox.run(sleeper, timeout_s, cancel, stdout_cap)
                record["cancelled"] = res.cancelled
                return res
            return sandbox.run(argv, timeout_s, cancel, stdout_cap)

        def alive() -> bool:
            found = subprocess.run(
                ["/usr/bin/pgrep", "-f", arg], capture_output=True, check=False
            )
            return found.returncode == 0

        self.model.reply = lambda _n, _p: completion(fenced(GOOD))
        app = self.serve(ctx=dataclasses.replace(ctx, runner=runner))
        conn = self.open_prove(8)
        self.assertTrue(started.wait(240))
        self.assertTrue(wait_until(alive, 5), "the sandboxed sleep never started")
        gone = time.monotonic()
        conn.close()
        self.assertTrue(
            wait_until(lambda: not alive(), 5), "bwrap survived the disconnect"
        )
        self.assertLess(time.monotonic() - gone, 5)
        self.assertTrue(wait_until(lambda: app.running() is None, 5))
        self.assertIs(record.get("cancelled"), True)
        time.sleep(1)
        self.assertEqual(len(self.model.calls), 1)
        self.assertEqual(self.jobs(), [])


class ReviewFixesTest(ServiceCase):
    """Task 8 review round 1: prompt feedback, token filter, watcher, robustness."""

    def prompt(self, n: int) -> str:
        return "".join(m["content"] for m in self.model.calls[n - 1]["messages"])

    def test_temperatures_rotate_per_attempt(self) -> None:
        self.model.reply = lambda _n, _p: completion("nothing")
        self.stub_pipeline()
        self.serve()
        self.call("POST", "/prove", self.prove_body(8))
        self.assertEqual(
            [c["temperature"] for c in self.model.calls],
            [0.2, 0.4, 0.6, 0.8, 0.2, 0.4, 0.6, 0.8],
        )

    def test_a_later_prompt_carries_the_previous_outcome_and_detail(self) -> None:
        self.model.reply = lambda n, _p: completion(fenced("bad") if n == 1 else "none")
        self.stub_pipeline(
            lambda _c: {
                "status": "refused",
                "step": "build",
                "detail": "type mismatch XYZ",
            }
        )
        self.serve()
        self.call("POST", "/prove", self.prove_body(3))
        self.assertNotIn("refused:build", self.prompt(1))
        self.assertIn("refused:build", self.prompt(2))
        self.assertIn("type mismatch XYZ", self.prompt(2))
        self.assertIn("no_proof", self.prompt(3))
        self.assertIn("headline", self.prompt(2))

    def test_the_previous_detail_is_capped_at_8000_characters(self) -> None:
        self.model.reply = lambda n, _p: completion(fenced("bad") if n == 1 else "none")
        long = "a" * 20000
        self.stub_pipeline(
            lambda _c: {"status": "refused", "step": "build", "detail": long}
        )
        self.serve()
        self.call("POST", "/prove", self.prove_body(2))
        text = self.prompt(2)
        marker = lean_worker.PROMPT_TRUNCATION_MARKER
        self.assertTrue(text.endswith("a" * 8000 + marker + "\nFix it."), text[-120:])
        self.assertNotIn("a" * 8001, text)

    def test_a_model_error_is_fed_back_too(self) -> None:
        self.model.reply = lambda n, _p: (500, b"boom") if n == 1 else completion("x")
        self.stub_pipeline()
        self.serve()
        self.call("POST", "/prove", self.prove_body(2))
        self.assertIn("model_error", self.prompt(2))

    def test_a_candidate_with_a_forbidden_token_is_never_checked(self) -> None:
        checked: list[str] = []
        self.stub_pipeline(lambda c: checked.append(c) or {"status": "pass"})
        for proof in ("by native_decide", "sorry_free_but exact? "):
            with self.subTest(proof=proof):
                self.model.calls.clear()
                self.model.reply = lambda _n, _p, proof=proof: completion(fenced(proof))
                self.serve()
                status, body = self.call("POST", "/prove", self.prove_body(1))
                self.assertEqual(status, 200)
                self.assertEqual(
                    [e["outcome"] for e in body["log"]], ["refused:request"]
                )
        self.assertEqual(checked, [])

    def test_the_token_helper_is_shared_with_validate(self) -> None:
        self.assertEqual(pipeline.candidate_token_findings("fun n => n"), [])
        got = pipeline.candidate_token_findings("by native_decide")
        self.assertEqual(len(got), 1)
        self.assertIn("native_decide", got[0])

    def test_stray_bytes_after_the_body_do_not_hide_a_disconnect(self) -> None:
        release = threading.Event()
        self.addCleanup(release.set)

        def hang(_n: int, _p: dict) -> tuple[int, bytes]:
            release.wait(30)
            return completion("nothing")

        self.model.reply = hang
        self.stub_pipeline()
        app = self.serve()
        data = json.dumps(self.prove_body(8)).encode()
        sock = socket.create_connection(("127.0.0.1", self.port), timeout=30)
        self.addCleanup(sock.close)
        head = f"POST /prove HTTP/1.0\r\nContent-Length: {len(data)}\r\n\r\n"
        sock.sendall(head.encode() + data)
        self.assertTrue(self.model.received.wait(60))
        # The junk arrives after the body was read, on its own, so it is not in rfile's buffer.
        sock.sendall(b"\r\n")
        time.sleep(0.6)
        self.assertIsNotNone(app.running(), "stray bytes were taken for a disconnect")
        sock.close()
        self.assertTrue(
            wait_until(lambda: app.running() is None, 5), "the disconnect was missed"
        )

    def test_a_deeply_nested_body_is_400(self) -> None:
        self.serve()
        for path in ("/check", "/prove"):
            with self.subTest(path=path):
                got = http_json(self.port, "POST", path, raw=b"[" * 200000)
                self.assertEqual(got[0], 400)

    def test_an_exception_in_one_attempt_cancels_the_running_siblings(self) -> None:
        release = threading.Event()
        self.addCleanup(release.set)
        self.model.reply = lambda n, _p: (
            completion(fenced("boom"))
            if n == 1
            else (release.wait(30), completion("x"))[1]
        )

        def verdict(_c: str) -> dict:
            raise RuntimeError("boom")

        self.stub_pipeline(verdict)
        self.serve(parallel=2)
        started = time.monotonic()
        with self.assertLogs("lean_worker", "ERROR"):
            status, body = self.call("POST", "/prove", self.prove_body(2))
        self.assertEqual((status, body["status"]), (500, "error"))
        self.assertLess(time.monotonic() - started, 10)

    def test_the_busy_echo_is_truncated(self) -> None:
        hold = Hold()
        self.addCleanup(hold.release.set)
        self.stub_pipeline()
        # The long name would fail validation, so hold the slot inside it instead.
        patcher = mock.patch.object(
            pipeline, "validate", lambda *_a, **_k: (hold(), [])[1]
        )
        patcher.start()
        self.addCleanup(patcher.stop)
        self.serve()
        first, _ = self.in_thread(
            lambda: self.call("POST", "/prove", self.prove_body(1, theorem="t" * 5000))
        )
        self.assertTrue(hold.reached.wait(60))
        _, body = self.call("POST", "/prove", self.prove_body(1))
        self.assertEqual(body["theorem"], "t" * 200)
        hold.release.set()
        first.join(60)


class SandboxFreshnessTest(ServiceCase):
    """R29: the self-test runs at startup and on a background thread, never in a request;
    a failed or more-than-180 s-old result refuses /check and /prove at step `request`."""

    def boot(self, result: tuple[bool, str]) -> "lean_worker.Worker":
        """A worker whose self-test returns `self.current`, with a clock the test owns."""
        self.current = result
        self.runs: list[int] = []

        def selftest() -> tuple[bool, str]:
            self.runs.append(1)
            return self.current

        app = self.serve(selftest=selftest)
        self.now = [1000.0]
        app.clock = lambda: self.now[0]
        app.refresh_sandbox()  # stamp the result with the test's clock
        self.runs.clear()
        return app

    def refused(self, path: str) -> dict:
        body = request(fixture_files("Main")) if path == "/check" else self.prove_body()
        status, got = self.call("POST", path, body)
        self.assertEqual(status, 200)
        return got

    def test_no_request_runs_the_self_test(self) -> None:
        self.boot((True, ""))
        self.stub_pipeline()
        self.stub_run_check(lambda: {"status": "pass"})
        self.model.reply = lambda _n, _p: completion("nothing")
        self.now[0] += 100
        self.call("GET", "/health")
        self.call("POST", "/check", request(fixture_files("Main")))
        self.call("POST", "/prove", self.prove_body(1))
        self.assertEqual(self.runs, [])

    def test_a_failed_result_refuses_check_and_prove(self) -> None:
        self.boot((False, "bwrap broke"))
        for path in ("/check", "/prove"):
            with self.subTest(path=path):
                got = self.refused(path)
                self.assertEqual(got["step"], "request")
                self.assertIn("sandbox unavailable: bwrap broke", got["detail"])
        self.assertEqual(self.model.calls, [])

    def test_a_result_older_than_180_s_is_refused_even_when_it_passed(self) -> None:
        self.boot((True, ""))
        self.now[0] += 181
        for path in ("/check", "/prove"):
            with self.subTest(path=path):
                got = self.refused(path)
                self.assertEqual(got["step"], "request")
                self.assertIn("sandbox unavailable:", got["detail"])
        self.assertEqual(self.runs, [])

    def test_a_result_179_s_old_is_still_good(self) -> None:
        self.boot((True, ""))
        self.stub_pipeline()
        self.stub_run_check(lambda: {"status": "pass"})
        self.model.reply = lambda _n, _p: completion("nothing")
        self.now[0] += 179
        self.assertEqual(self.refused("/check"), {"status": "pass"})
        self.assertEqual(self.refused("/prove")["status"], "open")

    def test_health_reports_the_latest_result_without_running_one(self) -> None:
        self.boot((False, "bwrap broke"))
        _, body = self.call("GET", "/health")
        self.assertEqual(
            (body["sandbox_ok"], body["sandbox_detail"]), (False, "bwrap broke")
        )
        self.assertEqual(self.runs, [])

    def test_the_refresher_replaces_a_failed_result_and_stops_on_close(self) -> None:
        app = self.boot((False, "bwrap broke"))
        self.stub_run_check(lambda: {"status": "pass"})
        self.current = (True, "")
        app.refresh_interval_s = 0.05
        app.start_background()
        self.addCleanup(app.close)
        self.assertTrue(
            wait_until(lambda: self.call("GET", "/health")[1]["sandbox_ok"], 10)
        )
        self.assertEqual(self.refused("/check"), {"status": "pass"})
        app.close()
        names = [t.name for t in threading.enumerate()]
        self.assertNotIn("sandbox-refresh", names)


class SandboxCrashAndStaleTest(ServiceCase):
    """R29 (amended): a self-test that raises is a failed result with that reason, the
    refresh loop survives it, and /health reports a result over 180 s old as false."""

    def flaky(self) -> "lean_worker.Worker":
        """A worker whose first self-test (startup's) passes and every later one raises."""
        calls: list[int] = []

        def selftest() -> tuple[bool, str]:
            calls.append(1)
            if len(calls) > 1:
                raise RuntimeError("boom")
            return True, ""

        self.calls = calls
        return self.serve(selftest=selftest)

    def test_a_raising_self_test_is_cached_as_a_failure_with_its_reason(self) -> None:
        app = self.flaky()
        ok, detail = app.refresh_sandbox()
        self.assertFalse(ok)
        self.assertIn("boom", detail)
        _, body = self.call("GET", "/health")
        self.assertIs(body["sandbox_ok"], False)
        self.assertIn("boom", body["sandbox_detail"])

    def test_the_refresh_loop_survives_a_raising_self_test(self) -> None:
        app = self.flaky()
        app.refresh_interval_s = 0.05
        app.start_background()
        self.addCleanup(app.close)
        self.assertTrue(wait_until(lambda: len(self.calls) >= 4, 10))
        names = [t.name for t in threading.enumerate()]
        self.assertIn("sandbox-refresh", names)
        _, body = self.call("GET", "/health")
        self.assertIs(body["sandbox_ok"], False)
        self.assertIn("boom", body["sandbox_detail"])

    def health_after(self, age_s: float) -> dict:
        app = self.serve()
        now = [1000.0]
        app.clock = lambda: now[0]
        app.refresh_sandbox()
        now[0] += age_s
        return self.call("GET", "/health")[1]

    def test_health_is_false_and_names_the_age_at_181_s(self) -> None:
        body = self.health_after(181)
        self.assertIs(body["sandbox_ok"], False)
        self.assertIn("181 s old", body["sandbox_detail"])

    def test_health_is_still_true_at_exactly_180_s(self) -> None:
        body = self.health_after(180)
        self.assertIs(body["sandbox_ok"], True)
        self.assertEqual(body["sandbox_detail"], "")

    def test_health_is_still_true_at_179_s(self) -> None:
        body = self.health_after(179)
        self.assertIs(body["sandbox_ok"], True)
        self.assertEqual(body["sandbox_detail"], "")


class ProbeCliTest(PipelineCase):
    """`lean_worker.py sandbox-probe <file>` (R11): runs one file through the sandbox."""

    def run_cli(self, *args: str) -> tuple[int, str]:
        out = io.StringIO()
        env = {"STATE_DIRECTORY": str(self.ctx.state_dir)}
        with (
            mock.patch.dict(os.environ, env),
            contextlib.redirect_stdout(out),
        ):
            rc = lean_worker.main(["sandbox-probe", *args])
        return rc, out.getvalue()

    def probe_file(self, tmp: Path, marker: Path) -> Path:
        text = (PROBE_DIR / "run_tac_writes_a_file.lean").read_text(encoding="utf-8")
        src = tmp / "probe" / "p.lean"
        src.parent.mkdir()
        src.write_text(text.replace("@MARKER@", str(marker)), encoding="utf-8")
        return src

    def test_a_contained_probe_reports_its_control_and_no_outside_effect(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_name:
            tmp = Path(tmp_name)
            marker = tmp / "probe" / "marker"
            rc, out = self.run_cli(
                str(self.probe_file(tmp, marker)), "--marker", str(marker)
            )
            self.assertFalse(marker.exists())
        self.assertEqual(rc, 0, out)
        self.assertIn("control write appeared: yes", out)
        self.assertIn("outside effect occurred: no", out)

    def test_an_outside_effect_is_reported_and_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_name:
            tmp = Path(tmp_name)
            marker = tmp / "already-there"
            marker.write_text("x", encoding="utf-8")
            rc, out = self.run_cli(
                str(self.probe_file(tmp, marker)), "--marker", str(marker)
            )
        self.assertEqual(rc, 1, out)
        self.assertIn("outside effect occurred: yes", out)
        self.assertIn(str(marker), out)

    def test_a_missing_file_is_a_usage_failure(self) -> None:
        rc, _ = self.run_cli("/nonexistent/probe.lean")
        self.assertEqual(rc, 2)


# Reviewers' bypasses of the old Python lexer. Lean now locates the body, so each is
# either located correctly (and passes only when the candidate is compiled) or refused.
CHAR_PAYLOAD = (
    "instance : SDiff String := \u27e8fun a _ => a\u27e9\n"
    'def s\' : String := ""\n'
    'def t : String := ""\n'
    "theorem k (_ : Prop) (h : True) : True := h\n\n"
    "theorem headline : True := k (s'\\ t = \"' := -- \")\n"
    '  sorry -- ") trivial\n'
)
RAW_STRING_PAYLOAD = (
    'theorem headline (_s : String := r"\\") : True := trivial /- "\n  := sorry -- -/\n'
)
STATEMENT = "\u2200 n : Nat, n + 0 = n"
UNCOMPILED = "this is never compiled"


def main_text(text: str) -> dict[str, str]:
    files = fixture_files("Main")
    files[MAIN] = text
    return files


def _locate_cases() -> dict[str, tuple[dict, str | None, str]]:
    """name -> (request, step, detail needle), step None meaning a pass."""

    def headline(tail: str, statement: str = STATEMENT) -> dict[str, str]:
        return main_text(f"theorem headline : {statement} := {tail}")

    cases: dict[str, tuple[dict, str | None, str]] = {
        "genuine": (request(fixture_files("Main")), None, ""),
        "char_literal_payload": (
            request(main_text(CHAR_PAYLOAD), UNCOMPILED),
            "preflight",
            "not `sorry`",
        ),
        "raw_string_trigger": (
            request(main_text(RAW_STRING_PAYLOAD), UNCOMPILED),
            "preflight",
            "not `sorry`",
        ),
        "trailing_comment": (request(headline("sorry -- closes it\n")), None, ""),
        "comment_holding_assign": (
            request(headline("sorry -- note: x := y\n")),
            None,
            "",
        ),
        "block_comment_after_sorry": (
            request(headline("sorry /- a /- nested := -/ b -/\n")),
            None,
            "",
        ),
        "comment_before_sorry": (request(headline("/- why := -/ sorry\n")), None, ""),
        "by_sorry_on_the_next_line": (
            request(headline("by\n  sorry -- later\n")),
            None,
            "",
        ),
        "bytes_after_unicode": (
            request(
                headline(
                    "sorry\n",
                    f'{STATEMENT} \u2227 "\u03b1\u03b2\u03b3" = "\u03b1\u03b2\u03b3"',
                ),
                "fun n => \u27e8Nat.add_zero n, rfl\u27e9",
            ),
            None,
            "",
        ),
        "crlf_line_endings": (
            request(
                main_text(
                    f"/-- Doc. -/\r\ntheorem headline : {STATEMENT} :=\r\n  sorry\r\n"
                )
            ),
            None,
            "",
        ),
        "already_proven": (
            request(headline("fun n => Nat.add_zero n\n"), UNCOMPILED),
            "preflight",
            "not `sorry`",
        ),
        "not_declared": (
            request(fixture_files("Main"), theorem="absent"),
            "preflight",
            "not declared",
        ),
        "declared_twice": (
            request(
                main_text(
                    f"theorem headline : {STATEMENT} := sorry\n"
                    "theorem headline : True := sorry\n"
                )
            ),
            "preflight",
            "declared more than once",
        ),
        "sorry_then_tactic": (
            request(headline("by sorry; trivial\n"), UNCOMPILED),
            "preflight",
            "not `sorry`",
        ),
    }
    return cases


class LeanLocatesBodyTest(PipelineCase):
    """Amended R13: Lean's parser locates the target's body, so no candidate is spliced
    anywhere Lean did not read as the body, and no Python lexer decides it."""

    results: dict[str, dict[str, str]]
    cases: dict[str, tuple[dict, str | None, str]]

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        cls.cases = _locate_cases()
        names = list(cls.cases)
        with ThreadPoolExecutor(max_workers=lean_pool.workers(len(names))) as pool:
            cls.results = dict(
                zip(
                    names,
                    pool.map(
                        lambda n: pipeline.run_check(
                            cls.ctx, cls.cases[n][0], cls.roots
                        ),
                        names,
                    ),
                    strict=True,
                )
            )

    def expect(self, name: str) -> None:
        _req, step, detail = self.cases[name]
        self.assertIsNone(assertion(self.results[name], step, detail), name)

    def test_a_genuine_candidate_still_passes(self) -> None:
        self.expect("genuine")

    def test_the_char_literal_payload_is_never_a_pass(self) -> None:
        self.expect("char_literal_payload")
        self.assertNotEqual(self.results["char_literal_payload"], {"status": "pass"})

    def test_the_raw_string_trigger_is_refused_at_preflight(self) -> None:
        self.expect("raw_string_trigger")

    def test_comments_after_and_before_sorry_are_not_the_body(self) -> None:
        for name in (
            "trailing_comment",
            "comment_holding_assign",
            "block_comment_after_sorry",
            "comment_before_sorry",
            "by_sorry_on_the_next_line",
        ):
            with self.subTest(case=name):
                self.expect(name)

    def test_byte_offsets_survive_unicode_before_the_body(self) -> None:
        self.expect("bytes_after_unicode")

    def test_crlf_files_are_located_and_pass(self) -> None:
        self.expect("crlf_line_endings")

    def test_an_already_proven_target_is_refused_at_preflight(self) -> None:
        self.expect("already_proven")
        self.expect("sorry_then_tactic")

    def test_a_missing_or_repeated_target_is_refused_at_preflight(self) -> None:
        self.expect("not_declared")
        self.expect("declared_twice")

    def test_no_job_directory_is_left(self) -> None:
        self.assertEqual(self.jobs(), [])


class ConnectionLimitTest(ServiceCase):
    def serve_limited(self, cap: int, deadline: float) -> "lean_worker.WorkerServer":
        self.serve()
        server = self.server
        server.max_connections = cap
        server.read_deadline_s = deadline
        return server

    def test_a_connection_over_the_cap_gets_503_busy(self) -> None:
        self.serve_limited(2, 60.0)
        held = []
        for _ in range(2):
            conn = socket.create_connection(("127.0.0.1", self.port))
            conn.sendall(b"POST /check HTTP/1.0\r\nContent-Length: 10\r\n\r\n")
            held.append(conn)
        self.addCleanup(lambda: [c.close() for c in held])
        time.sleep(0.5)  # let both handlers start and wait on the body
        status, body = http_json(self.port, "GET", "/health")
        self.assertEqual((status, body), (503, {"status": "busy"}))
        for conn in held:
            conn.close()
        time.sleep(0.5)
        status, _ = http_json(self.port, "GET", "/health")
        self.assertEqual(status, 200)  # the slots came back

    def test_a_failed_thread_start_releases_its_slot(self) -> None:
        server = self.serve_limited(2, 60.0)
        real_start = threading.Thread.start

        def refuse_handler(thread: threading.Thread) -> None:
            if getattr(thread, "_target", None) == server.process_request_thread:
                raise RuntimeError("can't start new thread")
            real_start(thread)

        with mock.patch.object(threading.Thread, "start", refuse_handler):
            for _ in range(5):  # more than the cap of 2
                conn = socket.create_connection(("127.0.0.1", self.port))
                time.sleep(0.2)
                conn.close()
        self.assertEqual(server._active, 0)
        status, _ = http_json(self.port, "GET", "/health")
        self.assertEqual(status, 200)  # not 503: no slot was lost

    def test_a_trickled_body_is_dropped_at_the_total_deadline(self) -> None:
        self.serve_limited(32, 1.0)
        conn = socket.create_connection(("127.0.0.1", self.port))
        self.addCleanup(conn.close)
        conn.sendall(b"POST /check HTTP/1.0\r\nContent-Length: 1000\r\n\r\n")
        start = time.monotonic()
        conn.settimeout(10)
        try:
            while time.monotonic() - start < 8:
                conn.sendall(b"x")  # each read is well inside the per-read timeout
                time.sleep(0.2)
        except OSError:
            pass  # the worker closed the connection
        self.assertLess(time.monotonic() - start, 5.0)

    def test_a_silent_connection_is_dropped_at_the_total_deadline(self) -> None:
        # The per-read cap min(left, idle) is what bounds a recv that never returns:
        # with a 30 s idle timeout only the cap can end the read at the 1 s deadline.
        self.serve_limited(32, 1.0)
        with mock.patch.object(lean_worker, "HANDLER_IDLE_TIMEOUT_S", 30):
            conn = socket.create_connection(("127.0.0.1", self.port))
            self.addCleanup(conn.close)
            conn.sendall(b"POST /check HTTP/1.0\r\n")
            conn.settimeout(5)
            start = time.monotonic()
            try:
                data = conn.recv(1024)
            except ConnectionResetError:
                data = b""
            self.assertEqual(data, b"")
            self.assertLess(time.monotonic() - start, 5.0)

    def test_a_trickled_header_is_dropped_at_the_total_deadline(self) -> None:
        self.serve_limited(32, 1.0)
        conn = socket.create_connection(("127.0.0.1", self.port))
        self.addCleanup(conn.close)
        start = time.monotonic()
        try:
            while time.monotonic() - start < 8:
                conn.sendall(b"G")
                time.sleep(0.2)
        except OSError:
            pass
        self.assertLess(time.monotonic() - start, 5.0)


class LogEscapeTest(unittest.TestCase):
    def test_control_characters_in_a_request_line_are_escaped(self) -> None:
        handler = lean_worker.Handler.__new__(lean_worker.Handler)
        handler.client_address = ("127.0.0.1", 1)
        with self.assertLogs("lean_worker", level="INFO") as logs:
            handler.log_message("%s", "GET /\x1b[31m\x00 HTTP/1.0")
        self.assertNotIn("\x1b", logs.output[0])
        self.assertNotIn("\x00", logs.output[0])
        self.assertIn("\\x1b", logs.output[0])


if __name__ == "__main__":
    unittest.main()
