"""Tests of the Lean worker: request validation, the check pipeline and the job directory.

Split from the former tests/test_worker.py (shared fixtures: worker_support.py)."""

import dataclasses
import io
import json
import os
import shutil
import socket
import subprocess
import tarfile
import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest import mock

import lean_pool
from worker_support import (
    FIXTURE,
    GIT_VARS,
    GOOD,
    LIB,
    MAIN,
    PROBE_DIR,
    REPO_ROOT,
    PipelineCase,
    assertion,
    fixture_files,
    lean_worker,
    pipeline,
    request,
    sandbox,
    sibling,
)

ROOTS = frozenset({"Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop"})


def with_main(extra_imports: list[str], files: dict[str, str]) -> dict[str, str]:
    """`files` with Main importing the given `WorkerProbes.<name>` modules."""
    out = dict(files)
    header = "".join(f"import {LIB}.{n}\n" for n in extra_imports)
    out[MAIN] = header + "\n" + (FIXTURE / MAIN).read_text(encoding="utf-8")
    return out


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


class RequestRefusalTest(PipelineCase):
    """Refusals at step `request` through the whole entry point, before Lean runs."""

    def refused_at_request(
        self,
        req: dict,
        detail: str,
        roots: frozenset[str] | None = None,
        **kw: object,
    ) -> None:
        roots = self.roots if roots is None else roots
        got = pipeline.run_check(self.ctx, req, roots, **kw)  # type: ignore[arg-type]
        self.assertIsNone(assertion(got, "request", detail))
        self.assertEqual(self.jobs(), [])

    def test_mathlib_and_batteries_are_refused(self) -> None:
        # Mathlib is a reserved name; Batteries is refused as a module root on the
        # worker's LEAN_PATH. The path is built here rather than read from this
        # checkout's .lake/packages, which CI's Python shards never fetch.
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "Batteries").mkdir()
            roots = self.roots | pipeline.lean_path_roots(tmp)
            for name in ("mathlib", "batteries"):
                with self.subTest(project=name):
                    lib = name.capitalize()
                    files = {
                        "forbidden.json": '{"forbidden": {}}',
                        f"{lib}/Main.lean": "theorem headline : True := sorry\n",
                    }
                    self.refused_at_request(
                        request(files, module=f"{lib}.Main", project=name), "", roots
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
