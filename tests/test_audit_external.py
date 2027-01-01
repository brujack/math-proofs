"""Tests of scripts/audit_external.py, Task 1: reviewed inputs and config loading (R22, R24).

The script is imported by path. No Lean, bwrap or network is involved.
"""

import ast
import contextlib
import copy
import dataclasses
import datetime
import hashlib
import importlib.util
import io
import itertools
import json
import os
import re
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
import types
import unittest
import urllib.parse
from collections.abc import Callable, Iterator, Sequence
from pathlib import Path, PurePosixPath
from typing import Any, ClassVar, cast
from unittest import mock

import tomllib

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = REPO_ROOT / "scripts"
SCRIPT = SCRIPTS / "audit_external.py"
AUDIT_JSON = REPO_ROOT / "audits" / "beal-385" / "audit.json"
TOOLS_JSON = REPO_ROOT / "audits" / "tools.json"

sys.path.insert(0, str(SCRIPTS))  # audit_external imports its sibling audit_sources
spec = importlib.util.spec_from_file_location("audit_external", SCRIPT)
assert spec is not None and spec.loader is not None
audit_external = importlib.util.module_from_spec(spec)
sys.modules["audit_external"] = audit_external
spec.loader.exec_module(audit_external)

spec = importlib.util.spec_from_file_location(
    "render_audit_site", SCRIPTS / "render_audit_site.py"
)
assert spec is not None and spec.loader is not None
render_audit_site = importlib.util.module_from_spec(spec)
sys.modules["render_audit_site"] = render_audit_site
spec.loader.exec_module(render_audit_site)

audit_jobs = sys.modules["audit_jobs"]
REAL_AWAY_INPUTS = audit_external._away_inputs
audit_toolchain = sys.modules["audit_toolchain"]

BEAL_INPUTS = {
    "scripts/audit_external.py",
    "scripts/audit_sources.py",
    "scripts/audit_toolchain.py",
    "scripts/audit_mathlib.py",
    "scripts/audit_jobs.py",
    "scripts/ExportCheck.lean",
    "audits/beal-385/audit.json",
    "audits/beal-385/Sanity.lean",
    "audits/beal-385/Beal.targets.txt",
    "audits/beal-385/FermatLastTheorem.targets.txt",
    "audits/tools.json",
    "audits/patches/lean4lean-dupskip.patch",
    "audits/patches/lean4-readdir-sorted.patch",
}

H1 = "a" * 64
H2 = "b" * 64
PLACEHOLDER = "<64 hex>"


def comparator(name: str = "Beal") -> dict[str, Any]:
    return {
        "name": name,
        "config": f"ComparatorChallenges/{name}.json",
        "config_sha256": H1,
        "challenge": f"ComparatorChallenges/{name}.lean",
        "challenge_sha256": H2,
        "challenge_module": f"ComparatorChallenges.{name}",
        "solution_module": "OAI.A.B",
        "theorem_names": ["A.thm"],
        "targets": f"audits/x/{name}.targets.txt",
        "reference_challenge_export_sha256": H1,
        "reference_solution_export_sha256": H2,
    }


def full_config() -> dict[str, Any]:
    return {
        "family": "x-1",
        "repo": "https://example.com/r.git",
        "sha": "d" * 40,
        "subdir": "lean",
        "module_prefix": "OAI",
        "toolchain": "leanprover/lean4:v4.34.1",
        "mathlib_rev": "e" * 40,
        "mathlib_packages": 9,
        "lean_options": {"autoImplicit": False},
        "closure_roots": ["OAI.A.B"],
        "expected_modules": 5,
        "comparators": [comparator()],
        "sanity": "audits/x/Sanity.lean",
        "sanity_theorems": [],
    }


def source_entry(**over: Any) -> dict[str, Any]:
    base: dict[str, Any] = {
        "repo": "https://github.com/o/n",
        "commit": "a" * 40,
        "path": "A/B.lean",
        "sha256": "b" * 64,
        "definitions": ["def x : Prop :="],
        "comparator": "Beal",
    }
    base.update(over)
    return base


class ConfigCase(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.dir = Path(self._tmp.name) / "x-1"
        self.dir.mkdir()

    def write(self, data: Any, name: str = "audit.json") -> Path:
        path = self.dir / name
        path.write_text(json.dumps(data), encoding="utf-8")
        return path

    def load(self, data: Any, *, partial: bool = False) -> Any:
        return audit_external.load_config(self.write(data), partial=partial)


class FullConfigTests(ConfigCase):
    def test_full_config_loads(self) -> None:
        cfg = self.load(full_config())
        self.assertEqual(cfg.family, "x-1")
        self.assertEqual(cfg.closure_roots, ("OAI.A.B",))
        self.assertEqual(cfg.expected_modules, 5)
        self.assertEqual(cfg.expected_dupskips, ())
        self.assertEqual(cfg.comparators[0].theorem_names, ("A.thm",))
        self.assertEqual(cfg.comparators[0].config_sha256, H1)

    def test_manifest_is_absent_by_default(self) -> None:
        self.assertIsNone(self.load(full_config()).manifest)

    def test_manifest_path_loads(self) -> None:
        data = full_config()
        data["manifest"] = "lake-manifest.json"
        self.assertEqual(self.load(data).manifest, "lake-manifest.json")
        data["manifest"] = "euclid/lake-manifest.json"
        self.assertEqual(self.load(data).manifest, "euclid/lake-manifest.json")

    def test_bad_manifest_paths_are_refused(self) -> None:
        for bad in (
            "foo.json",
            "../lake-manifest.json",
            "/abs/lake-manifest.json",
            "x/../lake-manifest.json",
            "x/lake-manifest.jsonl",
            "xlake-manifest.json",
            7,
        ):
            data = full_config()
            data["manifest"] = bad
            with (
                self.subTest(bad=bad),
                self.assertRaisesRegex(audit_external.ConfigError, "manifest"),
            ):
                self.load(data)

    def test_no_statement_sources_by_default(self) -> None:
        self.assertEqual(self.load(full_config()).statement_sources, ())

    def test_statement_sources_load_as_a_tuple(self) -> None:
        data = full_config()
        data["statement_sources"] = [
            source_entry(comparator=data["comparators"][0]["name"])
        ]
        cfg = self.load(data)
        self.assertEqual(len(cfg.statement_sources), 1)
        self.assertEqual(cfg.statement_sources[0].path, "A/B.lean")
        self.assertEqual(cfg.statement_sources[0].commit, "a" * 40)

    def test_a_bad_statement_source_is_a_config_error(self) -> None:
        data = full_config()
        data["statement_sources"] = [source_entry(repo="https://example.com/x")]
        with self.assertRaises(audit_external.ConfigError):
            self.load(data)

    def test_expected_dupskips_loads_as_tuple(self) -> None:
        data = full_config()
        data["expected_dupskips"] = ["A.b", "A.c"]
        self.assertEqual(self.load(data).expected_dupskips, ("A.b", "A.c"))

    def test_each_required_top_level_key_is_enforced(self) -> None:
        for key in full_config():
            with self.subTest(key=key):
                data = full_config()
                del data[key]
                with self.assertRaises(audit_external.ConfigError) as ctx:
                    self.load(data)
                self.assertIn(f"missing key {key}", str(ctx.exception))

    def test_each_required_comparator_key_is_enforced(self) -> None:
        for key in comparator():
            if key.startswith("reference_"):
                continue
            with self.subTest(key=key):
                data = full_config()
                del data["comparators"][0][key]
                with self.assertRaises(audit_external.ConfigError) as ctx:
                    self.load(data)
                self.assertIn(f"missing key {key}", str(ctx.exception))

    def test_reference_hashes_are_optional(self) -> None:
        data = full_config()
        for key in (
            "reference_challenge_export_sha256",
            "reference_solution_export_sha256",
        ):
            del data["comparators"][0][key]
        cmp = self.load(data).comparators[0]
        self.assertIsNone(cmp.reference_challenge_export_sha256)
        self.assertIsNone(cmp.reference_solution_export_sha256)

    def test_placeholder_hash_refused(self) -> None:
        data = full_config()
        data["comparators"][0]["config_sha256"] = PLACEHOLDER
        with self.assertRaises(audit_external.ConfigError) as ctx:
            self.load(data)
        self.assertIn("placeholder", str(ctx.exception))

    def test_non_hex_hash_refused(self) -> None:
        for bad in ("g" * 64, "a" * 63, "A" * 64, "a" * 65, 7):
            with self.subTest(bad=bad):
                data = full_config()
                data["comparators"][0]["challenge_sha256"] = bad
                with self.assertRaises(audit_external.ConfigError):
                    self.load(data)

    def test_bad_sha_refused(self) -> None:
        for bad in ("d" * 39, "d" * 41, "z" * 40):
            with self.subTest(bad=bad):
                data = full_config()
                data["sha"] = bad
                with self.assertRaises(audit_external.ConfigError):
                    self.load(data)

    def test_bad_module_prefix_refused(self) -> None:
        for bad in ("", "1OAI", "OA.I", "OAI ", "O-AI", 3):
            with self.subTest(bad=bad):
                data = full_config()
                data["module_prefix"] = bad
                with self.assertRaises(audit_external.ConfigError):
                    self.load(data)

    def test_closure_root_outside_prefix_refused(self) -> None:
        for bad in ("Other.A", "OAIX.A", "OAI."):
            with self.subTest(bad=bad):
                data = full_config()
                data["closure_roots"] = [bad]
                with self.assertRaises(audit_external.ConfigError):
                    self.load(data)

    def test_empty_closure_roots_and_comparators_refused(self) -> None:
        for key in ("closure_roots", "comparators"):
            with self.subTest(key=key):
                data = full_config()
                data[key] = []
                with self.assertRaises(audit_external.ConfigError):
                    self.load(data)

    def test_wrong_types_refused(self) -> None:
        cases = {
            "mathlib_packages": "9",
            "expected_modules": True,
            "lean_options": [],
            "sanity_theorems": "x",
            "family": 1,
        }
        for key, bad in cases.items():
            with self.subTest(key=key):
                data = full_config()
                data[key] = bad
                with self.assertRaises(audit_external.ConfigError):
                    self.load(data)

    def test_non_object_root_refused(self) -> None:
        with self.assertRaises(audit_external.ConfigError):
            self.load([1, 2])

    def test_unreadable_and_invalid_json_refused(self) -> None:
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_config(self.dir / "missing.json")
        bad = self.dir / "bad.json"
        bad.write_text("{not json", encoding="utf-8")
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_config(bad)

    def test_config_is_frozen(self) -> None:
        cfg = self.load(full_config())
        field = "family"
        with self.assertRaises(dataclasses.FrozenInstanceError):
            setattr(cfg, field, "y")


def reject(case: ConfigCase, data: Any, *, partial: bool = False) -> str:
    with case.assertRaises(audit_external.ConfigError) as ctx:
        case.load(data, partial=partial)
    return str(ctx.exception)


class HardeningTests(ConfigCase):
    def mutate(self, mutator: Any, *, partial: bool = False) -> str:
        data = full_config()
        mutator(data)
        return reject(self, data, partial=partial)

    def test_relative_path_refusals(self) -> None:
        bad_paths = [
            "/abs/x",
            "a/../b",
            "..",
            "a/./b",
            "./a",
            "a//b",
            "a/",
            "",
            "a\\b",
            "a\x00b",
            "a\nb",
            "a\tb",
            "caf\u00e9",
            "a\x7fb",
            3,
        ]
        slots = {
            "subdir": lambda d, v: d.__setitem__("subdir", v),
            "sanity": lambda d, v: d.__setitem__("sanity", v),
            "config": lambda d, v: d["comparators"][0].__setitem__("config", v),
            "challenge": lambda d, v: d["comparators"][0].__setitem__("challenge", v),
            "targets": lambda d, v: d["comparators"][0].__setitem__("targets", v),
        }
        for slot, setter in slots.items():
            for bad in bad_paths:
                for partial in (False, True):
                    with self.subTest(slot=slot, bad=bad, partial=partial):
                        data = full_config()
                        setter(data, bad)
                        reject(self, data, partial=partial)

    def test_family_must_be_slug_matching_directory(self) -> None:
        for bad in ("X-1", "-x", "x_1", "x 1", "other", ""):
            for partial in (False, True):
                with self.subTest(bad=bad, partial=partial):
                    data = full_config()
                    data["family"] = bad
                    reject(self, data, partial=partial)

    def test_family_slug_matching_other_directory_refused(self) -> None:
        other = self.dir.parent / "y-2"
        other.mkdir()
        path = other / "audit.json"
        path.write_text(json.dumps(full_config()), encoding="utf-8")
        with self.assertRaises(audit_external.ConfigError) as ctx:
            audit_external.load_config(path)
        self.assertIn("y-2/audit.json", str(ctx.exception))

    def test_mathlib_rev_must_be_hex40(self) -> None:
        for bad in ("e" * 39, "E" * 40, "g" * 40, 5):
            with self.subTest(bad=bad):
                data = full_config()
                data["mathlib_rev"] = bad
                reject(self, data)

    def test_toolchain_format(self) -> None:
        for bad in (
            "lean4:v4.34.1",
            "leanprover/lean4:4.34.1",
            "leanprover/lean4:v4.34",
            "leanprover/lean4:v4.34.1 ",
            "leanprover/lean4:nightly",
        ):
            with self.subTest(bad=bad):
                data = full_config()
                data["toolchain"] = bad
                reject(self, data)
        data = full_config()
        data["toolchain"] = "leanprover/lean4:v4.36.0-rc2"
        self.assertEqual(self.load(data).toolchain, "leanprover/lean4:v4.36.0-rc2")

    def test_lean_options_validation(self) -> None:
        bad_options: list[Any] = [
            {"": True},
            {"1x": True},
            {"a..b": True},
            {"a b": True},
            {"a": 1.5},
            {"a": None},
            {"a": [1]},
            {"a": "x\ny"},
            {"a": "x\x00"},
        ]
        for bad in bad_options:
            with self.subTest(bad=bad):
                data = full_config()
                data["lean_options"] = bad
                reject(self, data)
        data = full_config()
        data["lean_options"] = {"b.c": 3, "a": "s", "z": False}
        cfg = self.load(data)
        self.assertEqual(cfg.lean_options, (("a", "s"), ("b.c", 3), ("z", False)))

    def test_config_is_hashable(self) -> None:
        self.assertIsInstance(hash(self.load(full_config())), int)

    def test_unknown_keys_refused_at_each_level(self) -> None:
        data = full_config()
        data["expected_modulez"] = 1
        self.assertIn("unknown key expected_modulez", reject(self, data))
        data = full_config()
        data["comparators"][0]["theorem_name"] = ["x"]
        message = reject(self, data)
        self.assertIn("comparators[0]", message)
        self.assertIn("unknown key theorem_name", message)
        data = full_config()
        data["extra"] = 1
        self.assertIn("unknown key extra", reject(self, data, partial=True))

    def test_optional_keys_are_known(self) -> None:
        data = full_config()
        data["expected_dupskips"] = ["a"]
        self.assertEqual(self.load(data).expected_dupskips, ("a",))

    def test_duplicate_json_keys_refused(self) -> None:
        path = self.dir / "dup.json"
        path.write_text('{"family": "x-1", "family": "x-1"}', encoding="utf-8")
        with self.assertRaises(audit_external.ConfigError) as ctx:
            audit_external.load_config(path)
        self.assertIn("duplicate key family", str(ctx.exception))
        tools = self.dir / "tools.json"
        tools.write_text('{"a": {}, "a": {}}', encoding="utf-8")
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_tools(tools, "a")

    def test_comparator_names(self) -> None:
        data = full_config()
        data["comparators"].append(comparator())
        self.assertIn("duplicate comparator", reject(self, data))
        for bad in ("a.b", "1x", "a b", ""):
            with self.subTest(bad=bad):
                data = full_config()
                data["comparators"][0]["name"] = bad
                reject(self, data)
        data = full_config()
        data["comparators"].append(comparator("Other"))
        self.assertEqual(len(self.load(data).comparators), 2)

    def test_full_mode_lean_names(self) -> None:
        for key in ("challenge_module", "solution_module"):
            for bad in ("", "A..B", "A.1x", "A b", ".A"):
                with self.subTest(key=key, bad=bad):
                    data = full_config()
                    data["comparators"][0][key] = bad
                    reject(self, data)
        for bad in ([], ["a..b"], ["1x"], [""], [1], "a"):
            with self.subTest(theorem_names=bad):
                data = full_config()
                data["comparators"][0]["theorem_names"] = bad
                reject(self, data)

    def test_solution_module_must_be_under_prefix(self) -> None:
        for bad in ("Other.A.B", "OAIX.A", "OAI."):
            with self.subTest(bad=bad):
                data = full_config()
                data["comparators"][0]["solution_module"] = bad
                reject(self, data)

    def test_duplicate_challenge_module_is_refused(self) -> None:
        data = full_config()
        other = comparator("Other")
        other["challenge_module"] = data["comparators"][0]["challenge_module"]
        data["comparators"].append(other)
        self.assertIn("ComparatorChallenges.Beal", reject(self, data))

    def test_dependency_namespace_challenge_module_is_refused(self) -> None:
        for head in (
            "Mathlib",
            "Init",
            "Lean",
            "Std",
            "Lake",
            "Archive",
            "Counterexamples",
            "Batteries",
            "Aesop",
            "Qq",
            "ProofWidgets",
            "Plausible",
            "ImportGraph",
            "LeanSearchClient",
            "Cli",
        ):
            with self.subTest(head=head):
                data = full_config()
                data["comparators"][0]["challenge_module"] = f"{head}.Foo"
                self.assertIn(head, reject(self, data))
        data = full_config()
        data["comparators"][0]["challenge_module"] = "Mathlibish.Foo"
        self.load(data)

    def test_config_path_collisions_are_refused(self) -> None:
        for bad in (
            "lakefile.toml",
            "lean-toolchain",
            "lake-manifest.json",
            "Sanity.lean",
            "ComparatorChallenges/Beal.lean",
        ):
            with self.subTest(bad=bad):
                data = full_config()
                data["comparators"][0]["config"] = bad
                self.assertIn(bad, reject(self, data))

    def test_another_comparators_challenge_path_is_refused_as_config(self) -> None:
        data = full_config()
        other = comparator("Other")
        other["config"] = "ComparatorChallenges/Beal.lean"
        data["comparators"].append(other)
        self.assertIn("ComparatorChallenges/Beal.lean", reject(self, data))

    def test_shared_config_path_is_refused(self) -> None:
        data = full_config()
        other = comparator("Other")
        other["config"] = data["comparators"][0]["config"]
        data["comparators"].append(other)
        self.assertIn(other["config"], reject(self, data))

    def test_root_module_project_loads(self) -> None:
        data = full_config()
        data["module_prefix"] = "X"
        data["closure_roots"] = ["X"]
        data["comparators"][0]["solution_module"] = "X"
        cfg = self.load(data)
        self.assertEqual(cfg.closure_roots, ("X",))
        self.assertEqual(cfg.comparators[0].solution_module, "X")

    def test_challenge_module_colliding_with_a_tool_file_is_refused(self) -> None:
        for bad in ("Sanity", "lakefile", "AuditAxioms"):
            with self.subTest(bad=bad):
                data = full_config()
                data["comparators"][0]["challenge_module"] = bad
                self.assertIn(bad, reject(self, data))

    def test_repo_must_be_https(self) -> None:
        for bad in (
            "http://x/r.git",
            "git@github.com:a/b.git",
            "file:///r",
            "ssh://x/r",
        ):
            with self.subTest(bad=bad):
                data = full_config()
                data["repo"] = bad
                reject(self, data, partial=True)

    def test_messages_name_the_file(self) -> None:
        data = full_config()
        data["sha"] = "d" * 41
        self.assertIn("x-1/audit.json", reject(self, data))
        data = full_config()
        data["closure_roots"] = ["Other.A"]
        self.assertIn("x-1/audit.json", reject(self, data))
        data = full_config()
        data["comparators"][0]["config_sha256"] = "zz"
        self.assertIn("x-1/audit.json", reject(self, data))

    def test_integer_minimums(self) -> None:
        for key in ("expected_modules", "mathlib_packages"):
            for bad in (0, -1, 1.5, True):
                with self.subTest(key=key, bad=bad):
                    data = full_config()
                    data[key] = bad
                    reject(self, data)

    def test_expected_dupskips_sorted_unique(self) -> None:
        for bad in (["b", "a"], ["a", "a"], "a", [1]):
            with self.subTest(bad=bad):
                data = full_config()
                data["expected_dupskips"] = bad
                reject(self, data)
        data = full_config()
        data["expected_dupskips"] = []
        self.assertEqual(self.load(data).expected_dupskips, ())

    def test_remaining_type_and_shape_gaps(self) -> None:
        data = full_config()
        data["comparators"] = [3]
        reject(self, data)
        for key in ("closure_roots", "sanity_theorems"):
            for bad in ([""], [1]):
                with self.subTest(key=key, bad=bad):
                    data = full_config()
                    data[key] = bad
                    reject(self, data)
        for key in ("challenge_module", "solution_module", "targets"):
            with self.subTest(optional=key):
                data = full_config()
                data["comparators"][0][key] = 5
                reject(self, data, partial=True)
        data = full_config()
        data["sha"] = "D" * 40
        reject(self, data)
        for bad in ("OAI.A..B", "OAI.1x", "OAI.A."):
            with self.subTest(root=bad):
                data = full_config()
                data["closure_roots"] = [bad]
                reject(self, data)
        data = full_config()
        data["mathlib_packages"] = -3
        reject(self, data)


class ShapeTighteningTests(ConfigCase):
    def test_deeply_nested_json_is_a_config_error(self) -> None:
        path = self.dir / "deep.json"
        path.write_text("[" * 100000 + "]" * 100000, encoding="utf-8")
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_config(path)
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertEqual(audit_external.main(["--config", str(path)]), 2)

    def test_repo_is_a_single_https_token(self) -> None:
        for bad in (
            "https://x/r.git\n",
            "https://x/r .git",
            "https://",
            "https://x/\u00e9",
        ):
            for partial in (False, True):
                with self.subTest(bad=bad, partial=partial):
                    data = full_config()
                    data["repo"] = bad
                    reject(self, data, partial=partial)

    def test_ascii_only_digits_and_hex(self) -> None:
        data = full_config()
        data["toolchain"] = "leanprover/lean4:v\u0664.34.1"
        reject(self, data)
        data = full_config()
        data["sha"] = "\u0664" * 40
        reject(self, data)
        data = full_config()
        data["comparators"][0]["config_sha256"] = "\u0664" * 64
        reject(self, data)

    def test_solution_module_prefix_checked_in_partial_mode(self) -> None:
        data = full_config()
        data["comparators"][0]["solution_module"] = "Mathlib.X"
        reject(self, data, partial=True)
        data = full_config()
        data["comparators"][0]["theorem_names"] = []
        self.assertEqual(self.load(data, partial=True).comparators[0].theorem_names, ())
        reject(self, data)

    def test_path_part_starting_with_dash_refused(self) -> None:
        for bad in ("-rf", "a/-rf", "a/-b/c"):
            with self.subTest(bad=bad):
                data = full_config()
                data["subdir"] = bad
                reject(self, data)
        data = full_config()
        data["subdir"] = "a-b/c-d"
        self.assertEqual(self.load(data).subdir, "a-b/c-d")

    def test_lean_option_value_shapes(self) -> None:
        for bad in ("a b", "a/b", "$x", "a\u00e9", -1, 2**63):
            with self.subTest(bad=bad):
                data = full_config()
                data["lean_options"] = {"a": bad}
                reject(self, data)
        data = full_config()
        data["lean_options"] = {"a": "x_1.y:z-2", "b": 0, "c": 2**63 - 1, "d": True}
        self.assertEqual(len(self.load(data).lean_options or ()), 4)

    def test_duplicate_comparator_message_names_it(self) -> None:
        data = full_config()
        data["comparators"].append(comparator())
        message = reject(self, data)
        self.assertIn("x-1/audit.json: duplicate comparator name Beal", message)


class PartialConfigTests(ConfigCase):
    def partial_config(self) -> dict[str, Any]:
        return {
            "family": "x-1",
            "repo": "https://example.com/r.git",
            "sha": "d" * 40,
            "subdir": "lean",
            "module_prefix": "OAI",
            "closure_roots": ["OAI.A.B"],
            "comparators": [
                {"name": "Beal", "config": "C/Beal.json", "challenge": "C/Beal.lean"}
            ],
        }

    def test_minimal_partial_loads(self) -> None:
        cfg = self.load(self.partial_config(), partial=True)
        self.assertEqual(cfg.family, "x-1")
        self.assertIsNone(cfg.expected_modules)
        self.assertIsNone(cfg.comparators[0].config_sha256)
        self.assertEqual(cfg.comparators[0].theorem_names, ())

    def test_partial_accepts_statement_sources_with_placeholder_digest(self) -> None:
        data = self.partial_config()
        data["statement_sources"] = [source_entry(sha256=PLACEHOLDER)]
        cfg = self.load(data, partial=True)
        self.assertEqual(len(cfg.statement_sources), 1)

    def test_partial_refuses_a_bad_statement_source(self) -> None:
        data = self.partial_config()
        data["statement_sources"] = [source_entry(commit="nope")]
        with self.assertRaises(audit_external.ConfigError):
            self.load(data, partial=True)

    def test_minimal_partial_refused_when_full(self) -> None:
        with self.assertRaises(audit_external.ConfigError):
            self.load(self.partial_config())

    def test_placeholders_accepted_when_partial(self) -> None:
        data = full_config()
        data["comparators"][0]["config_sha256"] = PLACEHOLDER
        data["comparators"][0]["challenge_sha256"] = PLACEHOLDER
        cmp = self.load(data, partial=True).comparators[0]
        self.assertEqual(cmp.config_sha256, PLACEHOLDER)

    def test_garbage_hash_still_refused_when_partial(self) -> None:
        data = full_config()
        data["comparators"][0]["config_sha256"] = "zz"
        with self.assertRaises(audit_external.ConfigError):
            self.load(data, partial=True)

    def test_each_partial_key_is_enforced(self) -> None:
        for key in self.partial_config():
            with self.subTest(key=key):
                data = self.partial_config()
                del data[key]
                with self.assertRaises(audit_external.ConfigError):
                    self.load(data, partial=True)

    def test_each_partial_comparator_key_is_enforced(self) -> None:
        for key in ("name", "config", "challenge"):
            with self.subTest(key=key):
                data = self.partial_config()
                del data["comparators"][0][key]
                with self.assertRaises(audit_external.ConfigError):
                    self.load(data, partial=True)

    def test_bad_prefix_still_refused_when_partial(self) -> None:
        data = self.partial_config()
        data["module_prefix"] = "a.b"
        with self.assertRaises(audit_external.ConfigError):
            self.load(data, partial=True)


class ReviewedInputTests(unittest.TestCase):
    def test_committed_beal_audit_json_loads_in_full(self) -> None:
        cfg = audit_external.load_config(AUDIT_JSON)
        self.assertEqual(cfg.family, "beal-385")
        self.assertEqual(cfg.expected_modules, 925)
        self.assertEqual(cfg.mathlib_packages, 9)
        by_name = {c.name: c for c in cfg.comparators}
        self.assertEqual(
            by_name["Beal"].config_sha256,
            "833ebaffa7f2758208d61b980113f846d72e624d54b4797a7fc01c23966b74a7",
        )
        self.assertEqual(
            by_name["Beal"].challenge_sha256,
            "2e4ed8b5901ee6ae39be335874d5e455a0984dd2009f9e2dc7e397e3d90424a9",
        )
        self.assertEqual(
            by_name["FermatLastTheorem"].config_sha256,
            "5a33a0d1ef05119c9b4f33d108780faaa210800847b289296f1f5db299bc948f",
        )
        self.assertEqual(
            by_name["FermatLastTheorem"].challenge_sha256,
            "0e961f67571a87990206274bfbbabd7b7c8a559b089b33cd29b3992a3abc8223",
        )
        dupskips = cfg.expected_dupskips
        self.assertEqual(len(dupskips), 24)
        self.assertEqual(list(dupskips), sorted(set(dupskips)))
        self.assertTrue(
            all(n.endswith((".congr_simp", ".eq_1", ".eq_2")) for n in dupskips)
        )

    def test_targets_files_exist_for_each_comparator(self) -> None:
        cfg = audit_external.load_config(AUDIT_JSON)
        for cmp in cfg.comparators:
            with self.subTest(cmp=cmp.name):
                self.assertTrue((REPO_ROOT / cmp.targets).is_file())

    def test_tools_json_pins_patch_by_sha256(self) -> None:
        tools = audit_external.load_tools(TOOLS_JSON, "leanprover/lean4:v4.34.1")
        l4l = tools.lean4lean
        self.assertEqual(l4l.commit, "0048ed71e784ecb5344de3c056cc415e8564f016")
        # A recorded run is judged by the patch of the commit that recorded it, so the
        # patch may change; the literal pin makes each change a visible test edit.
        self.assertEqual(l4l.patch, "audits/patches/lean4lean-dupskip.patch")
        self.assertEqual(
            l4l.patch_sha256,
            "e8fcd3d2290edc6793e94f799ba1ded5c8caacf9d5a191fa7922415063b09cd7",
        )
        patch = REPO_ROOT / l4l.patch
        self.assertEqual(
            l4l.patch_sha256, hashlib.sha256(patch.read_bytes()).hexdigest()
        )
        text = patch.read_text(encoding="utf-8")
        self.assertNotIn("lean-toolchain", text)
        touched = [ln for ln in text.splitlines() if ln.startswith("diff --git")]
        self.assertEqual(
            touched,
            [
                "diff --git a/Lean4Lean/Replay.lean b/Lean4Lean/Replay.lean",
                "diff --git a/Main.lean b/Main.lean",
            ],
        )

    def test_v4_36_0_pin_patch_primes_root_cache(self) -> None:
        tools = audit_external.load_tools(TOOLS_JSON, "leanprover/lean4:v4.36.0")
        l4l = tools.lean4lean
        self.assertEqual(l4l.commit, "23fd0341e823a332ce5df21a1897c8afcbf34471")
        self.assertEqual(l4l.patch, "audits/patches/lean4lean-v4.36.0.patch")
        # A literal pin: any edit to the patch, Main.lean hunk included, needs a
        # visible test edit (the sha check below alone follows a re-hash).
        self.assertEqual(
            l4l.patch_sha256,
            "01c0225c4299c433db71144c25900b61c9dd338d137760e077193262eb74a759",
        )
        patch = REPO_ROOT / l4l.patch
        self.assertEqual(
            l4l.patch_sha256, hashlib.sha256(patch.read_bytes()).hexdigest()
        )
        text = patch.read_text(encoding="utf-8")
        self.assertNotIn("lean-toolchain", text)
        touched = [ln for ln in text.splitlines() if ln.startswith("diff --git")]
        self.assertEqual(
            touched,
            [
                "diff --git a/Lean4Lean/Replay.lean b/Lean4Lean/Replay.lean",
                "diff --git a/Main.lean b/Main.lean",
            ],
        )

        def replay_hunks(body: str) -> list[str]:
            section = body.split("diff --git a/Main.lean", 1)[0]
            lines = section.splitlines()
            start = next(i for i, ln in enumerate(lines) if ln.startswith("@@"))
            return lines[start:]

        dupskip = (REPO_ROOT / "audits/patches/lean4lean-dupskip.patch").read_text(
            encoding="utf-8"
        )
        self.assertEqual(replay_hunks(text), replay_hunks(dupskip))

    def test_committed_inputs_carry_no_home_path(self) -> None:
        for path in (
            AUDIT_JSON,
            TOOLS_JSON,
            REPO_ROOT / "audits" / "patches" / "lean4lean-dupskip.patch",
            REPO_ROOT / "audits" / "patches" / "lean4lean-v4.36.0.patch",
        ):
            with self.subTest(path=path.name):
                self.assertNotIn("/home/", path.read_text(encoding="utf-8"))


class ExpectedListTests(ConfigCase):
    KEYS = ("expected_dupskips", "expected_dupproofs", "expected_empty_modules")

    def with_list(self, key: str, value: Any) -> dict[str, Any]:
        data = full_config()
        data[key] = value
        return data

    def refuse(self, key: str, value: Any) -> None:
        with (
            self.subTest(key=key, value=value),
            self.assertRaisesRegex(audit_external.ConfigError, key),
        ):
            self.load(self.with_list(key, value))

    def test_an_absent_list_is_empty(self) -> None:
        cfg = self.load(full_config())
        for key in self.KEYS:
            with self.subTest(key=key):
                self.assertEqual(getattr(cfg, key), ())

    def test_an_empty_list_is_empty(self) -> None:
        for key in self.KEYS:
            with self.subTest(key=key):
                cfg = self.load(self.with_list(key, []))
                self.assertEqual(getattr(cfg, key), ())

    def test_valid_lists_load_as_tuples(self) -> None:
        for key, value in (
            ("expected_dupskips", ["A.b", "A.c"]),
            ("expected_dupproofs", ["OAI.A: x.y", "OAI: «a b»: c"]),
            ("expected_empty_modules", ["OAI", "OAI.A.B"]),
        ):
            with self.subTest(key=key):
                cfg = self.load(self.with_list(key, value))
                self.assertEqual(getattr(cfg, key), tuple(value))

    def test_unsorted_or_repeated_entries_are_refused(self) -> None:
        for key, low, high in (
            ("expected_dupskips", "a", "b"),
            ("expected_dupproofs", "OAI.A: x", "OAI.B: x"),
            ("expected_empty_modules", "OAI.A", "OAI.B"),
        ):
            self.refuse(key, [high, low])
            self.refuse(key, [low, low])

    def test_a_list_must_hold_non_empty_strings(self) -> None:
        for key in self.KEYS:
            for bad in ("OAI.A", [1], [""], None):
                self.refuse(key, bad)

    def test_bad_dupproof_entries_are_refused(self) -> None:
        for bad in (
            "OAI.A",
            "OAI.A:x",
            "Other.A: x",
            "OAIx.A: x",
            "OAI..A: x",
            ": x",
            "OAI.A: ",
            "OAI.A: x\ny",
            "OAI.A: x\n",
            "OAI.A: x\r",
            "OAI.A: x\u2028y",
        ):
            self.refuse("expected_dupproofs", [bad])

    def test_bad_empty_module_entries_are_refused(self) -> None:
        for bad in ("Other.A", "OAIx", "OAI.", "OAI.A B", "OAI.A: x", "OAI.A\n"):
            self.refuse("expected_empty_modules", [bad])


class LoadToolsTests(unittest.TestCase):
    TC = "leanprover/lean4:v4.34.1"
    CORE_TC = "leanprover/lean4:v4.36.0"

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.path = Path(self._tmp.name) / "tools.json"

    def entry(self) -> dict[str, Any]:
        return {
            "lean4export": {"url": "https://example.com/e", "commit": "a" * 40},
            "lean4lean": {
                "url": "https://example.com/l",
                "commit": "b" * 40,
                "patch": "audits/patches/p.patch",
                "patch_sha256": H1,
            },
        }

    def load(self, entry: Any) -> Any:
        self.path.write_text(json.dumps({self.TC: entry}), encoding="utf-8")
        return audit_external.load_tools(self.path, self.TC)

    def test_unknown_toolchain_refused(self) -> None:
        self.path.write_text(json.dumps({self.TC: self.entry()}), encoding="utf-8")
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_tools(self.path, "other")

    def test_known_toolchain_returned_as_frozen_dataclasses(self) -> None:
        tools = self.load(self.entry())
        self.assertEqual(tools.lean4export.commit, "a" * 40)
        self.assertIsNone(tools.lean4export.patch)
        self.assertEqual(tools.lean4lean.patch_sha256, H1)
        self.assertIsInstance(hash(tools), int)
        field = "lean4lean"
        with self.assertRaises(dataclasses.FrozenInstanceError):
            setattr(tools, field, None)

    def test_source_key_is_accepted_and_changes_nothing(self) -> None:
        plain = self.load(self.entry())
        entry = self.entry()
        entry["source"] = {"url": "https://example.com/lean", "commit": "c" * 40}
        self.assertEqual(self.load(entry), plain)

    def test_non_object_source_refused(self) -> None:
        entry = self.entry()
        entry["source"] = "x"
        with self.assertRaises(audit_external.ConfigError):
            self.load(entry)

    def test_leanchecker_path_uses_the_elan_directory_name(self) -> None:
        ctx = types.SimpleNamespace(cfg=types.SimpleNamespace(toolchain=BEAL_TOOLCHAIN))
        want = (
            "/home/audit/.elan/toolchains/leanprover--lean4---v4.34.1/bin/leanchecker"
        )
        self.assertEqual(audit_external._leanchecker_path(ctx), want)

    def test_unreadable_and_non_object_refused(self) -> None:
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_tools(self.path, self.TC)
        self.path.write_text("[]", encoding="utf-8")
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_tools(self.path, self.TC)
        for bad in ([], {}, {"lean4export": []}):
            with self.subTest(bad=bad), self.assertRaises(audit_external.ConfigError):
                self.load(bad)

    def test_bad_values_refused(self) -> None:
        cases = [
            ("lean4export", "url", "http://example.com/e"),
            ("lean4export", "url", 1),
            ("lean4lean", "commit", "b" * 39),
            ("lean4lean", "commit", "B" * 40),
            ("lean4lean", "patch", "/abs.patch"),
            ("lean4lean", "patch", "a/../b.patch"),
            ("lean4lean", "patch_sha256", "z" * 64),
            ("lean4lean", "patch_sha256", PLACEHOLDER),
        ]
        for tool, key, bad in cases:
            with self.subTest(tool=tool, key=key, bad=bad):
                entry = self.entry()
                entry[tool][key] = bad
                with self.assertRaises(audit_external.ConfigError):
                    self.load(entry)

    def test_missing_and_unknown_keys_refused(self) -> None:
        for tool in ("lean4export", "lean4lean"):
            entry = self.entry()
            del entry[tool]
            with (
                self.subTest(missing=tool),
                self.assertRaises(audit_external.ConfigError),
            ):
                self.load(entry)
        for key in ("url", "commit"):
            entry = self.entry()
            del entry["lean4export"][key]
            with (
                self.subTest(missing=key),
                self.assertRaises(audit_external.ConfigError),
            ):
                self.load(entry)
        entry = self.entry()
        entry["lean4lean"]["pach"] = "x"
        with self.assertRaises(audit_external.ConfigError) as ctx:
            self.load(entry)
        self.assertIn("unknown key pach", str(ctx.exception))

    def test_patch_and_sha_come_together_and_lean4lean_needs_them(self) -> None:
        entry = self.entry()
        del entry["lean4lean"]["patch_sha256"]
        with self.assertRaises(audit_external.ConfigError):
            self.load(entry)
        entry = self.entry()
        del entry["lean4lean"]["patch"]
        del entry["lean4lean"]["patch_sha256"]
        with self.assertRaises(audit_external.ConfigError):
            self.load(entry)

    def core_entry(self) -> dict[str, Any]:
        entry = self.entry()
        del entry["lean4export"]
        return entry

    def load_core(self, entry: Any) -> Any:
        self.path.write_text(json.dumps({self.CORE_TC: entry}), encoding="utf-8")
        return audit_external.load_tools(self.path, self.CORE_TC)

    def test_core_exporter_toolchain_has_no_lean4export_pin(self) -> None:
        tools = self.load_core(self.core_entry())
        self.assertIsNone(tools.lean4export)
        self.assertEqual(tools.lean4lean.commit, "b" * 40)

    def test_core_exporter_toolchain_refuses_a_lean4export_pin(self) -> None:
        with self.assertRaises(audit_external.ConfigError) as ctx:
            self.load_core(self.entry())
        self.assertTrue(
            str(ctx.exception).endswith(
                "leanprover/lean4:v4.36.0: lean4export is in core from v4.35.0; "
                "remove the lean4export pin"
            )
        )

    def test_pre_core_toolchain_still_requires_lean4export(self) -> None:
        with self.assertRaises(audit_external.ConfigError) as ctx:
            self.load(self.core_entry())
        self.assertIn("missing key lean4export", str(ctx.exception))

    def test_core_exporter_boundary_and_unparsable_toolchain(self) -> None:
        cases = {
            "leanprover/lean4:v4.34.1": False,
            "leanprover/lean4:v4.35.0": True,
            "leanprover/lean4:v4.36.0": True,
            "leanprover/lean4:v5.0.0": True,
            "leanprover/lean4:v4.9.12": False,
        }
        for toolchain, want in cases.items():
            with self.subTest(toolchain=toolchain):
                self.assertIs(audit_external._core_exporter(toolchain), want)
        for bad in (
            "tc",
            "leanprover/lean4:v4.35",
            "leanprover/lean4:nightly",
            "leanprover/lean4:v4.35.0\n",
            "leanprover/lean4:v\u0664.35.0",
        ):
            with self.subTest(bad=bad), self.assertRaises(audit_external.ConfigError):
                audit_external._core_exporter(bad)

    def test_input_paths_for_a_core_exporter_config_list_no_exporter_patch(
        self,
    ) -> None:
        pins = self.load_core(self.core_entry())
        cfg = types.SimpleNamespace(sanity=None, comparators=())
        with tempfile.TemporaryDirectory() as tmp:
            ctx = types.SimpleNamespace(cfg=cfg, pins=pins, repo_root=Path(tmp))
            got = audit_external._input_paths(ctx, "audits/f/audit.json")
        self.assertIn("audits/patches/p.patch", got)
        self.assertEqual(got.count("audits/patches/p.patch"), 1)

    def test_rc_toolchains_are_refused(self) -> None:
        for rc in ("leanprover/lean4:v4.35.0-rc1", "leanprover/lean4:v4.34.0-rc2"):
            with (
                self.subTest(rc=rc),
                self.assertRaises(audit_external.ConfigError) as ctx,
            ):
                audit_external._core_exporter(rc)
            self.assertEqual(
                str(ctx.exception),
                f"{rc}: audits pin release toolchains only; "
                "an -rc toolchain is refused",
            )

    def test_tools_record_has_only_lean4lean_without_an_exporter_pin(self) -> None:
        pins = self.load_core(self.core_entry())
        ctx = types.SimpleNamespace(pins=pins, tools={})
        record = audit_external._tools_record(ctx)
        self.assertEqual([r["name"] for r in record], ["lean4lean"])
        self.assertEqual(record[0]["commit"], "b" * 40)

    def test_tools_record_from_the_committed_v4_36_0_pins(self) -> None:
        pins = audit_external.load_tools(TOOLS_JSON, "leanprover/lean4:v4.36.0")
        record = audit_external._tools_record(
            types.SimpleNamespace(pins=pins, tools={})
        )
        self.assertEqual(len(record), 1)
        self.assertEqual(record[0]["name"], "lean4lean")
        self.assertEqual(
            record[0]["commit"], "23fd0341e823a332ce5df21a1897c8afcbf34471"
        )

    def test_build_tools_builds_only_the_pinned_tools(self) -> None:
        built: list[str] = []

        def stub(_ctx: object, name: str) -> Path:
            built.append(name)
            return Path(name)

        core = types.SimpleNamespace(pins=self.load_core(self.core_entry()))
        with mock.patch.object(audit_external, "build_tool", stub):
            audit_external._build_tools(core)
        self.assertEqual(built, ["lean4lean"])
        built.clear()
        pre = types.SimpleNamespace(pins=self.load(self.entry()))
        with mock.patch.object(audit_external, "build_tool", stub):
            audit_external._build_tools(pre)
        self.assertEqual(built, ["lean4export", "lean4lean"])

    def test_input_paths_for_a_pre_core_config_list_both_patches(self) -> None:
        entry = self.entry()
        entry["lean4export"]["patch"] = "audits/patches/e.patch"
        entry["lean4export"]["patch_sha256"] = H1
        pins = self.load(entry)
        cfg = types.SimpleNamespace(sanity=None, comparators=())
        with tempfile.TemporaryDirectory() as tmp:
            ctx = types.SimpleNamespace(cfg=cfg, pins=pins, repo_root=Path(tmp))
            got = audit_external._input_paths(ctx, "audits/f/audit.json")
        self.assertIn("audits/patches/e.patch", got)
        self.assertIn("audits/patches/p.patch", got)

    def test_tool_pin_refuses_an_absent_lean4export(self) -> None:
        pins = self.load_core(self.core_entry())
        cfg = types.SimpleNamespace(toolchain=self.CORE_TC)
        ctx = types.SimpleNamespace(cfg=cfg, pins=pins)
        with self.assertRaises(audit_external.SetupError):
            audit_external._tool_pin(ctx, "lean4export")

    def test_tools_json_v4_36_0_pins_lean4lean_and_no_exporter(self) -> None:
        tools = audit_external.load_tools(TOOLS_JSON, "leanprover/lean4:v4.36.0")
        self.assertIsNone(tools.lean4export)
        self.assertEqual(
            tools.lean4lean.commit, "23fd0341e823a332ce5df21a1897c8afcbf34471"
        )


class MainTests(unittest.TestCase):
    def run_main(self, argv: list[str]) -> tuple[int, str]:
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = audit_external.main(argv)
        return rc, err.getvalue()

    def test_main_returns_2_on_config_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "audit.json"
            bad.write_text(json.dumps({"family": "x"}), encoding="utf-8")
            rc, err = self.run_main(["--config", str(bad)])
        self.assertEqual(rc, 2)
        self.assertIn("audit_external:", err)

    def test_main_returns_2_on_a_refused_statement_source(self) -> None:
        data = full_config()
        data["statement_sources"] = [source_entry(repo="https://example.com/x")]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "audit.json"
            path.write_text(json.dumps(data), encoding="utf-8")
            rc, err = self.run_main(["--config", str(path)])
        self.assertEqual(rc, 2)
        self.assertIn("audit_external:", err)

    def test_main_returns_0_on_valid_config(self) -> None:
        rc, _ = self.run_main(["--config", str(AUDIT_JSON), "--partial"])
        self.assertEqual(rc, 0)

    def test_main_partial_flag_accepts_partial_config(self) -> None:
        data = copy.deepcopy(full_config())
        data["comparators"][0]["config_sha256"] = PLACEHOLDER
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "x-1").mkdir()
            path = Path(tmp) / "x-1" / "audit.json"
            path.write_text(json.dumps(data), encoding="utf-8")
            self.assertEqual(self.run_main(["--config", str(path)])[0], 2)
            self.assertEqual(self.run_main(["--config", str(path), "--partial"])[0], 0)


class StdlibOnlyTests(unittest.TestCase):
    """R24: the scripts import the standard library and named scripts of this repo."""

    def imported_roots(self, path: Path) -> set[str]:
        roots: set[str] = set()
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if isinstance(node, ast.Import):
                roots.update(a.name.split(".")[0] for a in node.names)
            elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                roots.add(node.module.split(".")[0])
        return roots

    def test_scripts_import_only_stdlib(self) -> None:
        siblings = (  # audit_external's first-party imports, and the in-container driver
            SCRIPTS / "audit_jobs.py",
            SCRIPTS / "audit_sources.py",
            SCRIPTS / "audit_toolchain.py",
            SCRIPTS / "audit_toolchain_inner.py",
        )
        cli = SCRIPTS / "audit_toolchain_cli.py"
        self.assertTrue(cli.is_file())
        self.assertTrue(SCRIPT.is_file())
        self.assertTrue(all(sibling.is_file() for sibling in siblings))
        stdlib = set(sys.stdlib_module_names)
        for path in siblings:
            with self.subTest(script=path.name):
                self.assertLessEqual(self.imported_roots(path), stdlib)
        with self.subTest(script=SCRIPT.name):
            self.assertLessEqual(
                self.imported_roots(SCRIPT),
                stdlib
                | {"audit_jobs", "audit_mathlib", "audit_sources", "audit_toolchain"},
            )
        with self.subTest(script=cli.name):
            self.assertLessEqual(
                self.imported_roots(cli), stdlib | {"audit_toolchain", "audit_external"}
            )
        with self.subTest(script="audit_toolchain.py has no first-party import"):
            self.assertLessEqual(
                self.imported_roots(SCRIPTS / "audit_toolchain.py"), stdlib
            )

    def outside(self, folder: Path, name: str) -> dict[str, set[str]]:
        """What `name` and every script it reaches import from outside the standard
        library and `folder`, by script; each script reached has an entry."""
        found: dict[str, set[str]] = {}
        waiting = [name]
        while waiting:
            script = waiting.pop()
            if script in found:
                continue
            path = folder / f"{script}.py"
            roots = self.imported_roots(path) - set(sys.stdlib_module_names)
            if "scripts" in roots:  # check_project_readmes: scripts.forbidden_tokens
                roots = roots - {"scripts"} | {"forbidden_tokens"}
            own = {root for root in roots if (folder / f"{root}.py").is_file()}
            found[script] = roots - own
            waiting += own
        return found

    def test_the_site_and_all_it_imports_need_no_package(self) -> None:
        found = self.outside(SCRIPTS, "render_audit_site")
        self.assertEqual({k: v for k, v in found.items() if v}, {})
        reached = {"audit_family", "audit_family_load", "audit_away", "audit_pack"}
        self.assertLessEqual(reached | {"forbidden_tokens"}, set(found))

    def test_a_package_two_imports_away_is_detected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            for name, text in (
                ("a", "import b"),
                ("b", "import c"),
                ("c", "import yaml"),
            ):
                (Path(tmp) / f"{name}.py").write_text(text + "\n")
            found = self.outside(Path(tmp), "a")
        self.assertEqual(found, {"a": set(), "b": set(), "c": {"yaml"}})

    def test_non_stdlib_import_is_detected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / "probe.py"
            probe.write_text("import json\nimport yaml\nfrom os import path\n")
            roots = self.imported_roots(probe)
        self.assertEqual(roots - set(sys.stdlib_module_names), {"yaml"})


PROBE_LAWS = """module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeProducts
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeComplete
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeMasks
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbePack
"""
LOCAL_LAWS = """module

public import OAI.NumberTheory.Beal.WindowPrice.Recession
public import OAI.NumberTheory.Beal.ProbeCalculus.Raise
"""


def guard_hang(case: unittest.TestCase, seconds: int = 5) -> None:
    """Fail the test instead of hanging when a read blocks (FIFO) or a walk loops."""

    def on_alarm(_signum: int, _frame: Any) -> None:
        raise AssertionError(f"test still running after {seconds} s")

    signal.signal(signal.SIGALRM, on_alarm)
    signal.alarm(seconds)
    case.addCleanup(signal.alarm, 0)


class ParseHeaderTests(unittest.TestCase):
    def parse(self, text: str) -> Any:
        return audit_external.parse_header(text)

    def refused(self, text: str, pattern: str) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, pattern):
            self.parse(text)

    def test_import_forms(self) -> None:
        text = (
            "module\nimport A.B\npublic import C\nmeta import D\n"
            "public meta import E\nimport all F\nmeta import all G\n"
        )
        header = self.parse(text)
        self.assertEqual(header.imports, ("A.B", "C", "D", "E", "F", "G"))
        self.assertFalse(header.has_commands)

    def test_modifiers_require_module(self) -> None:
        for text in (
            "import A\npublic import B\n",
            "meta import B\n",
            "public meta import B\n",
            "import all B\n",
        ):
            with self.subTest(text=text):
                self.refused(text, "require `module` \\(R5\\)")

    def test_public_import_all_refused(self) -> None:
        self.refused("module\npublic import all A\n", "`import all` cannot be `public`")
        self.refused(
            "module\npublic meta import all A\n", "`import all` cannot be `public`"
        )

    def test_module_only_first(self) -> None:
        header = self.parse("import A\nmodule\nimport B\n")
        self.assertEqual(header.imports, ("A",))
        self.assertTrue(header.has_commands)
        header = self.parse("module\nmodule\nimport B\n")
        self.assertEqual(header.imports, ())
        self.assertTrue(header.has_commands)

    def test_no_module_line(self) -> None:
        self.assertEqual(self.parse("import A\n").imports, ("A",))

    def test_one_name_per_import_keyword(self) -> None:
        header = self.parse("import A B\n")
        self.assertEqual(header.imports, ("A",))
        self.assertTrue(header.has_commands)

    def test_command_on_import_line_ends_header(self) -> None:
        header = self.parse("import A theorem t : True := trivial\n")
        self.assertEqual(header.imports, ("A",))
        self.assertTrue(header.has_commands)

    def test_name_on_next_line_without_keyword_is_a_command(self) -> None:
        header = self.parse("import A\n  B\n")
        self.assertEqual(header.imports, ("A",))
        self.assertTrue(header.has_commands)

    def test_name_on_continuation_line(self) -> None:
        header = self.parse("import\n  A.B\nimport C\n")
        self.assertEqual(header.imports, ("A.B", "C"))
        self.assertFalse(header.has_commands)

    def test_import_without_name_refused(self) -> None:
        self.refused("import\n", "without a module name")
        self.refused("import all\n", "without a module name")

    def test_prelude_refused(self) -> None:
        self.refused("prelude\nimport A\n", "uses `prelude` \\(R5\\)")
        self.refused("module\nprelude\n", "uses `prelude`")
        self.refused("import A\nprelude\n", "uses `prelude`")

    def test_modifier_order_refused(self) -> None:
        self.refused("meta public import A\n", "order Lean rejects")
        self.refused("public public import A\n", "order Lean rejects")
        self.refused("meta meta import A\n", "order Lean rejects")

    def test_euclid_headers_at_v4_36_0(self) -> None:
        # Real headers of euclid/Euclid.lean and euclid/Euclid/Basic.lean at e3abfc6.
        top = self.parse("module\n\npublic import Euclid.Basic\n")
        self.assertEqual(top.imports, ("Euclid.Basic",))
        self.assertFalse(top.has_commands)
        basic = self.parse(
            "module\n\n"
            "public import Mathlib.Data.Nat.Prime.Infinite\n"
            "public import Mathlib.Data.Nat.PrimeFin\n"
            "public import Mathlib.Data.Set.Finite.Basic\n"
            "import Mathlib.Algebra.Order.ZeroLEOne\n"
            "import Mathlib.Data.Nat.Factorial.Basic\n"
            "import Mathlib.Data.Nat.Prime.Defs\n"
            "import Mathlib.Data.Set.Finite.Lattice\n"
            "import Mathlib.Tactic.NormNum.Prime\n\n"
            "/-!\n# Euclid's theorem\n-/\n\npublic section\n"
        )
        self.assertEqual(
            basic.imports,
            (
                "Mathlib.Data.Nat.Prime.Infinite",
                "Mathlib.Data.Nat.PrimeFin",
                "Mathlib.Data.Set.Finite.Basic",
                "Mathlib.Algebra.Order.ZeroLEOne",
                "Mathlib.Data.Nat.Factorial.Basic",
                "Mathlib.Data.Nat.Prime.Defs",
                "Mathlib.Data.Set.Finite.Lattice",
                "Mathlib.Tactic.NormNum.Prime",
            ),
        )
        self.assertTrue(basic.has_commands)

    def test_modifier_order_outside_v4_36_0_grammar_refused(self) -> None:
        # v4.36.0: `optional public >> optional meta >> "import "`, so `meta public` is no import.
        self.refused("module\nmeta public import A\n", "order Lean rejects")

    def test_modifier_without_import_is_a_command(self) -> None:
        header = self.parse("import A\npublic def x := 1\n")
        self.assertEqual(header.imports, ("A",))
        self.assertTrue(header.has_commands)

    def test_line_comments_and_attached_comment(self) -> None:
        header = self.parse("-- hello\nimport A -- trailing\nimport B--x\n")
        self.assertEqual(header.imports, ("A", "B"))
        self.assertFalse(header.has_commands)

    def test_nested_block_comment_hides_import(self) -> None:
        header = self.parse("/- a /- import X -/ import Y -/\n/- b -/\nimport A\n")
        self.assertEqual(header.imports, ("A",))
        self.assertFalse(header.has_commands)

    def test_doc_comments_end_header_as_commands(self) -> None:
        for text in ("import A\n/-- doc -/\n", "import A\n/-! mod -/\n"):
            with self.subTest(text=text):
                header = self.parse(text)
                self.assertEqual(header.imports, ("A",))
                self.assertTrue(header.has_commands)

    def test_theorem_after_imports(self) -> None:
        header = self.parse("module\nimport A\ntheorem t : True := trivial\n")
        self.assertEqual(header.imports, ("A",))
        self.assertTrue(header.has_commands)

    def test_import_after_command_is_not_header(self) -> None:
        header = self.parse("import A\ndef x := 1\nimport B\n")
        self.assertEqual(header.imports, ("A",))
        self.assertTrue(header.has_commands)

    def test_trailing_comment_only_is_not_commands(self) -> None:
        self.assertFalse(self.parse("import A\n/- end -/\n-- done\n").has_commands)

    def test_unterminated_block_comment_refused(self) -> None:
        self.refused("import A\n/- open", "unterminated block comment")
        self.refused("import A\n/- a /- b -/\n", "unterminated block comment")

    def test_stray_terminator_refused(self) -> None:
        self.refused("-/\nimport A\n", "stray block comment terminator")

    def test_empty_file(self) -> None:
        header = self.parse("")
        self.assertEqual(header.imports, ())
        self.assertFalse(header.has_commands)

    def test_crlf_header(self) -> None:
        header = self.parse("module\r\nimport A\r\n-- c\r\npublic import B\r\n")
        self.assertEqual(header.imports, ("A", "B"))
        self.assertFalse(header.has_commands)

    def test_other_whitespace_refused(self) -> None:
        self.refused("import A\n\timport B\n", "does not accept as whitespace")
        self.refused("import A\rimport B\n", "does not accept as whitespace")
        self.refused("import\u00a0A\n", "does not accept as whitespace")

    def test_bom_refused(self) -> None:
        self.refused("\ufeffimport A\n", "does not accept as whitespace")

    def test_header_is_frozen(self) -> None:
        with self.assertRaises(dataclasses.FrozenInstanceError):
            self.parse("").has_commands = True

    def test_real_headers_are_import_only(self) -> None:
        laws = self.parse(PROBE_LAWS)
        self.assertEqual(len(laws.imports), 4)
        self.assertFalse(laws.has_commands)
        local = self.parse(LOCAL_LAWS)
        self.assertEqual(
            local.imports,
            (
                "OAI.NumberTheory.Beal.WindowPrice.Recession",
                "OAI.NumberTheory.Beal.ProbeCalculus.Raise",
            ),
        )
        self.assertFalse(local.has_commands)


class ClosureTests(unittest.TestCase):
    def tree(self, files: dict[str, str]) -> Path:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        for name, text in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        return root

    def closure(self, root: Path, roots: list[str]) -> Any:
        return audit_external.compute_closure(root, roots, "P")

    def refused(self, root: Path, roots: list[str], pattern: str) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, pattern):
            self.closure(root, roots)

    def test_three_file_closure(self) -> None:
        root = self.tree(
            {
                "P/A.lean": "import Mathlib.Foo\nimport P.B\ntheorem a : True := trivial\n",
                "P/B.lean": "module\npublic import P.C\nimport Lean\nimport Std.Data\n",
                "P/C.lean": "import Init\n",
                "P/Unused.lean": "def u := 1\n",
            }
        )
        closure = self.closure(root, ["P.A"])
        self.assertEqual(sorted(closure), ["P.A", "P.B", "P.C"])
        self.assertTrue(closure["P.A"].has_commands)
        self.assertFalse(closure["P.B"].has_commands)
        self.assertFalse(closure["P.C"].has_commands)

    def test_shared_import_visited_once(self) -> None:
        root = self.tree(
            {
                "P/A.lean": "import P.B\nimport P.C\n",
                "P/B.lean": "import P.C\n",
                "P/C.lean": "",
            }
        )
        self.assertEqual(
            sorted(self.closure(root, ["P.A", "P.B"])), ["P.A", "P.B", "P.C"]
        )

    def test_cycle_terminates_and_reads_each_module_once(self) -> None:
        guard_hang(self)
        root = self.tree({"P/A.lean": "import P.B\n", "P/B.lean": "import P.A\n"})
        reads: list[str] = []
        original = audit_external._read_source

        def counting(src_root: Path, parts: list[str]) -> str:
            reads.append(".".join(parts))
            return original(src_root, parts)

        with mock.patch.object(audit_external, "_read_source", counting):
            closure = self.closure(root, ["P.A"])
        self.assertEqual(sorted(closure), ["P.A", "P.B"])
        self.assertEqual(sorted(reads), ["P.A", "P.B"])

    def test_foreign_top_level_refused(self) -> None:
        root = self.tree({"P/A.lean": "import Batteries.Data\n"})
        self.refused(
            root, ["P.A"], "P.A imports Batteries.Data: top-level name 'Batteries'"
        )

    def test_prefix_lookalike_refused(self) -> None:
        root = self.tree({"P/A.lean": "import PX.B\n"})
        self.refused(root, ["P.A"], "top-level name 'PX' is not allowed")

    def test_prime_component_refused(self) -> None:
        root = self.tree({"P/A.lean": "import P.Foo'\n", "P/Foo'.lean": ""})
        self.refused(
            root, ["P.A"], "P.A imports P.Foo': module name .* not a plain identifier"
        )

    def test_guillemet_component_refused(self) -> None:
        root = self.tree({"P/A.lean": "import P.«x y»\n"})
        self.refused(root, ["P.A"], "not a plain identifier")

    def test_empty_component_refused(self) -> None:
        root = self.tree({"P/A.lean": "import P..B\n"})
        self.refused(root, ["P.A"], "not a plain identifier")

    def test_trailing_dot_refused(self) -> None:
        root = self.tree({"P/A.lean": "import A.\n"})
        self.refused(root, ["P.A"], "P.A imports A.: module name 'A.' has a component")

    def test_missing_file_refused(self) -> None:
        root = self.tree({"P/A.lean": "import P.Gone\n"})
        self.refused(root, ["P.A"], r"P/Gone\.lean: cannot be read")

    def test_root_outside_prefix_refused(self) -> None:
        root = self.tree({"P/A.lean": ""})
        self.refused(
            root, ["Mathlib.Foo"], "root Mathlib.Foo is outside the module prefix P"
        )

    def test_external_names_also_validated(self) -> None:
        root = self.tree({"P/A.lean": "import Mathlib.Foo'\n"})
        self.refused(root, ["P.A"], "not a plain identifier")

    def test_prelude_refused_in_closure(self) -> None:
        root = self.tree({"P/A.lean": "prelude\n"})
        self.refused(root, ["P.A"], "root P.A: .*uses `prelude` \\(R5\\)")

    def test_header_error_names_importer(self) -> None:
        root = self.tree({"P/A.lean": "import P.B\n", "P/B.lean": "prelude\n"})
        self.refused(root, ["P.A"], "P.A imports P.B: .*uses `prelude`")

    def test_fifo_refused(self) -> None:
        guard_hang(self)
        root = self.tree({"P/B.lean": ""})
        os.mkfifo(root / "P" / "A.lean")
        self.refused(root, ["P.A"], r"P/A\.lean is not a regular file")

    def test_directory_refused(self) -> None:
        root = self.tree({"P/A.lean/x": ""})
        self.refused(root, ["P.A"], r"P/A\.lean is not a regular file")

    def test_symlinked_file_refused(self) -> None:
        root = self.tree({"P/B.lean": ""})
        (root / "P" / "A.lean").symlink_to(root / "P" / "B.lean")
        self.refused(root, ["P.A"], r"P/A\.lean is a symlink")

    def test_symlinked_parent_refused(self) -> None:
        root = self.tree({"Real/A.lean": ""})
        (root / "P").symlink_to(root / "Real")
        self.refused(root, ["P.A"], r"P/A\.lean is a symlink")

    def test_oversize_refused(self) -> None:
        root = self.tree({"P/A.lean": ""})
        with (root / "P" / "A.lean").open("wb") as handle:
            handle.truncate(16 * 1024 * 1024 + 1)
        self.refused(root, ["P.A"], r"P/A\.lean is larger than 16 MiB")

    def test_non_utf8_refused(self) -> None:
        root = self.tree({})
        (root / "P").mkdir()
        (root / "P" / "A.lean").write_bytes(b"import \xff\n")
        self.refused(root, ["P.A"], "cannot be read as UTF-8")


# ---------------------------------------------------------------------------
# Task 3: sandbox argv, process runner and S0 (R6, R7, R19)
# ---------------------------------------------------------------------------

FAKE_BWRAP = """#!/bin/sh
# Fake bwrap: log the argv and the --args fd, drop everything up to and including
# the first --, exec the rest.
if [ -n "$FAKE_LOG" ]; then
  printf '%s\\n' "$@" >> "$FAKE_LOG"
  printf '%s\\n' '=====' >> "$FAKE_LOG"
  if [ "$1" = "--args" ]; then cat "/proc/self/fd/$2" | tr '\\0' '\\n' >> "$FAKE_LOG"; fi
fi
[ -n "$FAKE_BWRAP_FAIL" ] && exit 1
while [ "$#" -gt 0 ]; do
  a="$1"; shift
  [ "$a" = "--" ] && break
done
AUDIT_INSIDE=1
export AUDIT_INSIDE
exec "$@"
"""
FAKE_CURL = """#!/bin/sh
if [ -n "$AUDIT_INSIDE" ]; then exit "${FAKE_CURL_INSIDE:-7}"; fi
exit "${FAKE_CURL_OUTSIDE:-0}"
"""
FAKE_UNAME = """#!/bin/sh
printf '%s\\n' "${FAKE_UNAME_OUT:-audit}"
"""
FAKE_ENV = """#!/bin/sh
printf '%s\\n' HOME=/home/audit PATH=/usr/bin LANG=C.UTF-8 GLIBC_TUNABLES=x PWD=/w
[ -n "$FAKE_ENV_EXTRA" ] && printf '%s\\n' "$FAKE_ENV_EXTRA"
exit 0
"""
FAKE_PYTHON = """#!/bin/sh
exit "${FAKE_PY_RC:-3}"
"""
FAKE_LAKE = """#!/bin/sh
printf '%s' "$FAKE_LAKE_ERR" >&2
exit "${FAKE_LAKE_RC:-0}"
"""
FAKE_WHICH = """#!/bin/sh
exit "${FAKE_WHICH_RC:-0}"
"""
FAKE_TOOLS = {
    "which": FAKE_WHICH,
    "bwrap": FAKE_BWRAP,
    "curl": FAKE_CURL,
    "uname": FAKE_UNAME,
    "env": FAKE_ENV,
    "python3": FAKE_PYTHON,
    "lake": FAKE_LAKE,
}
FAKE_VARS = (
    "FAKE_LOG",
    "FAKE_BWRAP_FAIL",
    "FAKE_CURL_INSIDE",
    "FAKE_CURL_OUTSIDE",
    "FAKE_UNAME_OUT",
    "FAKE_ENV_EXTRA",
    "FAKE_PY_RC",
    "FAKE_LAKE_RC",
    "FAKE_LAKE_ERR",
    "FAKE_WHICH_RC",
)
# the Lake packages a test run's manifest lists, in its order
PACKAGES = ("mathlib", "plausible")
FLAG_WIDTH = {"--ro-bind": 2, "--bind": 2, "--symlink": 2, "--setenv": 2, "--size": 1}


def scope_works() -> bool:
    try:
        done = subprocess.run(
            ["systemd-run", "--user", "--scope", "--quiet", "true"],
            capture_output=True,
            timeout=30,
            check=False,
        )
    except (OSError, subprocess.SubprocessError):
        return False
    return done.returncode == 0


# A child that needs more than the 64 MiB its step is given.
OVER_THE_LIMIT = [sys.executable, "-c", "b = bytearray(200 << 20)"]


def write_exec(path: Path, body: str) -> None:
    path.write_text(body, encoding="utf-8")
    path.chmod(0o755)


class FakeToolCase(unittest.TestCase):
    """A temp HOME, temp dir and a first-on-PATH directory of fake executables."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.bin = self.tmp / "bin"
        self.bin.mkdir()
        self.home = self.tmp / "home"
        self.home.mkdir()
        for name, body in FAKE_TOOLS.items():
            write_exec(self.bin / name, body)
        patcher = mock.patch.dict(
            os.environ,
            {
                "PATH": f"{self.bin}{os.pathsep}{os.environ['PATH']}",
                "HOME": str(self.home),
                "TMPDIR": str(self.tmp),
            },
        )
        patcher.start()
        self.addCleanup(patcher.stop)
        # tempfile caches its directory; point it at the test's own
        tmp_patch = mock.patch.object(tempfile, "tempdir", str(self.tmp))
        tmp_patch.start()
        self.addCleanup(tmp_patch.stop)
        for name in FAKE_VARS:
            os.environ.pop(name, None)
        self.run_dir = self.tmp / "run"
        self.tools = self.tmp / "tools"
        self.elan = self.tmp / "elan"
        for d in (self.run_dir, self.tools, self.elan):
            d.mkdir()

    def sandbox(self, **extra: Any) -> Any:
        kw: dict[str, Any] = {
            "run_dir": self.run_dir,
            "tools_dir": self.tools,
            "elan_dir": self.elan,
            "scope": False,
        }
        kw.update(extra)
        return audit_external.Sandbox(**kw)


def direct_env(tree: str, root: str = "") -> tuple[tuple[str, str], ...]:
    """What a direct start in `tree` is given, for a manifest listing `PACKAGES`: the
    toolchain's library, the manifest's packages last first, then the tree."""
    lib = ".lake/build/lib/lean"
    homes = [f"/w/{tree}/.lake/packages/{n}" for n in reversed(PACKAGES)]
    sysroot = root or f"/home/audit/.elan/toolchains/{TOOLCHAIN_DIR}"
    built = [f"{home}/{lib}" for home in (*homes, f"/w/{tree}")]
    path = ":".join([f"{sysroot}/lib/lean", *built])
    return (("LEAN_PATH", path), ("LEAN_SYSROOT", sysroot))


def flag_values(argv: list[str], flag: str) -> list[tuple[str, ...]]:
    width = FLAG_WIDTH.get(flag, 1)
    return [tuple(argv[i + 1 : i + 1 + width]) for i, a in enumerate(argv) if a == flag]


class FakeBwrapFdTests(unittest.TestCase):
    """The fake bwraps read `--args <fd>` for every fd. `sh` takes only one digit after
    `<&`, and with many steps at once the fd is above 9: the fake then printed a line on
    stderr that the checks took for the checker's own (measured 2027-01-01)."""

    FAKES: ClassVar[tuple[str, ...]] = (
        "FAKE_BWRAP",
        "FAKE_EXPORT_BWRAP",
        "FAKE_CMP_BWRAP",
    )

    def test_an_fd_above_nine_is_read_without_a_message(self) -> None:
        for name in self.FAKES:
            for fd in (9, 12, 130):
                with self.subTest(fake=name, fd=fd), tempfile.TemporaryDirectory() as d:
                    fake, log = Path(d) / "bwrap", Path(d) / "log"
                    write_exec(fake, globals()[name])
                    with tempfile.TemporaryFile() as args:
                        args.write(b"--ro-bind\0/marker\0")
                        args.seek(0)
                        os.dup2(args.fileno(), fd, inheritable=True)
                    try:
                        done = subprocess.run(
                            [str(fake), "--args", str(fd), "--", "true"],
                            env={"PATH": "/usr/bin:/bin", "FAKE_LOG": str(log)},
                            pass_fds=(fd,),
                            capture_output=True,
                            text=True,
                            timeout=30,
                            check=False,
                        )
                    finally:
                        os.close(fd)
                    self.assertNotIn("Bad fd number", done.stderr)
                    if name == "FAKE_BWRAP":
                        self.assertEqual((done.returncode, done.stderr), (0, ""))
                        self.assertIn("/marker", log.read_text("utf-8").splitlines())


class SandboxDataclassTests(FakeToolCase):
    def test_defaults(self) -> None:
        sb = audit_external.Sandbox(
            run_dir=self.run_dir, tools_dir=self.tools, elan_dir=self.elan
        )
        self.assertEqual(sb.writable, ())
        self.assertIsNone(sb.overlay_tree)
        self.assertTrue(sb.tunables)
        self.assertFalse(sb.share_net)
        self.assertTrue(sb.scope)

    def test_is_frozen(self) -> None:
        with self.assertRaises(dataclasses.FrozenInstanceError):
            self.sandbox().tunables = False  # type: ignore[misc]  # pyright: ignore[reportAttributeAccessIssue]


class BwrapArgvTests(FakeToolCase):
    def argv(self, **extra: Any) -> list[str]:
        return audit_external.bwrap_argv(self.sandbox(**extra))

    def test_prefix_and_terminator(self) -> None:
        argv = self.argv()
        self.assertEqual(argv[:4], ["nice", "-n", "10", "bwrap"])
        self.assertEqual(argv[-1], "--")
        self.assertEqual(argv.count("--"), 1)
        for flag in (
            "--unshare-all",
            "--new-session",
            "--die-with-parent",
            "--clearenv",
        ):
            self.assertIn(flag, argv)
        self.assertEqual(flag_values(argv, "--hostname"), [("audit",)])

    def test_options_are_the_argv_without_launcher_and_terminator(self) -> None:
        sb = self.sandbox()
        self.assertEqual(
            audit_external.bwrap_argv(sb),
            ["nice", "-n", "10", "bwrap", *audit_external.bwrap_options(sb), "--"],
        )

    def test_system_binds(self) -> None:
        argv = self.argv()
        ro = flag_values(argv, "--ro-bind")
        self.assertIn(("/usr", "/usr"), ro)
        self.assertIn(("/etc/ld.so.cache", "/etc/ld.so.cache"), ro)
        self.assertIn(("/etc/ssl", "/etc/ssl"), ro)
        self.assertIn(("/etc/alternatives", "/etc/alternatives"), ro)
        self.assertIn((str(self.run_dir), "/w"), ro)
        self.assertIn((str(self.tools), "/tools"), ro)
        self.assertIn((str(self.elan), "/home/audit/.elan"), ro)
        links = flag_values(argv, "--symlink")
        for link in (
            ("usr/bin", "/bin"),
            ("usr/sbin", "/sbin"),
            ("usr/lib", "/lib"),
            ("usr/lib64", "/lib64"),
        ):
            self.assertIn(link, links)
        self.assertIn(("/proc",), flag_values(argv, "--proc"))
        self.assertIn(("/dev",), flag_values(argv, "--dev"))
        self.assertIn(("/home/audit",), flag_values(argv, "--dir"))

    def test_every_tmpfs_has_a_size_limit_before_it(self) -> None:
        argv = self.argv()
        sizes = {}
        for i, a in enumerate(argv):
            if a == "--tmpfs":
                self.assertEqual(argv[i - 2], "--size", argv[i - 2 : i + 2])
                sizes[argv[i + 1]] = int(argv[i - 1])
        self.assertEqual(
            sizes, {"/tmp": 4 * 2**30, "/run": 64 * 2**20, "/var": 64 * 2**20}
        )

    def test_writable_binds_follow_the_read_only_run_dir(self) -> None:
        argv = self.argv(writable=("sol/.lake/build", "exports/solution"))
        ro_at = argv.index(str(self.run_dir))
        self.assertEqual(
            flag_values(argv, "--bind"),
            [
                (f"{self.run_dir}/sol/.lake/build", "/w/sol/.lake/build"),
                (f"{self.run_dir}/exports/solution", "/w/exports/solution"),
            ],
        )
        for i, a in enumerate(argv):
            if a == "--bind":
                self.assertGreater(i, ro_at)

    def test_no_writable_means_no_bind(self) -> None:
        self.assertEqual(flag_values(self.argv(), "--bind"), [])

    def test_overlay(self) -> None:
        argv = self.argv(overlay_tree="sol")
        self.assertEqual(
            flag_values(argv, "--overlay-src"),
            [(f"{self.run_dir}/pristine/.lake/packages",)],
        )
        self.assertEqual(
            flag_values(argv, "--tmp-overlay"), [("/w/sol/.lake/packages",)]
        )
        self.assertEqual(argv.index("--overlay-src") + 2, argv.index("--tmp-overlay"))

    def test_no_overlay_by_default(self) -> None:
        argv = self.argv()
        self.assertNotIn("--overlay-src", argv)
        self.assertNotIn("--tmp-overlay", argv)

    def test_environment_names_no_host_path(self) -> None:
        env = {p[0]: p[1] for p in flag_values(self.argv(), "--setenv")}
        self.assertEqual(
            env,
            {
                "HOME": "/home/audit",
                "PATH": "/home/audit/.elan/bin:/usr/bin:/bin",
                "LANG": "C.UTF-8",
                "GLIBC_TUNABLES": "glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1",
            },
        )
        for value in env.values():
            self.assertNotIn(str(self.tmp), value)

    def test_tunables_off_drops_the_variable(self) -> None:
        argv = self.argv(tunables=False)
        names = [p[0] for p in flag_values(argv, "--setenv")]
        self.assertEqual(names, ["HOME", "PATH", "LANG"])
        self.assertNotIn("GLIBC_TUNABLES", argv)

    def test_network_unshared_unless_asked(self) -> None:
        self.assertNotIn("--share-net", self.argv())
        shared = self.argv(share_net=True)
        self.assertIn("--share-net", shared)
        self.assertGreater(shared.index("--share-net"), shared.index("--unshare-all"))


class RunTests(unittest.TestCase):
    def test_captures_streams_and_exit_code(self) -> None:
        proc = audit_external.run(
            ["sh", "-c", "echo out; echo err >&2; exit 4"], timeout=10
        )
        self.assertEqual((proc.rc, proc.out, proc.err), (4, "out\n", "err\n"))
        self.assertFalse(proc.timed_out)
        self.assertIsNone(proc.signal)
        self.assertIsNone(proc.peak_rss_kb)
        self.assertFalse(proc.oom_killed)
        self.assertEqual(proc.truncated_bytes, 0)

    def test_cwd(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            proc = audit_external.run(["pwd", "-P"], timeout=10, cwd=Path(tmp))
            self.assertEqual(proc.out.strip(), str(Path(tmp).resolve()))

    def wait_gone(self, pid: int) -> bool:
        for _ in range(50):
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                return True
            time.sleep(0.1)
        return False

    def test_timeout_kills_the_whole_process_group(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pidfile = Path(tmp) / "child.pid"
            script = f"sleep 60 & echo $! > {pidfile}; wait"
            proc = audit_external.run(["sh", "-c", script], timeout=1)
            self.assertTrue(proc.timed_out)
            self.assertTrue(self.wait_gone(int(pidfile.read_text())))

    def test_any_exception_kills_the_group_before_propagating(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pidfile = Path(tmp) / "child.pid"
            script = f"sleep 60 & echo $! > {pidfile}; wait"

            def interrupt(child: Any, timeout: float, attach: Any) -> bool:
                for _ in range(100):
                    if pidfile.exists() and pidfile.read_text().strip():
                        break
                    time.sleep(0.05)
                raise KeyboardInterrupt

            with (
                mock.patch.object(audit_external, "_wait", interrupt),
                self.assertRaises(KeyboardInterrupt),
            ):
                audit_external.run(["sh", "-c", script], timeout=30)
            self.assertTrue(self.wait_gone(int(pidfile.read_text())))

    def test_kill_does_not_hang_when_the_child_will_not_reap(self) -> None:
        child = mock.Mock(pid=2**22 + 12345)
        child.wait.side_effect = subprocess.TimeoutExpired("x", 10)
        with mock.patch.object(audit_external.os, "killpg") as killpg:
            audit_external._kill_group(child)
        self.assertEqual(killpg.call_count, 2)
        child.wait.assert_called_once_with(timeout=audit_external.KILL_WAIT)

    def test_signal_death_is_reported(self) -> None:
        proc = audit_external.run(["sh", "-c", "kill -9 $$"], timeout=10)
        self.assertEqual(proc.rc, -9)
        self.assertEqual(proc.signal, 9)
        self.assertFalse(proc.timed_out)

    def test_non_utf8_output_is_replaced_not_raised(self) -> None:
        proc = audit_external.run(["sh", "-c", "printf '\\377'"], timeout=10)
        self.assertEqual(proc.out, "�")

    def test_output_is_bounded_to_head_and_tail(self) -> None:
        with (
            mock.patch.object(audit_external, "HEAD_BYTES", 10),
            mock.patch.object(audit_external, "TAIL_BYTES", 5),
        ):
            proc = audit_external.run(
                ["sh", "-c", "printf 0123456789abcdefghijKLMNO; printf '%s' xyz >&2"],
                timeout=10,
            )
        self.assertEqual(proc.out, "0123456789" + "hijKLMNO"[3:])
        self.assertEqual(proc.truncated_bytes, 25 - 15)
        self.assertEqual(proc.err, "xyz")

    def test_output_exactly_at_the_bound_is_not_truncated(self) -> None:
        with (
            mock.patch.object(audit_external, "HEAD_BYTES", 10),
            mock.patch.object(audit_external, "TAIL_BYTES", 5),
        ):
            proc = audit_external.run(
                ["sh", "-c", "printf 012345678901234"], timeout=10
            )
        self.assertEqual(proc.out, "012345678901234")
        self.assertEqual(proc.truncated_bytes, 0)

    def test_file_writes_are_capped_by_rlimit_fsize(self) -> None:
        with mock.patch.object(audit_external, "FILE_SIZE_LIMIT", 1 << 20):
            proc = audit_external.run(["yes"], timeout=30)
        self.assertNotEqual(proc.rc, 0)
        self.assertFalse(proc.timed_out)
        self.assertEqual(proc.signal, signal.SIGXFSZ)
        # the limit lands just after the spawn, so allow the child a head start
        self.assertLessEqual(len(proc.out) + proc.truncated_bytes, 32 << 20)

    def test_default_file_limit(self) -> None:
        self.assertEqual(audit_external.FILE_SIZE_LIMIT, 16 * 2**30)

    def test_default_bounds(self) -> None:
        self.assertEqual(audit_external.HEAD_BYTES, 8 * 2**20)
        self.assertEqual(audit_external.TAIL_BYTES, 2**20)
        self.assertEqual(audit_external.KILL_WAIT, 10)


class ParseStatsTests(unittest.TestCase):
    def test_peak_in_kib_and_oom_flag(self) -> None:
        self.assertEqual(
            audit_external._parse_stats("peak=322588672\noom=0\n"), (315028, False)
        )
        self.assertEqual(audit_external._parse_stats("peak=2048\noom=3\n"), (2, True))

    def test_missing_or_garbled_fields_are_refused(self) -> None:
        for text in ("", "peak=\noom=0\n", "peak=5\n", "peak=x\noom=0\n", "oom=0\n"):
            with (
                self.subTest(text=text),
                self.assertRaises(audit_external.MeasurementError),
            ):
                audit_external._parse_stats(text)


class StepMemoryTests(unittest.TestCase):
    def test_the_limit_is_what_is_available_less_the_reserve(self) -> None:
        self.assertEqual(audit_external.step_memory_max(100 << 30), 92 << 30)
        self.assertEqual(audit_external.step_memory_max(9 << 30), 1 << 30)

    def test_too_little_memory_is_no_judgment(self) -> None:
        with self.assertRaises(audit_external.MeasurementError) as cm:
            audit_external.step_memory_max((9 << 30) - 1)
        self.assertIn("ran out of resources", str(cm.exception))
        self.assertIn("9215 MiB available", str(cm.exception))

    def refused(self, **available: Any) -> str:
        with (
            mock.patch.object(audit_external, "_mem_available", **available),
            mock.patch.object(audit_external, "run") as run,
            self.assertRaises(audit_external.MeasurementError) as cm,
        ):
            audit_external.run_measured(["true"], label="S0", timeout=5)
        run.assert_not_called()
        return str(cm.exception)

    def test_a_step_without_enough_memory_is_not_started(self) -> None:
        reason = self.refused(return_value=(9 << 30) - 1)
        self.assertIn("ran out of resources", reason)

    def test_unreadable_memory_is_a_measurement_error(self) -> None:
        failure = audit_external.ToolError("/proc/meminfo has no MemAvailable")
        self.assertIn("MemAvailable", self.refused(side_effect=failure))


class RunMeasuredTests(FakeToolCase):
    def setUp(self) -> None:
        super().setUp()
        patcher = mock.patch.object(
            audit_external, "_mem_available", return_value=100 << 30
        )
        self.available = patcher.start()
        self.addCleanup(patcher.stop)

    def captured(self, stats: str | None, **kw: Any) -> tuple[Any, list[str]]:
        seen: list[str] = []

        def fake_run(argv: list[str], **_kw: Any) -> Any:
            seen.extend(argv)
            if stats is not None:
                out = argv[argv.index(audit_external.SCOPE_WRAPPER) + 2]
                Path(out).write_text(stats, encoding="utf-8")
            return audit_external.Proc(0, "o", "e", None, False, None)

        with mock.patch.object(audit_external, "run", fake_run):
            proc = audit_external.run_measured(
                ["echo", "hi"], label="S0", timeout=5, **kw
            )
        return proc, seen

    def exited(self, rc: int) -> Any:
        """A scoped step whose command ended with status `rc`."""

        def fake_run(argv: list[str], **_kw: Any) -> Any:
            out = argv[argv.index(audit_external.SCOPE_WRAPPER) + 2]
            Path(out).write_text("peak=4096\noom=0\n", encoding="utf-8")
            return audit_external.Proc(rc, "", "", None, False, None)

        with mock.patch.object(audit_external, "run", fake_run):
            return audit_external.run_measured(["x"], label="S0", timeout=5)

    def test_a_scoped_status_above_128_is_a_signal(self) -> None:
        for rc, number in ((129, 1), (137, 9), (139, 11), (192, 64)):
            with self.subTest(rc):
                self.assertEqual(self.exited(rc).signal, number)
        for rc in (0, 1, 128, 193):
            with self.subTest(rc):
                self.assertIsNone(self.exited(rc).signal)

    def test_scope_command_line(self) -> None:
        proc, argv = self.captured("peak=4096000\noom=0\n")
        self.assertEqual(
            argv[:15],
            [
                "systemd-run",
                "--user",
                "--scope",
                "--quiet",
                "--expand-environment=no",
                "-p",
                "MemoryAccounting=yes",
                "-p",
                "OOMPolicy=continue",
                "-p",
                "ManagedOOMPreference=omit",
                "-p",
                "MemorySwapMax=0",
                "-p",
                f"MemoryMax={92 << 30}",
            ],
        )
        self.assertRegex(argv[15], rf"^--unit=math-proofs-audit-S0-{os.getpid()}-\d+$")
        self.assertEqual(argv[16:19], ["/bin/sh", "-c", audit_external.SCOPE_WRAPPER])
        self.assertEqual(argv[-2:], ["echo", "hi"])
        self.assertEqual(proc.peak_rss_kb, 4000)
        self.assertFalse(proc.oom_killed)

    def test_unit_names_are_unique_per_call(self) -> None:
        _, first = self.captured("peak=1024\noom=0\n")
        _, second = self.captured("peak=1024\noom=0\n")
        self.assertNotEqual(first[15], second[15])

    def test_a_given_limit_is_used_without_reading_the_memory(self) -> None:
        _, argv = self.captured("peak=1024\noom=0\n", memory_max=5)
        self.assertIn("MemoryMax=5", argv)
        self.available.assert_not_called()

    def test_oom_kill_is_reported(self) -> None:
        proc, _ = self.captured("peak=1024\noom=1\n")
        self.assertTrue(proc.oom_killed)

    def test_stats_file_lives_outside_the_run_dir_and_is_removed(self) -> None:
        _, argv = self.captured("peak=1024\noom=0\n")
        stats = Path(argv[argv.index(audit_external.SCOPE_WRAPPER) + 2])
        self.assertFalse(stats.exists())
        self.assertNotIn(self.run_dir, stats.parents)

    def test_no_stats_is_a_measurement_error(self) -> None:
        with self.assertRaises(audit_external.MeasurementError):
            self.captured(None)

    def timed_out_beside(self, pid: int) -> Any:
        """A step that timed out, where `pid` stands for its child."""

        def fake_run(_argv: list[str], **kw: Any) -> Any:
            kw["attach"].before_kill(pid)
            return audit_external.Proc(-9, "", "", None, True, 9)

        with mock.patch.object(audit_external, "run", fake_run):
            return audit_external.run_measured(["true"], label="S0", timeout=5)

    def test_a_timeout_outside_the_step_scope_records_no_peak(self) -> None:
        # this test's own cgroup is not the step's scope
        proc = self.timed_out_beside(os.getpid())
        self.assertTrue(proc.timed_out)
        self.assertIsNone(proc.peak_rss_kb)
        self.assertFalse(proc.oom_killed)

    def test_a_timeout_whose_figures_cannot_be_read_stays_a_timeout(self) -> None:
        proc = self.timed_out_beside(2**31 - 1)  # above any pid_max
        self.assertTrue(proc.timed_out)
        self.assertIsNone(proc.peak_rss_kb)

    def test_a_timeout_records_the_late_figures(self) -> None:
        with mock.patch.object(
            audit_external, "_scope_stats", return_value="peak=2048\noom=1\n"
        ):
            proc = self.timed_out_beside(os.getpid())
        self.assertEqual((proc.peak_rss_kb, proc.oom_killed), (2, True))

    def test_the_late_figures_count_kills_not_times_at_the_limit(self) -> None:
        files = {
            "cgroup": "0::/user.slice/u.scope\n",
            "memory.events": "low 0\nhigh 0\nmax 9\noom 3\noom_kill 1\n",
            "memory.peak": "4096\n",
        }
        with mock.patch.object(
            Path, "read_text", autospec=True, side_effect=lambda p, **_: files[p.name]
        ):
            stats = audit_external._scope_stats(1, "u")
        self.assertEqual(stats, "peak=4096\noom=1\n")

    def test_label_must_be_a_plain_word(self) -> None:
        with self.assertRaises(ValueError):
            audit_external.run_measured(["true"], label="a b", timeout=5)

    def test_failing_systemd_run_is_a_measurement_error(self) -> None:
        write_exec(self.bin / "systemd-run", "#!/bin/sh\necho no bus >&2\nexit 1\n")
        with self.assertRaises(audit_external.MeasurementError) as cm:
            audit_external.run_measured(["true"], label="S0", timeout=10)
        self.assertIn("no bus", str(cm.exception))

    def test_missing_systemd_run_is_a_measurement_error(self) -> None:
        with (
            mock.patch.dict(os.environ, {"PATH": str(self.bin)}),
            self.assertRaises(audit_external.MeasurementError) as cm,
        ):
            audit_external.run_measured(["true"], label="S0", timeout=10)
        self.assertIn("systemd-run", str(cm.exception))

    def test_without_scope_nothing_is_measured(self) -> None:
        proc = audit_external.run_measured(
            ["sh", "-c", "exit 2"], label=None, timeout=10
        )
        self.assertEqual(proc.rc, 2)
        self.assertIsNone(proc.peak_rss_kb)
        self.assertFalse(proc.oom_killed)


@unittest.skipUnless(
    scope_works(),
    "systemd-run --user --scope: no working user scope on this machine",
)
class RealScopeTests(unittest.TestCase):
    def test_peak_memory_and_exit_code_come_from_the_host_cgroup(self) -> None:
        code = "b = bytearray(b'x' * (64 << 20)); raise SystemExit(5)"
        proc = audit_external.run_measured(
            [sys.executable, "-c", code],
            label="T3",
            timeout=60,
            memory_max=512 << 20,
        )
        self.assertEqual(proc.rc, 5)
        assert proc.peak_rss_kb is not None
        self.assertGreaterEqual(proc.peak_rss_kb, 60 * 1024)
        self.assertFalse(proc.oom_killed)

    def test_the_scope_has_the_limit_no_swap_and_no_group_kill(self) -> None:
        # systemd may only warn about a property it does not know, so read them back;
        # memory.oom.group is 0 under OOMPolicy=stop too, so ask systemd for the policy
        script = (
            "cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); "
            'cat "$cg/memory.max" "$cg/memory.swap.max" "$cg/memory.oom.group"; '
            'systemctl --user show -p OOMPolicy --value "$(basename "$cg")"; '
            'systemctl --user show -p ManagedOOMPreference --value "$(basename "$cg")"'
        )
        proc = audit_external.run_measured(
            ["sh", "-c", script], label="T3", timeout=60, memory_max=256 << 20
        )
        limits = [str(256 << 20), "0", "0"]
        self.assertEqual(proc.out.split(), [*limits, "continue", "omit"])

    def test_a_step_runs_below_a_unit_the_pressure_check_asks_about(self) -> None:
        proc = audit_external.run_measured(
            ["cat", "/proc/self/cgroup"],
            label="T3",
            timeout=60,
            memory_max=256 << 20,
        )
        self.assertIn(f"/user@{os.getuid()}.service/app.slice/", proc.out, proc.err)

    def test_arguments_reach_the_step_unexpanded(self) -> None:
        words = ["a ${HOME} b", "$HOME"]
        proc = audit_external.run_measured(
            ["printf", "%s\\n", *words], label="T3", timeout=60, memory_max=256 << 20
        )
        self.assertEqual(proc.out.splitlines(), words)

    def test_a_passed_descriptor_reaches_the_step(self) -> None:
        with tempfile.TemporaryFile() as passed:
            passed.write(b"through the scope\n")
            passed.seek(0)
            proc = audit_external.run_measured(
                ["cat", f"/dev/fd/{passed.fileno()}"],
                label="T3",
                timeout=60,
                pass_fds=(passed.fileno(),),
                memory_max=256 << 20,
            )
        self.assertEqual((proc.rc, proc.out), (0, "through the scope\n"), proc.err)

    def assert_killed_for_memory(self, argv: list[str]) -> Any:
        proc = audit_external.run_measured(
            argv, label="T3", timeout=60, memory_max=64 << 20
        )
        self.assertTrue(proc.oom_killed)
        assert proc.peak_rss_kb is not None
        self.assertTrue(1 <= proc.peak_rss_kb <= 64 * 1024, proc.peak_rss_kb)
        reason = audit_external._not_run_reason(proc)
        self.assertEqual(reason, "ran out of resources: out of memory")
        return proc

    def test_a_killed_child_is_seen_when_the_step_exits_0(self) -> None:
        script = f"{shlex.join(OVER_THE_LIMIT)}; exit 0"
        proc = self.assert_killed_for_memory(["/bin/sh", "-c", script])
        self.assertEqual(proc.rc, 0)

    def test_the_step_itself_killed_for_memory(self) -> None:
        proc = self.assert_killed_for_memory(OVER_THE_LIMIT)
        self.assertEqual(proc.rc, 128 + 9)

    def test_a_timeout_records_the_peak(self) -> None:
        proc = audit_external.run_measured(
            ["sleep", "30"], label="T3", timeout=1, memory_max=256 << 20
        )
        self.assertTrue(proc.timed_out)
        assert proc.peak_rss_kb is not None
        self.assertGreater(proc.peak_rss_kb, 0)


@unittest.skipUnless(
    scope_works(),
    "systemd-run --user --scope: no working user scope on this machine",
)
class RealScopeVerdictTests(unittest.TestCase):
    """R4: a real kill and a real timeout, carried to the check's verdict."""

    def setUp(self) -> None:
        if not real_bwrap_available():
            if "CI" in os.environ:
                self.fail("bwrap is required under CI=true")
            self.skipTest("bwrap is not installed")
        guard_hang(self, 60)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.run_dir = root / "run"
        for path in (self.run_dir, root / "tools", root / "elan"):
            path.mkdir()
        self.sandbox = audit_external.Sandbox(
            run_dir=self.run_dir,
            tools_dir=root / "tools",
            elan_dir=root / "elan",
        )

    def verdict(self, cmd: list[str], memory_max: int, timeout: float) -> Any:
        """The result of a check whose one step runs `cmd`."""
        sandbox = dataclasses.replace(self.sandbox, memory_max=memory_max)
        step = audit_external.Step("t4", (), timeout)

        def rules(_ctx: Any, _counts: dict[str, int], evidence: Any) -> str:
            audit_external._run_step(cmd, "/w", sandbox, step, evidence)
            return ""

        ctx: Any = types.SimpleNamespace(run_dir=self.run_dir)
        return audit_external._run_check(ctx, ("T4", "one real step"), rules)

    def assert_out_of_resources(self, result: Any, how: str) -> None:
        self.assertEqual(result.status, "error", result.reason)
        self.assertIn(f"t4: ran out of resources: {how}", result.reason)
        assert result.peak_rss_kb is not None
        self.assertGreater(result.peak_rss_kb, 0)

    def test_a_step_killed_for_memory_makes_its_check_an_error(self) -> None:
        cmd = ["python3", "-c", "b = bytearray(200 << 20)"]
        result = self.verdict(cmd, 64 << 20, 60)
        self.assert_out_of_resources(result, "out of memory")

    def test_a_timed_out_step_makes_its_check_an_error(self) -> None:
        result = self.verdict(["sleep", "30"], 256 << 20, 3)
        self.assert_out_of_resources(result, "timed out")


class OutOfResourcesTests(unittest.TestCase):
    def reason(self, rc: int = 0, **kw: Any) -> str | None:
        fields: dict[str, Any] = {"timed_out": False, "signal": None, **kw}
        proc = audit_external.Proc(rc, "", "", None, **fields)
        return audit_external._not_run_reason(proc)

    def test_a_timeout(self) -> None:
        self.assertEqual(
            self.reason(-9, timed_out=True, signal=9, oom_killed=True),
            "ran out of resources: timed out",
        )

    def test_an_out_of_memory_kill_under_a_clean_exit(self) -> None:
        self.assertEqual(
            self.reason(0, oom_killed=True), "ran out of resources: out of memory"
        )

    def test_a_signal_without_an_out_of_memory_kill(self) -> None:
        self.assertEqual(self.reason(-11, signal=11), "killed (signal 11)")

    def test_a_clean_exit(self) -> None:
        self.assertIsNone(self.reason(0))

    def hooked(self, argv: list[str], timeout: float) -> list[str]:
        """The child's state at each `before_kill` call of one `run`."""
        states: list[str] = []

        def look(pid: int) -> None:
            status = Path(f"/proc/{pid}/status").read_text(encoding="ascii")
            states.append(status.split("State:")[1].split()[0])

        attach = audit_external.Attach(before_kill=look)
        audit_external.run(argv, timeout=timeout, attach=attach)
        return states

    def test_before_kill_sees_the_timed_out_child_alive(self) -> None:
        states = self.hooked(["sleep", "30"], 1)
        self.assertEqual(len(states), 1)
        self.assertNotIn(states[0], ("Z", "X"))

    def test_before_kill_is_not_called_for_a_child_that_exits(self) -> None:
        self.assertEqual(self.hooked(["true"], 10), [])


class RunSandboxedTests(FakeToolCase):
    def run_in(self, cmd: list[str], **kw: Any) -> Any:
        return audit_external.run_sandboxed(
            cmd,
            cwd_inside="/w",
            sandbox=self.sandbox(**kw),
            timeout=30,
            label="T3",
        )

    def test_exit_code_and_streams(self) -> None:
        proc = self.run_in(["sh", "-c", "echo hi; echo oops >&2; exit 3"])
        self.assertEqual((proc.rc, proc.out, proc.err), (3, "hi\n", "oops\n"))
        self.assertTrue(proc.started)
        self.assertIsNone(proc.peak_rss_kb)

    def test_stderr_without_trailing_newline_is_kept_exactly(self) -> None:
        self.assertEqual(self.run_in(["sh", "-c", "printf partial >&2"]).err, "partial")

    def test_ready_line_is_stripped_only_once_and_only_at_the_start(self) -> None:
        proc = self.run_in(["sh", "-c", f"echo {audit_external.READY_LINE}"])
        self.assertEqual(proc.out, audit_external.READY_LINE + "\n")

    def test_sandbox_that_never_started_is_reported(self) -> None:
        os.environ["FAKE_BWRAP_FAIL"] = "1"
        proc = self.run_in(["true"])
        self.assertFalse(proc.started)
        self.assertEqual(proc.out, "")

    def test_options_travel_in_an_args_fd_not_in_argv(self) -> None:
        log = self.tmp / "bwrap.log"
        os.environ["FAKE_LOG"] = str(log)
        self.run_in(["true"], writable=("sol/.lake/build",))
        argv_part, _, fd_part = log.read_text().partition("=====\n")
        self.assertTrue(argv_part.startswith("--args\n"))
        self.assertNotIn("--unshare-all", argv_part)
        self.assertNotIn(str(self.run_dir), argv_part)
        self.assertNotIn(str(self.tmp), argv_part)
        self.assertIn("--unshare-all", fd_part)
        self.assertIn(f"{self.run_dir}/sol/.lake/build", fd_part)

    def test_exit_code_above_128_is_read_as_a_signal(self) -> None:
        self.assertEqual(self.run_in(["sh", "-c", "exit 137"]).signal, 9)
        self.assertEqual(self.run_in(["sh", "-c", "exit 129"]).signal, 1)
        self.assertEqual(self.run_in(["sh", "-c", "exit 192"]).signal, 64)

    def test_exit_codes_outside_the_signal_range_are_not_signals(self) -> None:
        for code in (0, 3, 128, 193, 255):
            with self.subTest(code=code):
                self.assertIsNone(self.run_in(["sh", "-c", f"exit {code}"]).signal)

    def test_a_sandbox_that_never_started_has_no_signal(self) -> None:
        os.environ["FAKE_BWRAP_FAIL"] = "1"
        self.assertIsNone(self.run_in(["true"]).signal)

    def test_options_over_the_pipe_capacity_do_not_deadlock(self) -> None:
        guard_hang(self, 20)
        log = self.tmp / "bwrap.log"
        os.environ["FAKE_LOG"] = str(log)
        entries = tuple(f"d/{i:05d}-{'x' * 40}" for i in range(2000))
        proc = self.run_in(["true"], writable=entries)
        self.assertEqual(proc.rc, 0, proc.err)
        self.assertTrue(proc.started)
        _, _, fd_part = log.read_text().partition("=====\n")
        self.assertGreater(len(fd_part), 1 << 17)
        self.assertIn(f"/w/{entries[-1]}", fd_part)

    def test_chdir_is_an_option(self) -> None:
        launch = audit_external.sandboxed(
            ["true"], cwd_inside="/w/pristine", sandbox=self.sandbox()
        )
        at = launch.options.index("--chdir")
        self.assertEqual(launch.options[at + 1], "/w/pristine")
        self.assertNotIn("--", launch.options)

    def test_command_is_the_ready_wrapper_with_no_host_path(self) -> None:
        launch = audit_external.sandboxed(
            ["true"], cwd_inside="/w", sandbox=self.sandbox()
        )
        self.assertEqual(launch.cmd[:2], ["/bin/sh", "-c"])
        self.assertEqual(launch.cmd[-1], "true")
        self.assertNotIn(str(self.tmp), " ".join(launch.cmd))

    def test_scope_failure_is_raised_not_swallowed(self) -> None:
        with (
            mock.patch.object(audit_external, "_mem_available", return_value=9 << 30),
            mock.patch.dict(os.environ, {"PATH": str(self.bin)}),
            self.assertRaises(audit_external.MeasurementError) as cm,
        ):
            self.run_in(["true"], scope=True)
        self.assertIn("systemd-run", str(cm.exception))


class S0Tests(FakeToolCase):
    def setUp(self) -> None:
        super().setUp()
        guard_hang(self, 90)
        self.log = self.tmp / "bwrap.log"
        os.environ["FAKE_LOG"] = str(self.log)
        self.sock = self.tmp / "docker.sock"
        self.ctx = self.context()

    def context(self, **extra: Any) -> Any:
        kw: dict[str, Any] = {
            "sandbox": self.sandbox(),
            "docker_sock": str(self.sock),
        }
        kw.update(extra)
        return audit_external.S0Context(**kw)

    def failing(self, **env: str) -> Any:
        with mock.patch.dict(os.environ, env):
            return audit_external.check_s0(self.ctx)

    def test_passes_when_every_probe_has_the_right_outcome(self) -> None:
        result = audit_external.check_s0(self.ctx)
        self.assertEqual(result.status, "pass", result.detail)
        self.assertEqual(result.id, "S0")
        self.assertIsInstance(result, audit_external.CheckResult)
        self.assertEqual(result.reason, "")
        self.assertGreaterEqual(result.seconds, 0)

    def test_probes_run_under_the_full_wrapper_with_tunables(self) -> None:
        audit_external.check_s0(self.ctx)
        text = self.log.read_text()
        self.assertIn("--unshare-all", text)
        self.assertIn("GLIBC_TUNABLES", text)
        self.assertNotIn("--share-net", text)
        self.assertIn("/w/pristine", text)

    def test_network_open_inside_fails(self) -> None:
        result = self.failing(FAKE_CURL_INSIDE="0")
        self.assertEqual(result.status, "fail")
        self.assertIn("inside", result.detail)

    def test_wrong_curl_code_inside_fails(self) -> None:
        self.assertEqual(self.failing(FAKE_CURL_INSIDE="6").status, "fail")

    def test_no_network_outside_fails_the_positive_control(self) -> None:
        result = self.failing(FAKE_CURL_OUTSIDE="7")
        self.assertEqual(result.status, "fail")
        self.assertIn("outside", result.detail)

    def test_abstract_connect_failing_outside_fails(self) -> None:
        with mock.patch.object(
            audit_external, "_connect_abstract", side_effect=OSError("refused")
        ):
            result = audit_external.check_s0(self.ctx)
        self.assertEqual(result.status, "fail")
        self.assertIn("abstract", result.detail)

    def test_abstract_connect_succeeding_inside_fails(self) -> None:
        result = self.failing(FAKE_PY_RC="0")
        self.assertEqual(result.status, "fail")
        self.assertIn("abstract", result.detail)

    def test_abstract_connect_really_reaches_the_listener_outside(self) -> None:
        with audit_external._listen_abstract("\0math-proofs-audit-test"):
            audit_external._connect_abstract("\0math-proofs-audit-test")
        with self.assertRaises(OSError):
            audit_external._connect_abstract("\0math-proofs-audit-test")

    def test_inside_client_names_the_pid_listener(self) -> None:
        audit_external.check_s0(self.ctx)
        text = self.log.read_text()
        self.assertIn(f"math-proofs-audit-{os.getpid()}", text)
        self.assertIn("-I", text)

    def test_lake_failure_inside_fails(self) -> None:
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            result = self.failing(FAKE_LAKE_RC="1")
        self.assertEqual(result.status, "fail")
        self.assertEqual(
            result.detail, "lake --version failed inside the sandbox (rc 1)"
        )
        self.assertIn("lake --version stderr: ''", err.getvalue())

    def test_lake_stderr_goes_to_the_terminal_and_never_to_the_result(self) -> None:
        # S0's text is published, and elan quotes the audited lean-toolchain in its errors
        text = "BEGIN" + "x" * 400 + "\x1b[31m\nerror: could not write settings.toml\n"
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            result = self.failing(FAKE_LAKE_RC="1", FAKE_LAKE_ERR=text)
        shown = err.getvalue()
        self.assertIn("error: could not write settings.toml", shown)
        self.assertNotIn("BEGIN", shown)
        self.assertNotIn("\x1b", shown)
        for field in (result.detail, result.reason, result.log):
            self.assertNotIn("settings.toml", field or "")

    def test_a_passing_lake_prints_nothing(self) -> None:
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertEqual(self.failing(FAKE_LAKE_ERR="warning").status, "pass")
        self.assertEqual(err.getvalue(), "")

    def test_which_git_failing_inside_fails(self) -> None:
        result = self.failing(FAKE_WHICH_RC="1")
        self.assertEqual(result.status, "fail")
        self.assertIn("which git", result.detail)

    def test_which_missing_inside_is_an_error(self) -> None:
        result = self.failing(FAKE_WHICH_RC="127")
        self.assertEqual(result.status, "error")
        self.assertIn("which", result.reason)

    def test_which_git_runs_inside_the_sandbox(self) -> None:
        audit_external.check_s0(self.ctx)
        self.assertIn("which\ngit", self.log.read_text())

    def test_docker_socket_present_fails(self) -> None:
        self.sock.write_text("")
        result = audit_external.check_s0(self.ctx)
        self.assertEqual(result.status, "fail")
        self.assertIn("docker.sock", result.detail)

    def test_wrong_hostname_fails(self) -> None:
        result = self.failing(FAKE_UNAME_OUT="claude")
        self.assertEqual(result.status, "fail")
        self.assertIn("uname", result.detail)

    def test_extra_environment_variable_fails(self) -> None:
        result = self.failing(FAKE_ENV_EXTRA="SECRET=1")
        self.assertEqual(result.status, "fail")
        self.assertIn("environment", result.detail)

    def test_missing_environment_variable_fails(self) -> None:
        write_exec(self.bin / "env", FAKE_ENV.replace("GLIBC_TUNABLES=x ", ""))
        self.assertEqual(audit_external.check_s0(self.ctx).status, "fail")

    def test_missing_probe_binary_is_an_error(self) -> None:
        (self.bin / "curl").unlink()
        nice_dir = self.tmp / "nice-only"
        nice_dir.mkdir()
        real_nice = shutil.which("nice")
        assert real_nice is not None
        (nice_dir / "nice").symlink_to(real_nice)
        with mock.patch.dict(os.environ, {"PATH": f"{self.bin}{os.pathsep}{nice_dir}"}):
            result = audit_external.check_s0(self.ctx)
        self.assertEqual(result.status, "error")
        self.assertIn("curl", result.reason)

    def test_missing_bwrap_is_an_error(self) -> None:
        (self.bin / "bwrap").unlink()
        write_exec(self.bin / "nice", '#!/bin/sh\nshift 2\nexec "$@"\n')
        with mock.patch.dict(os.environ, {"PATH": str(self.bin)}):
            result = audit_external.check_s0(self.ctx)
        self.assertEqual(result.status, "error")
        self.assertIn("bwrap", result.reason)

    def test_missing_systemd_run_is_an_error_when_scope_is_on(self) -> None:
        ctx = self.context(sandbox=self.sandbox(scope=True))
        nice_dir = self.tmp / "nice-only"
        nice_dir.mkdir()
        real_nice = shutil.which("nice")
        assert real_nice is not None
        (nice_dir / "nice").symlink_to(real_nice)
        with mock.patch.dict(os.environ, {"PATH": f"{self.bin}{os.pathsep}{nice_dir}"}):
            result = audit_external.check_s0(ctx)
        self.assertEqual(result.status, "error")
        self.assertIn("systemd-run", result.reason)

    def test_timeout_is_an_error(self) -> None:
        write_exec(self.bin / "lake", "#!/bin/sh\nsleep 30\n")
        result = audit_external.check_s0(self.context(probe_timeout=1))
        self.assertEqual(result.status, "error")
        self.assertIn("timed out", result.reason)

    def test_sandbox_that_never_started_is_an_error_not_a_pass(self) -> None:
        os.environ["FAKE_BWRAP_FAIL"] = "1"
        result = audit_external.check_s0(self.ctx)
        self.assertEqual(result.status, "error")
        self.assertIn("did not start", result.reason)
        self.assertNotIn("docker.sock", result.detail)

    def test_a_failure_wins_over_a_later_error_and_both_are_kept(self) -> None:
        write_exec(self.bin / "lake", "#!/bin/sh\nsleep 30\n")
        os.environ["FAKE_CURL_INSIDE"] = "0"
        result = audit_external.check_s0(self.context(probe_timeout=1))
        self.assertEqual(result.status, "fail")
        self.assertIn("network inside", result.detail)
        self.assertIn("timed out", result.detail)
        self.assertIn("network inside", result.reason)

    def test_a_failure_before_an_error_in_the_same_probe_survives(self) -> None:
        os.environ["FAKE_CURL_OUTSIDE"] = "7"
        os.environ["FAKE_BWRAP_FAIL"] = "1"
        result = audit_external.check_s0(self.ctx)
        self.assertEqual(result.status, "fail")
        self.assertIn("outside the sandbox did not answer", result.detail)
        self.assertIn("did not start", result.detail)

    def test_log_entries_are_shell_quoted(self) -> None:
        result = audit_external.check_s0(self.ctx)
        quoted = shlex.join(
            ["/bin/sh", "-c", '[ -e "$1" ] || [ -h "$1" ]', "sh", str(self.sock)]
        )
        self.assertIn(f"{quoted} -> rc 1", result.log)

    def test_scope_mechanism_needs_a_nonzero_peak(self) -> None:
        probes = audit_external._S0Run(self.context(sandbox=self.sandbox(scope=True)))
        ok = audit_external.Proc(0, "", "", 8192, False, None)
        with mock.patch.object(audit_external, "run_measured", return_value=ok):
            probes.scope_mechanism()
        for peak in (0, None):
            bad = audit_external.Proc(0, "", "", peak, False, None)
            with (
                self.subTest(peak=peak),
                mock.patch.object(audit_external, "run_measured", return_value=bad),
                self.assertRaises(audit_external.ProbeError),
            ):
                probes.scope_mechanism()

    def test_a_probe_that_ran_out_is_no_outcome(self) -> None:
        # exit 137 from the docker.sock probe would read as "not present"
        rows = {
            r"ran out of resources: timed out": {"timed_out": True, "signal": 9},
            r"ran out of resources: out of memory": {"oom_killed": True},
            r"killed \(signal 9\)": {"signal": 9},
        }
        for reason, fields in rows.items():
            probes = audit_external._S0Run(self.ctx)
            proc = audit_external.Proc(137, "", "", 8192, False, None)
            proc = dataclasses.replace(proc, **fields)
            with (
                self.subTest(reason),
                mock.patch.object(audit_external, "run_sandboxed", return_value=proc),
            ):
                with self.assertRaisesRegex(audit_external.ProbeError, reason):
                    probes.docker_socket()
                self.assertEqual((probes.failures, probes.rss), ([], [8192]))

    def test_a_scope_allocation_that_ran_out_is_no_positive_control(self) -> None:
        probes = audit_external._S0Run(self.context(sandbox=self.sandbox(scope=True)))
        for reason, fields in (
            ("timed out", {"timed_out": True}),
            ("out of memory", {"oom_killed": True}),
        ):
            proc = audit_external.Proc(0, "", "", 8192, False, None)
            proc = dataclasses.replace(proc, **fields)
            with (
                self.subTest(reason),
                mock.patch.object(audit_external, "run_measured", return_value=proc),
                self.assertRaisesRegex(audit_external.ProbeError, reason),
            ):
                probes.scope_mechanism()

    def test_a_scope_allocation_that_segfaults_is_no_positive_control(self) -> None:
        probes = audit_external._S0Run(self.context(sandbox=self.sandbox(scope=True)))

        def fake_run(argv: list[str], **_kw: Any) -> Any:
            out = argv[argv.index(audit_external.SCOPE_WRAPPER) + 2]
            Path(out).write_text("peak=8388608\noom=0\n", encoding="utf-8")
            return audit_external.Proc(139, "", "", None, False, None)

        with (
            mock.patch.object(audit_external, "run", fake_run),
            mock.patch.object(audit_external, "_mem_available", return_value=100 << 30),
            self.assertRaisesRegex(audit_external.ProbeError, r"killed \(signal 11\)"),
        ):
            probes.scope_mechanism()
        self.assertEqual(probes.rss, [8192])

    def test_scope_mechanism_is_skipped_without_scope(self) -> None:
        probes = audit_external._S0Run(self.ctx)
        with mock.patch.object(audit_external, "run_measured") as measured:
            probes.scope_mechanism()
        measured.assert_not_called()


@unittest.skipUnless(
    scope_works(),
    "systemd-run --user --scope: no working user scope on this machine",
)
class ScopedRunSandboxedTests(FakeToolCase):
    def test_production_path_measures_the_host_cgroup(self) -> None:
        code = "b = bytearray(b'x' * (64 << 20))"
        with mock.patch.object(audit_external, "_mem_available", return_value=9 << 30):
            proc = audit_external.run_sandboxed(
                [sys.executable, "-c", code],
                cwd_inside="/w",
                sandbox=self.sandbox(scope=True),
                timeout=60,
                label="T3",
            )
        self.assertTrue(proc.started)
        self.assertEqual(proc.rc, 0, proc.err)
        assert proc.peak_rss_kb is not None
        self.assertGreaterEqual(proc.peak_rss_kb, 60 * 1024)


def real_bwrap_available() -> bool:
    return shutil.which("bwrap") is not None


def require_sandbox() -> None:
    """Skip a test of the real tools without bwrap or a user scope; under CI their
    absence is a failure, so that the tests cannot skip unseen."""
    if real_bwrap_available() and scope_works():
        return
    if "CI" in os.environ:
        raise AssertionError("bwrap and a user scope are required under CI=true")
    raise unittest.SkipTest("bwrap or a systemd user scope is not available")


class RealBwrapS0Tests(unittest.TestCase):
    """Real check_s0 under real bwrap (no scope). Skips locally without bwrap; CI must have it."""

    def setUp(self) -> None:
        if not real_bwrap_available():
            if "CI" in os.environ:
                self.fail("bwrap is required under CI=true")
            self.skipTest("bwrap is not installed")
        guard_hang(self, 180)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.run_dir = self.tmp / "run"
        (self.run_dir / "pristine").mkdir(parents=True)
        (self.run_dir / "pristine" / "lean-toolchain").write_text(
            "leanprover/lean4:v4.34.1\n"
        )
        self.tools = self.tmp / "tools"
        self.tools.mkdir()
        self.elan = self.tmp / "elan"
        (self.elan / "bin").mkdir(parents=True)
        write_exec(self.elan / "bin" / "lake", "#!/bin/sh\nexit 0\n")
        self.sandbox = audit_external.Sandbox(
            run_dir=self.run_dir,
            tools_dir=self.tools,
            elan_dir=self.elan,
            scope=False,
        )

    def test_s0_passes_and_pid1_cmdline_holds_no_host_path(self) -> None:
        result = audit_external.check_s0(audit_external.S0Context(sandbox=self.sandbox))
        self.assertEqual(result.status, "pass", result.detail + result.log)
        proc = audit_external.run_sandboxed(
            ["cat", "/proc/1/cmdline"],
            cwd_inside="/w",
            sandbox=self.sandbox,
            timeout=60,
            label="T3",
        )
        self.assertEqual(proc.rc, 0, proc.err)
        self.assertIn("--args", proc.out)
        self.assertNotIn(str(self.run_dir), proc.out)
        self.assertNotIn(str(self.tmp), proc.out)

    def test_a_killed_command_reports_its_signal(self) -> None:
        proc = audit_external.run_sandboxed(
            ["python3", "-c", "import os; os.kill(os.getpid(), 9)"],
            cwd_inside="/w",
            sandbox=self.sandbox,
            timeout=60,
            label="T3",
        )
        self.assertTrue(proc.started)
        self.assertEqual(proc.signal, 9, (proc.rc, proc.err))


# ---------------------------------------------------------------------------
# Task 4: workspace setup and pinned tool builds (R2, R8, R14)
# ---------------------------------------------------------------------------

FAKE_GIT = """#!/bin/sh
# Fake git: log argv and the git environment, emulate clone, checkout, rev-parse, apply.
{
  printf 'CALL %s\\n' "$*"
  printf 'ENV [%s][%s][%s][%s][%s]\\n' "$GIT_DIR" "$GIT_WORK_TREE" "$GIT_COMMON_DIR" \\
    "$GIT_INDEX_FILE" "$GIT_LFS_SKIP_SMUDGE"
} >> "$FAKE_GIT_LOG"
dir=.
if [ "$1" = "-C" ]; then dir="$2"; shift 2; fi
case "$1" in
  clone)
    for last; do :; done
    mkdir -p "$last/.git"
    tree="$FAKE_GIT_TREES/$(basename "$last")"
    if [ -d "$tree" ]; then cp -R "$tree"/. "$last"/; fi
    ;;
  checkout)
    for last; do :; done
    printf '%s\\n' "$last" > "$dir/.git/fake_head"
    ;;
  rev-parse)
    if [ -n "$FAKE_GIT_HEAD" ]; then printf '%s\\n' "$FAKE_GIT_HEAD"; else cat "$dir/.git/fake_head"; fi
    ;;
  apply)
    for last; do :; done
    printf 'PATCH %s\\n' "$(sha256sum < "$last" | cut -d' ' -f1)" >> "$FAKE_GIT_LOG"
    exit "${FAKE_GIT_APPLY_RC:-0}"
    ;;
esac
exit "${FAKE_GIT_RC:-0}"
"""
FAKE_LAKE_WORKSPACE = """#!/bin/sh
printf 'LAKE %s :: %s\\n' "$PWD" "$*" >> "$FAKE_LAKE_LOG"
if [ "$3" = build ] && [ -n "$FAKE_BUILD_BIN" ]; then
  mkdir -p "$(dirname "$FAKE_BUILD_BIN")"
  printf 'built-%s\\n' "$FAKE_BUILD_TAG" > "$FAKE_BUILD_BIN"
fi
exit "${FAKE_LAKE_RC:-0}"
"""
BEAL_TOOLCHAIN = "leanprover/lean4:v4.34.1"
TOOLCHAIN_DIR = "leanprover--lean4---v4.34.1"
SRC_COMMIT = "d8a83e95f2784780115951f4e26343f0de305676"
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")


def expected_lakefile(
    cfg: Any, lib: str, glob: str | None = None, roots: list[str] | None = None
) -> dict[str, Any]:
    entry: dict[str, Any] = {"name": lib}
    if roots is not None:
        entry["roots"] = roots
    if glob is not None:
        entry["globs"] = [glob]
    return {
        "name": "audit",
        "defaultTargets": [lib],
        "leanOptions": {"autoImplicit": False},
        "require": [
            {
                "name": "mathlib",
                "git": "https://github.com/leanprover-community/mathlib4",
                "rev": cfg.mathlib_rev,
            }
        ],
        "lean_lib": [entry],
    }


class WorkspaceCase(FakeToolCase):
    """Fake git and lake, a cache root and a Ctx over the real Beal config and pins."""

    def setUp(self) -> None:
        super().setUp()
        write_exec(self.bin / "git", FAKE_GIT)
        write_exec(self.bin / "lake", FAKE_LAKE_WORKSPACE)
        self.git_log = self.tmp / "git.log"
        self.lake_log = self.tmp / "lake.log"
        self.trees = self.tmp / "trees"
        self.trees.mkdir()
        self.cache = self.tmp / "cache"
        os.environ["FAKE_GIT_LOG"] = str(self.git_log)
        os.environ["FAKE_LAKE_LOG"] = str(self.lake_log)
        os.environ["FAKE_GIT_TREES"] = str(self.trees)
        for name in (
            "FAKE_GIT_HEAD",
            "FAKE_GIT_RC",
            "FAKE_GIT_APPLY_RC",
            "FAKE_BUILD_BIN",
        ):
            os.environ.pop(name, None)
        # a parent shell's git environment must never reach a call
        for name in GIT_VARS:
            os.environ[name] = "/nonexistent-git-env"
        # Sanity.lean is added to the repo by a later task; tests that need it supply one
        self.cfg = dataclasses.replace(
            audit_external.load_config(AUDIT_JSON), sanity=None
        )
        self.pins = audit_external.load_tools(TOOLS_JSON, BEAL_TOOLCHAIN)

    def ctx(self, **extra: Any) -> Any:
        kw: dict[str, Any] = {
            "cfg": self.cfg,
            "run_dir": self.run_dir,
            "cache_root": self.cache,
            "tools": {},
            "closure": {},
            "results": [],
            "jobs": None,
            "timeout_scale": 1.0,
            "pins": self.pins,
            "repo_root": REPO_ROOT,
            "elan_dir": self.elan,
            "scope": False,
            "lean_packages": PACKAGES,
        }
        kw.update(extra)
        ctx = audit_external.Ctx(**kw)
        # an unreadable file is the check's own failure to report, not the helper's
        with contextlib.suppress(audit_external.SetupError):
            audit_external.freeze_inputs(ctx)
        return ctx

    def git_calls(self) -> list[str]:
        if not self.git_log.exists():
            return []
        return [
            line[5:]
            for line in self.git_log.read_text().splitlines()
            if line.startswith("CALL ")
        ]

    def lake_calls(self) -> list[str]:
        if not self.lake_log.exists():
            return []
        return self.lake_log.read_text().splitlines()

    def tree(self, basename: str, files: dict[str, str]) -> None:
        for rel, text in files.items():
            path = self.trees / basename / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")


class NewRunDirTests(WorkspaceCase):
    def test_layout_under_audit_runs_family_utc_stamp(self) -> None:
        when = datetime.datetime(2026, 12, 17, 1, 2, 3, tzinfo=datetime.timezone.utc)
        path = audit_external.new_run_dir(self.cache, "beal-385", now=when)
        self.assertEqual(
            path, self.cache / "audit" / "runs" / "beal-385" / "20261217T010203Z"
        )
        self.assertTrue(path.is_dir())

    def test_existing_run_dir_is_refused(self) -> None:
        when = datetime.datetime(2026, 12, 17, 1, 2, 3, tzinfo=datetime.timezone.utc)
        audit_external.new_run_dir(self.cache, "beal-385", now=when)
        with self.assertRaisesRegex(audit_external.SetupError, "already exists"):
            audit_external.new_run_dir(self.cache, "beal-385", now=when)

    def test_default_stamp_format(self) -> None:
        path = audit_external.new_run_dir(self.cache, "beal-385")
        self.assertRegex(path.name, r"^\d{8}T\d{6}Z$")


class TomlEmitterTests(unittest.TestCase):
    def test_every_ascii_character_round_trips_in_a_string(self) -> None:
        for code in range(0x80):
            text = f"a{chr(code)}b"
            with self.subTest(code=code):
                doc = tomllib.loads(f"k = {audit_external._toml_value(text)}\n")
                self.assertEqual(doc["k"], text)

    def test_quote_backslash_newline_and_non_ascii(self) -> None:
        text = 'x"y\\z\né☃'
        doc = tomllib.loads(f"k = {audit_external._toml_value(text)}\n")
        self.assertEqual(doc["k"], text)

    def test_bool_int_and_list(self) -> None:
        emit = audit_external._toml_value
        self.assertEqual(emit(True), "true")
        self.assertEqual(emit(False), "false")
        self.assertEqual(emit(12), "12")
        self.assertEqual(emit(["a", "b"]), '["a", "b"]')
        self.assertEqual(emit([]), "[]")

    def test_bool_is_not_rendered_as_an_integer(self) -> None:
        self.assertNotEqual(audit_external._toml_value(True), "1")


class FetchSrcTests(WorkspaceCase):
    def test_clone_checks_out_the_pinned_sha_sparse_with_dashes_before_url(
        self,
    ) -> None:
        audit_external.fetch_src(self.ctx())
        calls = self.git_calls()
        clone = next(c for c in calls if " clone " in f" {c} ")
        words = clone.split()
        self.assertIn("--filter=blob:none", words)
        self.assertEqual(words[words.index("--") + 1], self.cfg.repo)
        self.assertEqual(words[-1], str(self.run_dir / "src"))
        self.assertTrue(any("sparse-checkout set --cone -- lean" in c for c in calls))
        self.assertTrue(
            any(c.endswith(f"checkout --detach {SRC_COMMIT}") for c in calls)
        )

    def test_every_git_call_has_the_git_environment_stripped(self) -> None:
        audit_external.fetch_src(self.ctx())
        env_lines = [
            line
            for line in self.git_log.read_text().splitlines()
            if line.startswith("ENV ")
        ]
        self.assertGreaterEqual(len(env_lines), 4)
        for line in env_lines:
            self.assertEqual(line, "ENV [][][][][1]")

    def test_head_mismatch_is_a_setup_error(self) -> None:
        os.environ["FAKE_GIT_HEAD"] = "c" * 40
        with self.assertRaisesRegex(audit_external.SetupError, "HEAD"):
            audit_external.fetch_src(self.ctx())

    def test_failing_git_is_a_setup_error(self) -> None:
        os.environ["FAKE_GIT_RC"] = "128"
        with self.assertRaisesRegex(audit_external.SetupError, "exited 128"):
            audit_external.fetch_src(self.ctx())

    def test_git_config_is_pinned_and_decoys_are_dropped(self) -> None:
        for name in (
            "GIT_CONFIG_COUNT",
            "GIT_CONFIG_KEY_0",
            "GIT_SSH_COMMAND",
            "GIT_ASKPASS",
        ):
            os.environ[name] = "decoy"
        os.environ["GIT_CONFIG_GLOBAL"] = "/decoy"
        write_exec(
            self.bin / "git",
            '#!/bin/sh\nprintf "[%s][%s][%s][%s][%s][%s][%s]\\n" "$GIT_CONFIG_COUNT" '
            '"$GIT_CONFIG_KEY_0" "$GIT_SSH_COMMAND" "$GIT_ASKPASS" "$GIT_CONFIG_NOSYSTEM" '
            '"$GIT_CONFIG_GLOBAL" "$GIT_LFS_SKIP_SMUDGE" >> "$FAKE_GIT_LOG"\nexit 1\n',
        )
        with self.assertRaises(audit_external.SetupError):
            audit_external.fetch_src(self.ctx())
        self.assertEqual(
            self.git_log.read_text().splitlines()[0],
            "[][][][][1][/dev/null][1]",
        )

    def test_a_symlinked_subdir_is_refused(self) -> None:
        elsewhere = self.tmp / "elsewhere"
        (elsewhere / "ComparatorChallenges").mkdir(parents=True)
        (self.run_dir / "src").mkdir()
        (self.run_dir / "src" / "lean").symlink_to(elsewhere)
        with self.assertRaisesRegex(audit_external.SetupError, "symlink"):
            audit_external.copy_challenges(self.ctx())
        with self.assertRaisesRegex(audit_external.SetupError, "symlink"):
            audit_external.src_root(self.ctx())

    def test_missing_git_is_a_setup_error(self) -> None:
        (self.bin / "git").unlink()
        with (
            mock.patch.dict(os.environ, {"PATH": str(self.bin)}),
            self.assertRaisesRegex(audit_external.SetupError, "cannot start"),
        ):
            audit_external.fetch_src(self.ctx())


class RealGitCase(unittest.TestCase):
    """A real `git init` repo in a temp dir; the git environment is stripped for every call."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.upstream = self.tmp / "upstream"
        self.run_dir = self.tmp / "run"
        self.run_dir.mkdir()
        self.env = {
            k: v
            for k, v in os.environ.items()
            if k not in GIT_VARS and not k.startswith("GIT_")
        }
        self.env.update(
            HOME=str(self.tmp),
            GIT_CONFIG_NOSYSTEM="1",
            GIT_CONFIG_GLOBAL="/dev/null",
            GIT_AUTHOR_NAME="t",
            GIT_AUTHOR_EMAIL="t@example.com",
            GIT_COMMITTER_NAME="t",
            GIT_COMMITTER_EMAIL="t@example.com",
        )
        self.git("init", "-q", "-b", "main", str(self.upstream), cwd=self.tmp)

    def git(self, *args: str, cwd: Path | None = None) -> str:
        proc = subprocess.run(
            ["git", *args],
            cwd=cwd or self.upstream,
            env=self.env,
            capture_output=True,
            text=True,
            check=True,
        )
        return proc.stdout.strip()

    def commit(self, rel: str, data: bytes) -> str:
        path = self.upstream / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        self.git("add", "--", rel)
        self.git("commit", "-q", "-m", "c")
        return self.git("rev-parse", "HEAD")

    def source(self, commit: str, path: str) -> Any:
        return audit_external.audit_sources.StatementSource(
            repo=str(self.upstream),
            commit=commit,
            path=path,
            sha256=None,
            definitions=("def x",),
            comparator="Beal",
        )

    def ctx(self, *sources: Any) -> Any:
        cfg = dataclasses.replace(
            audit_external.load_config(AUDIT_JSON),
            sanity=None,
            statement_sources=tuple(sources),
        )
        return audit_external.Ctx(
            cfg=cfg,
            run_dir=self.run_dir,
            cache_root=self.tmp / "cache",
            tools={},
            closure={},
            results=[],
            jobs=None,
            timeout_scale=1.0,
            pins=None,
            repo_root=REPO_ROOT,
            elan_dir=self.tmp / "elan",
            scope=False,
        )


class FetchSourcesTests(RealGitCase):
    BLOB = "theorem x : True := trivial\r\n-- \u00e9\u2603\r\n".encode()

    def test_no_sources_writes_nothing(self) -> None:
        audit_external.fetch_sources(self.ctx())
        self.assertFalse((self.run_dir / "sources").exists())

    def test_blob_is_copied_byte_exact_from_a_subdirectory(self) -> None:
        commit = self.commit("A/B.lean", self.BLOB)
        audit_external.fetch_sources(self.ctx(self.source(commit, "A/B.lean")))
        self.assertEqual((self.run_dir / "sources" / "0.lean").read_bytes(), self.BLOB)

    def test_a_file_at_the_repository_root_needs_no_subdirectory(self) -> None:
        commit = self.commit("B.lean", self.BLOB)
        audit_external.fetch_sources(self.ctx(self.source(commit, "B.lean")))
        self.assertEqual((self.run_dir / "sources" / "0.lean").read_bytes(), self.BLOB)

    def test_truncated_utf8_is_refused_and_leaves_no_file(self) -> None:
        commit = self.commit("A/B.lean", b"x \xf0\x9f\x98\n")
        ctx = self.ctx(self.source(commit, "A/B.lean"))
        with self.assertRaises(audit_external.SetupError):
            audit_external.fetch_sources(ctx)
        self.assertFalse((self.run_dir / "sources" / "0.lean").exists())

    def test_a_symlink_path_is_refused_and_leaves_no_file(self) -> None:
        self.commit("A/Real.lean", self.BLOB)
        (self.upstream / "A" / "B.lean").symlink_to("Real.lean")
        self.git("add", "--", "A/B.lean")
        self.git("commit", "-q", "-m", "link")
        commit = self.git("rev-parse", "HEAD")
        ctx = self.ctx(self.source(commit, "A/B.lean"))
        with self.assertRaisesRegex(audit_external.SetupError, "regular file"):
            audit_external.fetch_sources(ctx)
        self.assertFalse((self.run_dir / "sources" / "0.lean").exists())

    def test_an_executable_blob_is_copied(self) -> None:
        self.commit("A/B.lean", self.BLOB)
        self.git("update-index", "--chmod=+x", "A/B.lean")
        self.git("commit", "-q", "-m", "chmod")
        commit = self.git("rev-parse", "HEAD")
        audit_external.fetch_sources(self.ctx(self.source(commit, "A/B.lean")))
        self.assertEqual((self.run_dir / "sources" / "0.lean").read_bytes(), self.BLOB)

    def test_a_blob_id_mismatch_is_refused_and_leaves_no_file(self) -> None:
        commit = self.commit("A/B.lean", self.BLOB)
        real_git = audit_external._git

        def lying_git(dest: Path, *args: str, judged: bool = False) -> Any:
            proc = real_git(dest, *args, judged=judged)
            if args[:1] == ("rev-parse",) and args[1:2] != ("HEAD",):
                return dataclasses.replace(proc, out="0" * 40 + "\n")
            return proc

        ctx = self.ctx(self.source(commit, "A/B.lean"))
        with (
            mock.patch.object(audit_external, "_git", lying_git),
            self.assertRaisesRegex(audit_external.SetupError, "blob id"),
        ):
            audit_external.fetch_sources(ctx)
        self.assertFalse((self.run_dir / "sources" / "0.lean").exists())

    def test_each_source_has_its_own_clone_and_file(self) -> None:
        first = self.commit("A/B.lean", b"one\n")
        second = self.commit("C/D.lean", b"two\n")
        audit_external.fetch_sources(
            self.ctx(self.source(first, "A/B.lean"), self.source(second, "C/D.lean"))
        )
        self.assertEqual((self.run_dir / "sources" / "0.lean").read_bytes(), b"one\n")
        self.assertEqual((self.run_dir / "sources" / "1.lean").read_bytes(), b"two\n")

    def test_a_missing_blob_is_a_setup_error_naming_index_and_path(self) -> None:
        commit = self.commit("A/B.lean", self.BLOB)
        ctx = self.ctx(self.source(commit, "A/Nope.lean"))
        with self.assertRaisesRegex(audit_external.SetupError, r"source 0.*A/Nope"):
            audit_external.fetch_sources(ctx)
        self.assertFalse((self.run_dir / "sources" / "0.lean").exists())

    def test_an_unknown_commit_is_a_setup_error_naming_the_source(self) -> None:
        self.commit("A/B.lean", self.BLOB)
        ctx = self.ctx(self.source("c" * 40, "A/B.lean"))
        with self.assertRaisesRegex(audit_external.SetupError, r"source 0.*A/B.lean"):
            audit_external.fetch_sources(ctx)


C14_H1 = "def bealConjecture : Prop :="
C14_H2 = "theorem beal_conjecture : bealConjecture :="
C14_BODY = f"{C14_H1}\n  \u2200 A : \u2115, 2 < A\n\n{C14_H2}\n  sorry\n"
C14_CHALLENGE = f"import Mathlib\n\n{C14_BODY}"
C14_REL = "ComparatorChallenges/Beal.lean"
C14_ONLY_H1 = "def bealConjecture : Prop :=\n  \u2200 A : \u2115, 2 < A\n"
C14_ONLY_H2 = "theorem beal_conjecture : bealConjecture :=\n  sorry\n"
C14_STRAY = f"{C14_CHALLENGE}\ntheorem extra : True := trivial\n"


def _sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


class CheckC14Tests(RealGitCase):
    """check_c14 over real clones laid out as a run directory (R3, R9, R13)."""

    def setUp(self) -> None:
        super().setUp()
        self.audited = self.run_dir / "src"
        self.audited.mkdir()
        self.git("init", "-q", "-b", "main", str(self.audited), cwd=self.tmp)
        self.aud_commit = self.stamped(
            self.audited, "2025-08-28T23:46:00-08:00", "Auditor"
        )
        self.next_index = 0

    def stamped(self, repo: Path, when: str, committer: str) -> str:
        env = {
            "GIT_COMMITTER_DATE": when,
            "GIT_AUTHOR_DATE": when,
            "GIT_COMMITTER_NAME": committer,
        }
        proc = subprocess.run(
            ["git", "-C", str(repo), "commit", "-q", "--allow-empty", "-m", "c"],
            env={**self.env, **env},
            capture_output=True,
            text=True,
            check=True,
        )
        del proc
        return self.git("-C", str(repo), "rev-parse", "HEAD")

    def add_source(
        self,
        text: str = C14_BODY,
        definitions: tuple[str, ...] = (C14_H1, C14_H2),
        *,
        pin: str | None = None,
        on_main: bool = True,
    ) -> Any:
        """Lay out `sources/<i>` (a clone with origin/HEAD) and `sources/<i>.lean`."""
        index = self.next_index
        self.next_index += 1
        clone = self.run_dir / "sources" / str(index)
        clone.mkdir(parents=True)
        self.git("init", "-q", "-b", "main", str(clone), cwd=self.tmp)
        commit = self.stamped(clone, "2025-08-29T05:00:00+00:00", "GitHub")
        if on_main:
            self.git("-C", str(clone), "update-ref", "refs/remotes/origin/main", commit)
            self.git(
                "-C",
                str(clone),
                "symbolic-ref",
                "refs/remotes/origin/HEAD",
                "refs/remotes/origin/main",
            )
        (self.run_dir / "sources" / f"{index}.lean").write_bytes(text.encode())
        return audit_external.audit_sources.StatementSource(
            repo="https://github.com/google-deepmind/formal-conjectures",
            commit=commit,
            path="FormalConjectures/Wikipedia/BealConjecture.lean",
            sha256=pin or _sha(text),
            definitions=definitions,
            comparator="Beal",
        )

    def c14_ctx(
        self,
        *sources: Any,
        challenge: str = C14_CHALLENGE,
        pinned: str | None = None,
    ) -> Any:
        target = self.run_dir / "pristine" / C14_REL
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(challenge.encode())
        base = audit_external.load_config(AUDIT_JSON)
        comparators = tuple(
            dataclasses.replace(c, challenge_sha256=pinned or _sha(challenge))
            if c.name == "Beal"
            else c
            for c in base.comparators
        )
        cfg = dataclasses.replace(
            base,
            sha=self.aud_commit,
            comparators=comparators,
            statement_sources=tuple(sources),
            sanity=None,
        )
        return audit_external.Ctx(
            cfg=cfg,
            run_dir=self.run_dir,
            cache_root=self.tmp / "cache",
            tools={},
            closure={},
            results=[],
            jobs=None,
            timeout_scale=1.0,
            pins=None,
            repo_root=REPO_ROOT,
            elan_dir=self.tmp / "elan",
            scope=False,
        )

    def test_no_sources_passes(self) -> None:
        result = audit_external.check_c14(self.c14_ctx())
        self.assertEqual(
            (result.id, result.status, result.detail, result.sources),
            ("C14", "pass", "no independent statement source", []),
        )

    def test_a_passing_entry_has_the_r9_detail_and_fields(self) -> None:
        src = self.add_source()
        result = audit_external.check_c14(self.c14_ctx(src))
        self.assertEqual(result.status, "pass")
        self.assertEqual(
            result.detail,
            "statement text identical to google-deepmind/formal-conjectures @ "
            f"{src.commit[:8]} (2 declarations), committed 2025-08-29 by GitHub, "
            "before the audited commit (2025-08-29)",
        )
        self.assertEqual(
            result.sources,
            [
                {
                    "repo": src.repo,
                    "commit": src.commit,
                    "path": src.path,
                    "committer": "GitHub",
                    "committed": "2025-08-29",
                    "audited_committed": "2025-08-29",
                }
            ],
        )

    def test_a_block_difference_fails_with_the_r8_reason(self) -> None:
        src = self.add_source(C14_BODY.replace("2 < A", "3 < A"))
        result = audit_external.check_c14(self.c14_ctx(src))
        self.assertEqual(result.status, "fail")
        self.assertEqual(
            result.reason,
            f"{src.path}: {C14_H1}: differs from {C14_REL} at line 2",
        )
        self.assertEqual(result.detail, result.reason)

    def test_a_missing_origin_head_is_error_not_fail(self) -> None:
        src = self.add_source(on_main=False)
        result = audit_external.check_c14(self.c14_ctx(src))
        prefix = f"{src.path}: cannot check ancestry: "
        self.assertEqual(result.status, "error")
        self.assertTrue(result.reason.startswith(prefix), result.reason)
        self.assertGreater(len(result.reason), len(prefix))

    def test_git_absent_from_path_is_an_error_not_a_fail(self) -> None:
        src = self.add_source()
        empty = self.tmp / "nogit"
        empty.mkdir()
        with mock.patch.dict(os.environ, {"PATH": str(empty)}):
            result = audit_external.check_c14(self.c14_ctx(src))
        self.assertEqual(result.status, "error")
        self.assertRegex(result.reason, r"git: cannot start")

    def test_a_git_that_times_out_is_an_error_not_a_fail(self) -> None:
        src = self.add_source()
        slow = self.tmp / "slowgit"
        slow.mkdir()
        fake = slow / "git"
        fake.write_text("#!/bin/sh\nsleep 5\n")
        fake.chmod(0o755)
        path = f"{slow}{os.pathsep}{os.environ.get('PATH', '')}"
        with (
            mock.patch.dict(os.environ, {"PATH": path}),
            mock.patch.object(audit_external, "C14_GIT_TIMEOUT", 0.3),
        ):
            result = audit_external.check_c14(self.c14_ctx(src))
        self.assertEqual(result.status, "error")
        self.assertRegex(
            result.reason, r"^.*git -C .*: ran out of resources: timed out$"
        )

    def test_a_commit_off_the_default_branch_is_fail(self) -> None:
        src = self.add_source()
        clone = self.run_dir / "sources" / "0"
        self.git("-C", str(clone), "checkout", "-q", "-b", "side")
        side = self.stamped(clone, "2025-08-29T05:00:00+00:00", "GitHub")
        side_src = dataclasses.replace(src, commit=side)
        result = audit_external.check_c14(self.c14_ctx(side_src))
        self.assertEqual(result.status, "fail")
        self.assertEqual(
            result.reason,
            f"{src.path}: {side[:8]} is not on the default branch of "
            "google-deepmind/formal-conjectures",
        )

    def test_error_outranks_fail_over_entries(self) -> None:
        failing = self.add_source(pin="0" * 64)
        erroring = self.add_source(on_main=False)
        result = audit_external.check_c14(self.c14_ctx(failing, erroring))
        self.assertEqual(result.status, "error")
        self.assertEqual(len(result.sources or []), 2)

    def test_fail_outranks_pass_over_entries(self) -> None:
        good = self.add_source(C14_ONLY_H1, definitions=(C14_H1,))
        bad = self.add_source(C14_ONLY_H2, pin="0" * 64, definitions=(C14_H2,))
        result = audit_external.check_c14(self.c14_ctx(good, bad))
        self.assertEqual(result.status, "fail")
        self.assertEqual(
            result.reason,
            f"{bad.path}: sha256 mismatch: expected {'0' * 64}, "
            f"got {_sha(C14_ONLY_H2)}",
        )

    def test_challenge_rehash_mismatch_fails(self) -> None:
        src = self.add_source()
        ctx = self.c14_ctx(
            src, challenge=C14_CHALLENGE + " ", pinned=_sha(C14_CHALLENGE)
        )
        result = audit_external.check_c14(ctx)
        self.assertEqual(result.status, "fail")
        self.assertEqual(
            result.reason,
            f"{C14_REL}: sha256 mismatch: expected {_sha(C14_CHALLENGE)}, "
            f"got {_sha(C14_CHALLENGE + ' ')}",
        )

    def test_a_decoy_copy_of_the_blocks_is_refused_as_not_unique(self) -> None:
        decoy = f"{C14_CHALLENGE}\n#exit\n\n{C14_BODY}"
        result = audit_external.check_c14(
            self.c14_ctx(self.add_source(), challenge=decoy)
        )
        self.assertEqual(result.status, "fail")
        self.assertEqual(result.reason, f"{C14_REL}: {C14_H1}: not unique")

    def test_r13_runs_after_blocks_pass_and_reports_the_line(self) -> None:
        result = audit_external.check_c14(
            self.c14_ctx(self.add_source(), challenge=C14_STRAY)
        )
        self.assertEqual(result.status, "fail")
        self.assertEqual(
            result.reason, f"{C14_REL}: line 9: not part of a compared block"
        )

    def test_r13_unions_the_definitions_of_all_entries_of_a_comparator(self) -> None:
        first = self.add_source(C14_ONLY_H1, definitions=(C14_H1,))
        second = self.add_source(C14_ONLY_H2, definitions=(C14_H2,))
        result = audit_external.check_c14(self.c14_ctx(first, second))
        self.assertEqual(result.status, "pass")

    def test_r13_failure_marks_every_entry_of_that_comparator(self) -> None:
        first = self.add_source(C14_ONLY_H1, definitions=(C14_H1,))
        second = self.add_source(C14_ONLY_H2, definitions=(C14_H2,))
        result = audit_external.check_c14(
            self.c14_ctx(first, second, challenge=C14_STRAY)
        )
        self.assertEqual(result.status, "fail")
        self.assertEqual(
            result.reason, f"{C14_REL}: line 9: not part of a compared block"
        )
        ctx = self.c14_ctx(first, second, challenge=C14_STRAY)
        self.assertEqual(
            audit_external._coverage_failures(ctx),
            {0: result.reason, 1: result.reason},
        )

    def reviewed_source(self, text: str, header: str) -> Any:
        return dataclasses.replace(
            self.add_source(text, definitions=(header,)),
            context="reviewed",
            context_note="B read it",
        )

    def test_r20_reviewed_sources_skip_the_line_coverage_rule(self) -> None:
        first = self.reviewed_source(C14_ONLY_H1, C14_H1)
        second = self.reviewed_source(C14_ONLY_H2, C14_H2)
        ctx = self.c14_ctx(first, second, challenge=C14_STRAY)
        self.assertEqual(audit_external._coverage_failures(ctx), {})
        result = audit_external.check_c14(ctx)
        self.assertEqual(result.status, "pass")
        self.assertEqual(result.detail.count("context: reviewed"), 2)
        self.assertEqual(
            [(f["definitions"], f["context"]) for f in result.sources or []],
            [([C14_H1], "reviewed"), ([C14_H2], "reviewed")],
        )

    def test_r20_a_reviewed_comparator_leaves_the_others_line_rule_on(self) -> None:
        reviewed = self.reviewed_source(C14_ONLY_H1, C14_H1)
        plain = dataclasses.replace(self.add_source(), comparator="Other")
        ctx = self.c14_ctx(reviewed, plain, challenge=C14_STRAY)
        beal = next(c for c in ctx.cfg.comparators if c.name == "Beal")
        other = dataclasses.replace(
            beal,
            name="Other",
            challenge="ComparatorChallenges/Other.lean",
            challenge_module="ComparatorChallenges.Other",
        )
        target = self.run_dir / "pristine" / "ComparatorChallenges" / "Other.lean"
        target.write_bytes(C14_STRAY.encode())
        ctx.cfg = dataclasses.replace(ctx.cfg, comparators=(beal, other))
        self.assertEqual(
            audit_external._coverage_failures(ctx),
            {1: f"{other.challenge}: line 9: not part of a compared block"},
        )

    def test_a_log_failure_with_empty_stderr_is_error_not_pass(self) -> None:
        src = self.add_source()
        real = audit_external._source_git

        def fake(dest: Path, args: Sequence[str]) -> tuple[int, str, str]:
            if args[0] == "log":
                return 128, "", ""
            return real(dest, args)

        with mock.patch.object(audit_external, "_source_git", fake):
            result = audit_external.check_c14(self.c14_ctx(src))
        self.assertEqual(
            (result.status, result.reason),
            ("error", f"{src.path}: git log exited 128: "),
        )

    def test_a_messageless_error_is_error_with_the_r18_reason(self) -> None:
        def rules(ctx: Any, counts: dict[str, int], evidence: Any) -> str:
            raise audit_external.ToolError("")

        result = audit_external._run_check(
            self.c14_ctx(), ("C14", "independent statement source"), rules
        )
        self.assertEqual(
            (result.status, result.reason),
            ("error", "C14: ToolError without a message"),
        )

    def test_a_step_refused_for_memory_is_error_not_fail(self) -> None:
        def rules(ctx: Any, counts: dict[str, int], evidence: Any) -> str:
            audit_external.run_measured(["true"], label="C14", timeout=5)
            return "ran"

        with mock.patch.object(
            audit_external, "_mem_available", return_value=(9 << 30) - 1
        ):
            result = audit_external._run_check(
                self.c14_ctx(), ("C14", "independent statement source"), rules
            )
        self.assertEqual(result.status, "error")
        self.assertIn("ran out of resources: 9215 MiB available", result.reason)

    def test_a_messageless_failure_is_fail_with_the_r18_reason(self) -> None:
        def rules(ctx: Any, counts: dict[str, int], evidence: Any) -> str:
            raise audit_external.SetupError("")

        result = audit_external._run_check(
            self.c14_ctx(), ("C14", "independent statement source"), rules
        )
        self.assertEqual(
            (result.status, result.reason),
            ("fail", "C14: SetupError without a message"),
        )

    def test_a_normal_return_still_passes(self) -> None:
        def rules(ctx: Any, counts: dict[str, int], evidence: Any) -> str:
            return "fine"

        result = audit_external._run_check(
            self.c14_ctx(), ("C14", "independent statement source"), rules
        )
        self.assertEqual((result.status, result.reason), ("pass", ""))

    def test_c14_reads_nothing_under_sol(self) -> None:
        src = self.add_source()
        opened: list[str] = []
        real = Path.read_bytes

        def spy(path: Path) -> bytes:
            opened.append(str(path))
            return real(path)

        with mock.patch.object(Path, "read_bytes", spy):
            audit_external.check_c14(self.c14_ctx(src))
        self.assertFalse([p for p in opened if "/sol/" in p])


class C14RegistrationTests(unittest.TestCase):
    def test_c14_is_registered_right_after_c1(self) -> None:
        checks = audit_external.CHECKS
        self.assertEqual(checks[checks.index("C1") + 1], "C14")
        self.assertEqual(
            audit_external.ALWAYS_FIRST,
            ("S0", "C1", "C14", "C2", "C18", "C3", "C4"),
        )

    def test_plan_checks_orders_c14_after_c1(self) -> None:
        plan = audit_external.plan_checks({"C14"})
        self.assertEqual(plan[:3], ["S0", "C1", "C14"])

    def test_c14_is_gated_on_c1_passing(self) -> None:
        self.assertEqual(audit_external.PREREQUISITES["C14"], ("C1",))
        ctx: Any = types.SimpleNamespace(results=[check_result("C1", "fail")])
        self.assertEqual(audit_external._unmet(ctx, "C14"), ["C1"])
        ctx.results = [check_result("C1", "pass")]
        self.assertEqual(audit_external._unmet(ctx, "C14"), [])

    def test_check_function_resolves(self) -> None:
        self.assertIs(audit_external._check_function("C14"), audit_external.check_c14)


class SetupStepsTests(unittest.TestCase):
    def test_sources_are_fetched_right_after_src_and_before_challenges(self) -> None:
        steps = audit_external._setup_steps()
        names = [s.__name__ for s in steps]
        self.assertEqual(names[:2], ["fetch_src", "fetch_sources"])
        self.assertLess(names.index("fetch_sources"), names.index("copy_challenges"))


class PristineTests(WorkspaceCase):
    def pristine(self) -> Path:
        return self.run_dir / "pristine"

    def expected_lakefile(self, lib: str, roots: list[str]) -> dict[str, Any]:
        return expected_lakefile(self.cfg, lib, roots=roots)

    def test_generated_lakefile_is_ours_and_pins_mathlib(self) -> None:
        audit_external.write_pristine(self.ctx())
        doc = tomllib.loads((self.pristine() / "lakefile.toml").read_text())
        self.assertEqual(
            doc,
            self.expected_lakefile(
                "ComparatorChallenges",
                [c.challenge_module for c in self.cfg.comparators],
            ),
        )

    def test_toolchain_file_holds_the_audited_toolchain(self) -> None:
        audit_external.write_pristine(self.ctx())
        text = (self.pristine() / "lean-toolchain").read_text()
        self.assertEqual(text, BEAL_TOOLCHAIN + "\n")

    def test_sandbox_mount_points_exist(self) -> None:
        audit_external.write_pristine(self.ctx())
        for rel in (
            "pristine/.lake/build",
            "pristine/.lake/config",
            "exports/challenge",
            "exports/solution",
            "cmp",
        ):
            with self.subTest(rel=rel):
                self.assertTrue((self.run_dir / rel).is_dir())

    def test_sanity_is_copied_byte_for_byte_from_the_repo(self) -> None:
        repo = self.tmp / "repo"
        (repo / "audits" / "beal-385").mkdir(parents=True)
        body = b"-- sanity \xff\n"
        (repo / "audits" / "beal-385" / "Sanity.lean").write_bytes(body)
        cfg = dataclasses.replace(
            self.cfg, sanity="audits/beal-385/Sanity.lean", comparators=()
        )
        audit_external.write_pristine(self.ctx(cfg=cfg, repo_root=repo))
        self.assertEqual((self.pristine() / "Sanity.lean").read_bytes(), body)

    def test_no_sanity_in_a_partial_config_is_not_an_error(self) -> None:
        cfg = dataclasses.replace(self.cfg, sanity=None)
        audit_external.write_pristine(self.ctx(cfg=cfg))
        self.assertFalse((self.pristine() / "Sanity.lean").exists())

    def test_missing_toolchain_or_mathlib_rev_is_a_setup_error(self) -> None:
        for field in ("toolchain", "mathlib_rev"):
            with self.subTest(field=field):
                cfg = dataclasses.replace(self.cfg, **{field: None})
                with self.assertRaisesRegex(audit_external.SetupError, field):
                    audit_external.write_pristine(self.ctx(cfg=cfg))

    def test_challenge_and_config_files_are_copied_from_src(self) -> None:
        src = self.run_dir / "src" / "lean" / "ComparatorChallenges"
        src.mkdir(parents=True)
        for cmp in self.cfg.comparators:
            (self.run_dir / "src" / "lean" / cmp.challenge).write_bytes(
                b"ch " + cmp.name.encode()
            )
            (self.run_dir / "src" / "lean" / cmp.config).write_bytes(b"{}")
        audit_external.copy_challenges(self.ctx())
        for cmp in self.cfg.comparators:
            copied = self.pristine() / cmp.challenge
            self.assertEqual(copied.read_bytes(), b"ch " + cmp.name.encode())
            self.assertEqual((self.pristine() / cmp.config).read_bytes(), b"{}")

    def test_a_symlinked_challenge_is_refused(self) -> None:
        src = self.run_dir / "src" / "lean" / "ComparatorChallenges"
        src.mkdir(parents=True)
        for cmp in self.cfg.comparators:
            (self.run_dir / "src" / "lean" / cmp.config).write_bytes(b"{}")
            target = self.tmp / "elsewhere.lean"
            target.write_bytes(b"x")
            (self.run_dir / "src" / "lean" / cmp.challenge).symlink_to(target)
        with self.assertRaisesRegex(audit_external.SetupError, "symlink"):
            audit_external.copy_challenges(self.ctx())

    def test_update_runs_lake_with_our_lakefile_in_pristine_only(self) -> None:
        audit_external.write_pristine(self.ctx())
        audit_external.update_pristine(self.ctx())
        calls = self.lake_calls()
        self.assertEqual(len(calls), 2)
        for call in calls:
            where, _, args = call[5:].partition(" :: ")
            self.assertEqual(Path(where).resolve(), self.pristine().resolve())
            self.assertTrue(args.startswith("-f lakefile.toml "), args)
        self.assertTrue(calls[0].endswith(":: -f lakefile.toml update"))
        self.assertTrue(calls[1].endswith(":: -f lakefile.toml exe cache get"))

    def test_lake_outside_has_the_git_environment_stripped(self) -> None:
        write_exec(
            self.bin / "lake",
            '#!/bin/sh\nprintf "[%s][%s]\\n" "$GIT_DIR" "$GIT_INDEX_FILE" >> "$FAKE_LAKE_LOG"\n',
        )
        audit_external.write_pristine(self.ctx())
        audit_external.update_pristine(self.ctx())
        self.assertEqual(self.lake_calls(), ["[][]", "[][]"])

    def test_failing_lake_update_is_a_setup_error(self) -> None:
        os.environ["FAKE_LAKE_RC"] = "1"
        audit_external.write_pristine(self.ctx())
        with self.assertRaisesRegex(audit_external.SetupError, "exited 1"):
            audit_external.update_pristine(self.ctx())


class SolutionTests(WorkspaceCase):
    MODULES: ClassVar[dict[str, bytes]] = {
        "OAI/A.lean": b"import Mathlib.Data.Nat.Basic\nimport OAI.B\n-- \xe2\x98\x83 bytes stay\r\n",
        "OAI/B.lean": b"module\n\nimport OAI.Sub.C\n",
        "OAI/Sub/C.lean": b"import Init\n",
        "OAI/Unused.lean": b"import Init\n",
    }

    def setUp(self) -> None:
        super().setUp()
        self.src_root = self.run_dir / "src" / "lean"
        for rel, data in self.MODULES.items():
            path = self.src_root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        self.closure = audit_external.compute_closure(self.src_root, ["OAI.A"], "OAI")
        (self.run_dir / "pristine").mkdir()
        (self.run_dir / "pristine" / "lake-manifest.json").write_bytes(
            b'{"packages": []}\n'
        )

    def ctx_with_closure(self) -> Any:
        return self.ctx(closure=self.closure)

    def test_closure_files_are_copied_byte_for_byte_and_only_those(self) -> None:
        audit_external.make_sol(self.ctx_with_closure())
        sol = self.run_dir / "sol"
        for rel in ("OAI/A.lean", "OAI/B.lean", "OAI/Sub/C.lean"):
            self.assertEqual((sol / rel).read_bytes(), self.MODULES[rel], rel)
        self.assertFalse((sol / "OAI" / "Unused.lean").exists())

    def test_manifest_and_toolchain_and_lakefile(self) -> None:
        audit_external.make_sol(self.ctx_with_closure())
        sol = self.run_dir / "sol"
        self.assertEqual(
            (sol / "lake-manifest.json").read_bytes(), b'{"packages": []}\n'
        )
        self.assertEqual((sol / "lean-toolchain").read_text(), BEAL_TOOLCHAIN + "\n")
        doc = tomllib.loads((sol / "lakefile.toml").read_text())
        self.assertEqual(
            doc, expected_lakefile(self.cfg, "AuditSolution", glob="OAI.+")
        )

    def test_root_package_name_matches_the_copied_manifest_root(self) -> None:
        ctx = self.ctx_with_closure()
        audit_external.write_pristine(ctx)
        audit_external.make_sol(ctx)
        names = [
            tomllib.loads((self.run_dir / d / "lakefile.toml").read_text())["name"]
            for d in ("pristine", "sol")
        ]
        self.assertEqual(names[0], names[1])

    def test_sandbox_mount_points_exist_under_sol(self) -> None:
        audit_external.make_sol(self.ctx_with_closure())
        for rel in (".lake/build", ".lake/config", ".lake/packages"):
            self.assertTrue((self.run_dir / "sol" / rel).is_dir(), rel)

    def test_no_closure_file_is_ever_placed_in_pristine(self) -> None:
        ctx = self.ctx_with_closure()
        audit_external.write_pristine(ctx)
        audit_external.update_pristine(ctx)
        audit_external.make_sol(ctx)
        pristine = self.run_dir / "pristine"
        placed = {
            p.relative_to(pristine).as_posix()
            for p in pristine.rglob("*")
            if p.is_file() or p.is_symlink()
        }
        closure_files = {name.replace(".", "/") + ".lean" for name in self.closure}
        self.assertEqual(placed & closure_files, set())
        self.assertFalse((pristine / "OAI").exists())

    def test_a_symlink_swapped_in_after_the_closure_is_refused(self) -> None:
        target = self.tmp / "outside.lean"
        target.write_bytes(b"import Init\n")
        victim = self.src_root / "OAI" / "B.lean"
        victim.unlink()
        victim.symlink_to(target)
        with self.assertRaisesRegex(audit_external.SetupError, "symlink"):
            audit_external.make_sol(self.ctx_with_closure())

    def test_a_non_regular_file_is_refused(self) -> None:
        victim = self.src_root / "OAI" / "Sub" / "C.lean"
        victim.unlink()
        os.mkfifo(victim)
        guard_hang(self)
        with self.assertRaisesRegex(audit_external.SetupError, "not a regular file"):
            audit_external.make_sol(self.ctx_with_closure())

    def test_a_symlinked_subdir_is_refused_by_make_sol(self) -> None:
        moved = self.tmp / "moved"
        self.src_root.rename(moved)
        self.src_root.symlink_to(moved)
        with self.assertRaisesRegex(audit_external.SetupError, "symlink"):
            audit_external.make_sol(self.ctx_with_closure())

    def test_missing_pristine_manifest_is_a_setup_error(self) -> None:
        (self.run_dir / "pristine" / "lake-manifest.json").unlink()
        with self.assertRaisesRegex(audit_external.SetupError, "lake-manifest.json"):
            audit_external.make_sol(self.ctx_with_closure())


class BuildToolTests(WorkspaceCase):
    LEAN4LEAN = "lean4lean"
    EXPORT = "lean4export"

    def key_dir(self, name: str) -> Path:
        tool = getattr(self.pins, name)
        patch = tool.patch_sha256[:12] if tool.patch_sha256 else "none"
        return (
            self.cache / "audit-tools" / TOOLCHAIN_DIR / f"{name}-{tool.commit}-{patch}"
        )

    def prepare(self, name: str, manifest: str | None = None) -> Path:
        tdir = self.key_dir(name)
        files = {"lakefile.toml": 'name = "x"\n'}
        if manifest is not None:
            files["lake-manifest.json"] = manifest
        self.tree(tdir.name, files)
        os.environ["FAKE_BUILD_BIN"] = str(tdir / ".lake" / "build" / "bin" / name)
        os.environ["FAKE_BUILD_TAG"] = "1"
        return tdir

    def test_returns_the_binary_path_and_records_it_in_the_ctx(self) -> None:
        tdir = self.prepare(self.EXPORT)
        ctx = self.ctx()
        binary = audit_external.build_tool(ctx, self.EXPORT)
        self.assertEqual(binary, tdir / ".lake" / "build" / "bin" / self.EXPORT)
        self.assertTrue(binary.is_file())
        self.assertEqual(ctx.tools[self.EXPORT], binary)

    def test_clone_is_at_the_pinned_commit_outside_with_dashes_before_url(self) -> None:
        tdir = self.prepare(self.EXPORT)
        audit_external.build_tool(self.ctx(), self.EXPORT)
        pin = self.pins.lean4export
        calls = self.git_calls()
        clone = next(c for c in calls if " clone " in f" {c} ").split()
        self.assertEqual(clone[clone.index("--") + 1], pin.url)
        self.assertEqual(clone[-1], str(tdir))
        self.assertIn(f"-C {tdir} checkout --detach {pin.commit}", calls)

    def test_toolchain_file_is_written_with_the_audited_toolchain(self) -> None:
        tdir = self.prepare(self.EXPORT)
        self.tree(tdir.name, {"lean-toolchain": "leanprover/lean4:v4.99.0\n"})
        audit_external.build_tool(self.ctx(), self.EXPORT)
        self.assertEqual((tdir / "lean-toolchain").read_text(), BEAL_TOOLCHAIN + "\n")

    def test_patch_is_hash_checked_then_applied_to_lean4lean_only(self) -> None:
        self.prepare(self.LEAN4LEAN)
        audit_external.build_tool(self.ctx(), self.LEAN4LEAN)
        patch_lines = [
            line
            for line in self.git_log.read_text().splitlines()
            if line.startswith("PATCH ")
        ]
        self.assertEqual(patch_lines, [f"PATCH {self.pins.lean4lean.patch_sha256}"])
        self.git_log.unlink()
        self.prepare(self.EXPORT)
        audit_external.build_tool(self.ctx(), self.EXPORT)
        self.assertFalse(any(" apply " in f" {c} " for c in self.git_calls()))

    def test_patch_hash_mismatch_is_refused_before_any_network_call(self) -> None:
        self.prepare(self.LEAN4LEAN)
        bad = dataclasses.replace(self.pins.lean4lean, patch_sha256="0" * 64)
        pins = dataclasses.replace(self.pins, lean4lean=bad)
        with self.assertRaisesRegex(audit_external.SetupError, "patch"):
            audit_external.build_tool(self.ctx(pins=pins), self.LEAN4LEAN)
        self.assertEqual(self.git_calls(), [])

    def test_failing_git_apply_is_a_setup_error(self) -> None:
        self.prepare(self.LEAN4LEAN)
        os.environ["FAKE_GIT_APPLY_RC"] = "1"
        with self.assertRaisesRegex(audit_external.SetupError, "apply"):
            audit_external.build_tool(self.ctx(), self.LEAN4LEAN)

    def test_head_mismatch_is_a_setup_error(self) -> None:
        self.prepare(self.EXPORT)
        os.environ["FAKE_GIT_HEAD"] = "c" * 40
        with self.assertRaisesRegex(audit_external.SetupError, "HEAD"):
            audit_external.build_tool(self.ctx(), self.EXPORT)

    def test_manifest_packages_are_cloned_at_their_rev_into_lake_packages(self) -> None:
        manifest = json.dumps(
            {
                "packages": [
                    {
                        "type": "git",
                        "name": "batteries",
                        "url": "https://example.org/b.git",
                        "rev": "1" * 40,
                    },
                    {
                        "type": "git",
                        "name": "lean4export",
                        "url": "https://example.org/e.git",
                        "rev": "2" * 40,
                    },
                ]
            }
        )
        tdir = self.prepare(self.EXPORT, manifest)
        audit_external.build_tool(self.ctx(), self.EXPORT)
        calls = self.git_calls()
        for name, url, rev in (
            ("batteries", "https://example.org/b.git", "1" * 40),
            ("lean4export", "https://example.org/e.git", "2" * 40),
        ):
            dest = tdir / ".lake" / "packages" / name
            clone = next(c for c in calls if c.endswith(f"-- {url} {dest}"))
            self.assertIn("--", clone.split())
            self.assertIn(f"-C {dest} checkout --detach {rev}", calls)

    def test_bad_manifest_entries_are_refused(self) -> None:
        good = {"type": "git", "name": "p", "url": "https://e.org/p", "rev": "1" * 40}
        cases = {
            "path package": {**good, "type": "path"},
            "dotdot name": {**good, "name": ".."},
            "slash name": {**good, "name": "a/b"},
            "http url": {**good, "url": "http://e.org/p"},
            "option url": {**good, "url": "--upload-pack=x"},
            "short rev": {**good, "rev": "abc"},
        }
        for label, entry in cases.items():
            with self.subTest(label):
                shutil.rmtree(self.cache, ignore_errors=True)
                self.prepare(self.EXPORT, json.dumps({"packages": [entry]}))
                with self.assertRaises(audit_external.SetupError):
                    audit_external.build_tool(self.ctx(), self.EXPORT)

    def test_unparseable_manifest_is_a_setup_error(self) -> None:
        self.prepare(self.EXPORT, "{not json")
        with self.assertRaisesRegex(audit_external.SetupError, "lake-manifest.json"):
            audit_external.build_tool(self.ctx(), self.EXPORT)

    def test_lake_build_runs_inside_the_sandbox_with_our_lakefile(self) -> None:
        tdir = self.prepare(self.EXPORT)
        bwrap_log = self.tmp / "bwrap.log"
        os.environ["FAKE_LOG"] = str(bwrap_log)
        audit_external.build_tool(self.ctx(), self.EXPORT)
        (call,) = self.lake_calls()
        self.assertTrue(call.endswith(":: -f lakefile.toml build"), call)
        _, _, options = bwrap_log.read_text().partition("=====\n")
        words = options.splitlines()
        self.assertNotIn("--share-net", words)
        self.assertIn("--unshare-all", words)
        self.assertEqual(flag_values(words, "--bind"), [(f"{tdir}/.lake", "/w/.lake")])
        self.assertIn(("/w",), flag_values(words, "--chdir"))
        self.assertIn((str(tdir), "/w"), flag_values(words, "--ro-bind"))

    def test_no_lake_call_has_the_audited_lakefile_in_play(self) -> None:
        self.prepare(self.EXPORT)
        audit_external.build_tool(self.ctx(), self.EXPORT)
        for call in self.lake_calls():
            self.assertIn(":: -f lakefile.toml ", call)

    def test_stamp_holds_the_binary_sha256(self) -> None:
        tdir = self.prepare(self.EXPORT)
        binary = audit_external.build_tool(self.ctx(), self.EXPORT)
        stamp = (tdir / ".built").read_text().strip()
        self.assertEqual(stamp, hashlib.sha256(binary.read_bytes()).hexdigest())

    def test_a_valid_stamp_reuses_the_cache_without_git_or_lake(self) -> None:
        self.prepare(self.EXPORT)
        first = audit_external.build_tool(self.ctx(), self.EXPORT)
        git_before, lake_before = self.git_calls(), self.lake_calls()
        second = audit_external.build_tool(self.ctx(), self.EXPORT)
        self.assertEqual(first, second)
        self.assertEqual(
            (self.git_calls(), self.lake_calls()), (git_before, lake_before)
        )

    def test_a_tampered_cached_binary_is_rebuilt(self) -> None:
        self.prepare(self.EXPORT)
        binary = audit_external.build_tool(self.ctx(), self.EXPORT)
        binary.write_text("planted\n")
        os.environ["FAKE_BUILD_TAG"] = "2"
        audit_external.build_tool(self.ctx(), self.EXPORT)
        self.assertEqual(len(self.lake_calls()), 2)
        self.assertEqual(binary.read_text(), "built-2\n")

    def test_a_missing_stamp_or_binary_is_rebuilt(self) -> None:
        tdir = self.prepare(self.EXPORT)
        audit_external.build_tool(self.ctx(), self.EXPORT)
        (tdir / ".built").unlink()
        audit_external.build_tool(self.ctx(), self.EXPORT)
        (tdir / ".lake" / "build" / "bin" / self.EXPORT).unlink()
        audit_external.build_tool(self.ctx(), self.EXPORT)
        self.assertEqual(len(self.lake_calls()), 3)

    def test_a_symlinked_cached_binary_is_not_trusted(self) -> None:
        tdir = self.prepare(self.EXPORT)
        binary = audit_external.build_tool(self.ctx(), self.EXPORT)
        real = self.tmp / "real-bin"
        real.write_bytes(binary.read_bytes())
        binary.unlink()
        binary.symlink_to(real)
        audit_external.build_tool(self.ctx(), self.EXPORT)
        self.assertEqual(len(self.lake_calls()), 2)
        self.assertFalse((tdir / ".lake" / "build" / "bin" / self.EXPORT).is_symlink())

    def test_the_key_separates_commit_and_patch(self) -> None:
        self.prepare(self.EXPORT)
        a = audit_external.build_tool(self.ctx(), self.EXPORT)
        self.prepare(self.LEAN4LEAN)
        b = audit_external.build_tool(self.ctx(), self.LEAN4LEAN)
        self.assertIn(f"{self.pins.lean4export.commit}-none", str(a))
        self.assertIn(
            f"{self.pins.lean4lean.commit}-{self.pins.lean4lean.patch_sha256[:12]}",
            str(b),
        )

    def test_the_lakefile_check_comes_before_any_dependency_clone(self) -> None:
        tdir = self.key_dir(self.EXPORT)
        manifest = {
            "packages": [
                {"type": "git", "name": "p", "url": "https://e.org/p", "rev": "1" * 40}
            ]
        }
        self.tree(tdir.name, {"lake-manifest.json": json.dumps(manifest)})
        with self.assertRaisesRegex(audit_external.SetupError, "lakefile.toml"):
            audit_external.build_tool(self.ctx(), self.EXPORT)
        self.assertFalse(any("e.org/p" in c for c in self.git_calls()))

    def test_a_tool_with_only_a_lean_lakefile_is_refused(self) -> None:
        tdir = self.key_dir(self.EXPORT)
        self.tree(tdir.name, {"lakefile.lean": "import Lake\n"})
        with self.assertRaisesRegex(audit_external.SetupError, "lakefile.toml"):
            audit_external.build_tool(self.ctx(), self.EXPORT)
        self.assertEqual(self.lake_calls(), [])

    def test_a_failed_build_is_a_setup_error_and_leaves_no_stamp(self) -> None:
        tdir = self.prepare(self.EXPORT)
        os.environ["FAKE_LAKE_RC"] = "1"
        with self.assertRaisesRegex(audit_external.SetupError, "build"):
            audit_external.build_tool(self.ctx(), self.EXPORT)
        self.assertFalse((tdir / ".built").exists())

    def attempt_build(self, **spoil: Any) -> tuple[bool, Any, Path]:
        """One `_attempt` of a build whose sandboxed step ends as `spoil` says."""
        shutil.rmtree(self.cache, ignore_errors=True)
        tdir = self.prepare(self.EXPORT)
        real = audit_external.run_sandboxed

        def spoiled(cmd: list[str], **kw: Any) -> Any:
            return dataclasses.replace(real(cmd, **kw), **spoil)

        def step(ctx: Any) -> None:
            audit_external.build_tool(ctx, self.EXPORT)

        ctx = self.ctx()
        with mock.patch.object(audit_external, "run_sandboxed", spoiled):
            ok = audit_external._attempt(ctx, "setup", step)
        return ok, ctx.results[-1] if ctx.results else None, tdir

    def test_a_build_out_of_resources_is_an_error_and_leaves_no_stamp(self) -> None:
        rows: list[tuple[str, str, dict[str, Any]]] = [
            ("timeout", "timed out", {"rc": -9, "timed_out": True, "signal": 9}),
            ("exit 137", "out of memory", {"rc": 137, "signal": 9, "oom_killed": True}),
            ("exit 0", "out of memory", {"rc": 0, "oom_killed": True}),
        ]
        for label, why, spoil in rows:
            with self.subTest(label):
                ok, result, tdir = self.attempt_build(**spoil, peak_rss_kb=3 << 20)
                self.assertFalse(ok)
                self.assertEqual(result.status, "error")
                self.assertIn(
                    f"{self.EXPORT}: build ran out of resources: {why}, peak 3.0 GiB",
                    result.reason,
                )
                self.assertFalse((tdir / ".built").exists())

    def test_an_unknown_peak_is_left_out_of_the_reason(self) -> None:
        _, result, _ = self.attempt_build(rc=137, signal=9)
        self.assertEqual(result.status, "error")
        self.assertIn(f"{self.EXPORT}: build killed (signal 9): ", result.reason)
        self.assertNotIn("GiB", result.reason)

    def test_a_lean_crash_during_the_tool_build_is_an_error(self) -> None:
        for code in (134, 137, 139):
            with self.subTest(code):
                out = f"trace: .> lean\nerror: Lean exited with code {code}\n"
                ok, result, tdir = self.attempt_build(rc=1, out=out)
                self.assertFalse(ok)
                self.assertEqual(result.status, "error")
                self.assertIn(
                    f"{self.EXPORT}: build Lean crashed (exit code {code})",
                    result.reason,
                )
                self.assertFalse((tdir / ".built").exists())

    def test_a_build_that_makes_no_binary_is_a_setup_error(self) -> None:
        tdir = self.prepare(self.EXPORT)
        del os.environ["FAKE_BUILD_BIN"]
        with self.assertRaisesRegex(audit_external.SetupError, "binary"):
            audit_external.build_tool(self.ctx(), self.EXPORT)
        self.assertFalse((tdir / ".built").exists())

    def test_unknown_tool_name_and_missing_pins_are_refused(self) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, "unknown tool"):
            audit_external.build_tool(self.ctx(), "nanoda")
        with self.assertRaisesRegex(audit_external.SetupError, "tool pins"):
            audit_external.build_tool(self.ctx(pins=None), self.EXPORT)


GOOD_CHALLENGE = (
    "import Mathlib.Data.Nat.Basic\nimport Lean\n\ntheorem A.thm : True := sorry\n"
)
FAKE_STATUS_GIT = """#!/bin/sh
printf '%s\\n' "$*" >> "$FAKE_STATUS_LOG"
printf 'CFG %s %s\\n' "$GIT_CONFIG_NOSYSTEM" "$GIT_CONFIG_GLOBAL" >> "$FAKE_STATUS_LOG"
[ -n "$FAKE_STATUS_SLEEP" ] && sleep "$FAKE_STATUS_SLEEP"
case "$*" in
*rev-parse*) cat "$2/.head"; exit 0 ;;
esac
printf '%s' "${FAKE_STATUS_OUT:-}"
exit "${FAKE_STATUS_RC:-0}"
"""


def good_config() -> dict[str, Any]:
    return {
        "challenge_module": "ComparatorChallenges.T",
        "solution_module": "OAI.A",
        "theorem_names": ["A.thm"],
        "definition_names": [],
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    }


class C1Tests(WorkspaceCase):
    def setUp(self) -> None:
        super().setUp()
        self.pristine = self.run_dir / "pristine"
        (self.pristine / "ComparatorChallenges").mkdir(parents=True)
        self.set_config(good_config())
        self.set_challenge(GOOD_CHALLENGE)

    def sha(self, name: str) -> str:
        data = (self.pristine / "ComparatorChallenges" / name).read_bytes()
        return hashlib.sha256(data).hexdigest()

    def set_config(self, doc: dict[str, Any]) -> None:
        path = self.pristine / "ComparatorChallenges" / "T.json"
        path.write_text(json.dumps(doc), encoding="utf-8")

    def set_challenge(self, text: str) -> None:
        path = self.pristine / "ComparatorChallenges" / "T.lean"
        path.write_text(text, encoding="utf-8")

    def c1(self, **pins: Any) -> Any:
        for key, name in (("config_sha256", "T.json"), ("challenge_sha256", "T.lean")):
            if key not in pins:
                pins[key] = self.sha(name)
        cmp = audit_external.Comparator(
            name="T",
            config="ComparatorChallenges/T.json",
            challenge="ComparatorChallenges/T.lean",
            challenge_module="ComparatorChallenges.T",
            solution_module="OAI.A",
            config_sha256=pins["config_sha256"],
            challenge_sha256=pins["challenge_sha256"],
            theorem_names=pins.get("theorem_names", ("A.thm",)),
        )
        cfg = dataclasses.replace(self.cfg, comparators=(cmp,))
        return audit_external.check_c1(self.ctx(cfg=cfg))

    def reject(self, regex: str, **pins: Any) -> None:
        result = self.c1(**pins)
        self.assertEqual(result.status, "fail")
        self.assertEqual(result.id, "C1")
        self.assertRegex(result.reason, regex)

    def test_pinned_files_and_clean_config_pass(self) -> None:
        result = self.c1()
        self.assertEqual((result.id, result.status, result.reason), ("C1", "pass", ""))

    def test_a_changed_challenge_byte_fails(self) -> None:
        pin = self.sha("T.lean")
        self.set_challenge(GOOD_CHALLENGE + " ")
        self.reject(r"T: challenge .*SHA-256", challenge_sha256=pin)

    def test_a_changed_config_byte_fails(self) -> None:
        self.reject(r"T: config .*SHA-256", config_sha256="0" * 64)

    def test_a_symlinked_challenge_fails(self) -> None:
        path = self.pristine / "ComparatorChallenges" / "T.lean"
        real = self.tmp / "real.lean"
        real.write_text(GOOD_CHALLENGE, encoding="utf-8")
        path.unlink()
        path.symlink_to(real)
        self.reject(
            r"T: .*symlink",
            challenge_sha256=hashlib.sha256(GOOD_CHALLENGE.encode()).hexdigest(),
        )

    def test_a_non_regular_challenge_fails(self) -> None:
        path = self.pristine / "ComparatorChallenges" / "T.lean"
        pin = self.sha("T.lean")
        path.unlink()
        path.mkdir()
        self.reject(r"T: .*not a regular file", challenge_sha256=pin)

    def test_an_oai_import_in_the_challenge_fails(self) -> None:
        self.set_challenge("import OAI.Foo\n\ntheorem A.thm : True := sorry\n")
        self.reject(r"T: ComparatorChallenges/T\.lean: imports OAI\.Foo")

    def test_an_unparsable_header_fails(self) -> None:
        self.set_challenge("prelude\n")
        self.reject(r"T: challenge header")

    def test_a_differing_module_name_in_the_config_fails(self) -> None:
        for key in ("challenge_module", "solution_module"):
            with self.subTest(key=key):
                doc = good_config()
                doc[key] = "Other.Name"
                self.set_config(doc)
                self.reject(rf"T: ComparatorChallenges/T\.json: {key}")

    def test_a_missing_module_name_in_the_config_fails(self) -> None:
        for key in ("challenge_module", "solution_module"):
            with self.subTest(key=key):
                doc = good_config()
                del doc[key]
                self.set_config(doc)
                self.reject(rf"T: ComparatorChallenges/T\.json: {key}")

    def test_a_changed_theorem_names_fails(self) -> None:
        doc = good_config()
        doc["theorem_names"] = ["A.thm", "A.extra"]
        self.set_config(doc)
        self.reject(r"T: ComparatorChallenges/T\.json: theorem_names")

    def test_a_non_empty_definition_names_fails(self) -> None:
        doc = good_config()
        doc["definition_names"] = ["A.def"]
        self.set_config(doc)
        self.reject(r"T: ComparatorChallenges/T\.json: definition_names")

    def test_an_extra_permitted_axiom_fails(self) -> None:
        doc = good_config()
        doc["permitted_axioms"] = ["propext", "sorryAx"]
        self.set_config(doc)
        self.reject(r"T: ComparatorChallenges/T\.json: permitted_axioms .*sorryAx")

    def test_an_external_kernels_key_fails(self) -> None:
        doc = good_config()
        doc["external_kernels"] = []
        self.set_config(doc)
        self.reject(r"T: ComparatorChallenges/T\.json: external_kernels")

    def test_enable_nanoda_true_fails_but_false_passes(self) -> None:
        doc = good_config()
        doc["enable_nanoda"] = False
        self.set_config(doc)
        self.assertEqual(self.c1().status, "pass")
        doc["enable_nanoda"] = True
        self.set_config(doc)
        self.reject(r"T: ComparatorChallenges/T\.json: enable_nanoda")

    def test_a_config_that_is_not_a_json_object_fails(self) -> None:
        (self.pristine / "ComparatorChallenges" / "T.json").write_text("[1]")
        self.reject(r"T: ComparatorChallenges/T\.json: config is not a JSON object")

    def test_definition_names_absent_or_null_means_empty(self) -> None:
        doc = good_config()
        del doc["definition_names"]
        self.set_config(doc)
        self.assertEqual(self.c1().status, "pass")
        doc["definition_names"] = None
        self.set_config(doc)
        self.assertEqual(self.c1().status, "pass")

    def test_definition_names_with_a_bad_shape_or_entries_fails(self) -> None:
        for value in ([1], ["x"], "x", {}):
            with self.subTest(value=value):
                doc = good_config()
                doc["definition_names"] = value
                self.set_config(doc)
                self.reject(r"T: ComparatorChallenges/T\.json: definition_names")

    def test_a_foreign_import_after_a_mathlib_import_fails(self) -> None:
        self.set_challenge(
            "import Mathlib\nimport OAI.Foo\n\ntheorem A.thm : True := sorry\n"
        )
        self.reject(r"T: ComparatorChallenges/T\.lean: imports OAI\.Foo")

    def test_the_import_rule_is_an_allow_list(self) -> None:
        self.set_challenge(
            "import Batteries.Data.List\n\ntheorem A.thm : True := sorry\n"
        )
        self.reject(r"T: ComparatorChallenges/T\.lean: imports Batteries\.Data\.List")

    def test_module_system_import_forms_are_checked(self) -> None:
        for form in (
            "public import OAI.Foo",
            "meta import OAI.Foo",
            "import all OAI.Foo",
            "public meta import OAI.Foo",
        ):
            with self.subTest(form=form):
                self.set_challenge(f"module\n{form}\n\ntheorem A.thm : True := sorry\n")
                self.reject(r"T: ComparatorChallenges/T\.lean: imports OAI\.Foo")

    def test_only_the_second_comparator_bad_names_it(self) -> None:
        folder = self.pristine / "ComparatorChallenges"
        doc = {**good_config(), "challenge_module": "ComparatorChallenges.U"}
        (folder / "U.json").write_text(json.dumps(doc), encoding="utf-8")
        (folder / "U.lean").write_text("import OAI.Foo\n", encoding="utf-8")

        def cmp(name: str) -> Any:
            return audit_external.Comparator(
                name=name,
                config=f"ComparatorChallenges/{name}.json",
                challenge=f"ComparatorChallenges/{name}.lean",
                challenge_module=f"ComparatorChallenges.{name}",
                solution_module="OAI.A",
                config_sha256=self.sha(f"{name}.json"),
                challenge_sha256=self.sha(f"{name}.lean"),
                theorem_names=("A.thm",),
            )

        cfg = dataclasses.replace(self.cfg, comparators=(cmp("T"), cmp("U")))
        result = audit_external.check_c1(self.ctx(cfg=cfg))
        self.assertEqual(result.status, "fail")
        self.assertRegex(result.reason, r"^U: ")

    def test_an_unpinned_hash_fails_closed(self) -> None:
        self.reject(r"T: config .*no pinned", config_sha256=None)


class C2Tests(WorkspaceCase):
    REV = "1" * 40

    def setUp(self) -> None:
        super().setUp()
        write_exec(self.bin / "git", FAKE_STATUS_GIT)
        self.status_log = self.tmp / "status.log"
        os.environ["FAKE_STATUS_LOG"] = str(self.status_log)
        for name in ("FAKE_STATUS_OUT", "FAKE_STATUS_RC"):
            os.environ.pop(name, None)
        self.pristine = self.run_dir / "pristine"
        self.names = [f"p{i}" for i in range(9)]
        self.cfg = dataclasses.replace(self.cfg, mathlib_packages=9)
        self.revs = {n: f"{i:040x}" for i, n in enumerate(self.names)}
        self.install(self.names)
        for name in self.names:
            self.set_head(name, self.revs[name])
        self.write_manifest(self.pristine, self.revs)
        self.write_manifest(
            self.run_dir / "src" / "lean", {**self.revs, "extra": "f" * 40}
        )

    def write_manifest(self, root: Path, revs: dict[str, str]) -> None:
        root.mkdir(parents=True, exist_ok=True)
        doc = {"packages": [{"name": n, "rev": r} for n, r in revs.items()]}
        (root / "lake-manifest.json").write_text(json.dumps(doc), encoding="utf-8")

    def set_head(self, name: str, rev: str) -> None:
        pkg = self.pristine / ".lake" / "packages" / name
        (pkg / ".head").write_text(rev + "\n", encoding="utf-8")

    def install(self, names: list[str]) -> None:
        for name in names:
            pkg = self.pristine / ".lake" / "packages" / name
            (pkg / ".git").mkdir(parents=True, exist_ok=True)
            build = pkg / ".lake" / "build" / "lib"
            build.mkdir(parents=True, exist_ok=True)
            (build / f"{name}.olean").write_bytes(b"olean")

    def c2(self) -> Any:
        return audit_external.check_c2(self.ctx())

    def reject(self, regex: str) -> Any:
        result = self.c2()
        self.assertEqual(result.status, "fail")
        self.assertEqual(result.id, "C2")
        self.assertRegex(result.reason, regex)
        return result

    def test_a_killed_git_is_an_error(self) -> None:
        write_exec(self.bin / "git", "#!/bin/sh\nkill -KILL $$\n")
        result = self.c2()
        self.assertEqual(result.status, "error", result.reason)
        self.assertIn("killed (signal 9)", result.reason)

    def test_a_git_that_exits_like_a_signal_is_an_error(self) -> None:
        write_exec(self.bin / "git", "#!/bin/sh\nexit 137\n")
        result = self.c2()
        self.assertEqual(result.status, "error", result.reason)
        self.assertIn("killed (signal 9)", result.reason)

    def test_a_git_that_exits_128_is_a_fail(self) -> None:
        write_exec(self.bin / "git", "#!/bin/sh\nexit 128\n")
        self.reject("exited 128")

    def test_a_git_that_exits_non_zero_is_a_fail(self) -> None:
        write_exec(self.bin / "git", "#!/bin/sh\nexit 1\n")
        self.reject("exited 1")

    def test_a_timed_out_git_ran_out_of_resources(self) -> None:
        os.environ["FAKE_STATUS_SLEEP"] = "5"
        self.addCleanup(os.environ.pop, "FAKE_STATUS_SLEEP", None)
        with mock.patch.object(audit_external, "NET_TIMEOUT", 0.2):
            result = self.c2()
        self.assertEqual(result.status, "error", result.reason)
        self.assertIn(": ran out of resources: timed out", result.reason)

    def test_a_pristine_tree_with_matching_revs_passes(self) -> None:
        ctx = self.ctx()
        result = audit_external.check_c2(ctx)
        self.assertEqual((result.id, result.status, result.reason), ("C2", "pass", ""))
        self.assertEqual(result.counts, {"packages": 9})
        self.assertEqual(
            ctx.pristine_listing, audit_external.build_listing(self.pristine)
        )

    def test_git_status_runs_with_the_stripped_environment(self) -> None:
        self.c2()
        text = self.status_log.read_text()
        self.assertIn("status --porcelain", text)
        self.assertIn("CFG 1 /dev/null", text)

    def test_eight_packages_fail(self) -> None:
        shutil.rmtree(self.pristine / ".lake" / "packages" / "p8")
        self.reject(r"8 packages, expected 9")

    def test_ten_packages_fail(self) -> None:
        self.install(["p9"])
        self.reject(r"10 packages, expected 9")

    def test_a_rev_mismatch_fails(self) -> None:
        self.write_manifest(
            self.run_dir / "src" / "lean", {**self.revs, "p3": "e" * 40}
        )
        self.reject(r"p3: rev .* audited manifest")

    def with_manifest_key(self, value: str) -> None:
        self.cfg = dataclasses.replace(self.cfg, manifest=value)

    def test_the_manifest_key_reads_a_manifest_above_the_subdir(self) -> None:
        (self.run_dir / "src" / "lean" / "lake-manifest.json").unlink()
        self.write_manifest(self.run_dir / "src", {**self.revs, "extra": "f" * 40})
        self.with_manifest_key("lake-manifest.json")
        self.assertEqual(self.c2().status, "pass")

    def test_the_manifest_key_is_the_one_read(self) -> None:
        self.write_manifest(self.run_dir / "src", {**self.revs, "p3": "e" * 40})
        self.with_manifest_key("lake-manifest.json")
        self.reject(r"p3: rev .* audited manifest")

    def test_without_the_key_the_subdir_manifest_is_read(self) -> None:
        self.write_manifest(self.run_dir / "src", {"p0": "e" * 40})
        self.assertEqual(self.c2().status, "pass")

    def test_a_missing_manifest_at_the_key_path_fails(self) -> None:
        self.with_manifest_key("lake-manifest.json")
        self.reject(r"lake-manifest\.json: cannot be read")

    def test_a_symlinked_manifest_is_refused(self) -> None:
        real = self.tmp / "real.json"
        real.write_text(json.dumps({"packages": []}), encoding="utf-8")
        (self.run_dir / "src" / "lake-manifest.json").symlink_to(real)
        self.with_manifest_key("lake-manifest.json")
        self.reject(r"symlink")

    def test_a_symlinked_manifest_directory_is_refused(self) -> None:
        elsewhere = self.tmp / "elsewhere"
        self.write_manifest(elsewhere, self.revs)
        (self.run_dir / "src" / "up").symlink_to(elsewhere)
        self.with_manifest_key("up/lake-manifest.json")
        self.reject(r"symlink")

    def test_a_package_missing_from_the_audited_manifest_fails(self) -> None:
        self.write_manifest(self.run_dir / "src" / "lean", {"p0": self.revs["p0"]})
        self.reject(r"p1: .*audited manifest")

    def test_a_package_missing_from_pristine_manifest_fails(self) -> None:
        self.write_manifest(self.pristine, {"p0": self.revs["p0"]})
        self.reject(r"p1: .*pristine manifest")

    def test_a_dirty_package_fails(self) -> None:
        os.environ["FAKE_STATUS_OUT"] = " M Mathlib/X.lean\n"
        self.reject(r"p0: .*not clean")

    def test_a_failing_git_status_fails(self) -> None:
        os.environ["FAKE_STATUS_RC"] = "128"
        self.reject(r"p0: git status")

    def test_a_package_without_a_git_dir_fails(self) -> None:
        shutil.rmtree(self.pristine / ".lake" / "packages" / "p2" / ".git")
        self.reject(r"p2: .*not a git checkout")

    def test_a_checked_out_head_that_differs_from_the_manifest_fails(self) -> None:
        self.set_head("p4", "d" * 40)
        self.reject(r"p4: HEAD d{40} differs from the audited manifest's")

    def test_git_absent_from_path_is_an_error_not_a_fail(self) -> None:
        empty = self.tmp / "nogit"
        empty.mkdir()
        os.environ["PATH"] = str(empty)
        result = self.c2()
        self.assertEqual(result.status, "error")
        self.assertRegex(result.reason, r"git: cannot start")

    def test_a_git_that_times_out_is_an_error_not_a_fail(self) -> None:
        os.environ["FAKE_STATUS_SLEEP"] = "5"
        self.addCleanup(os.environ.pop, "FAKE_STATUS_SLEEP", None)
        with mock.patch.object(audit_external, "NET_TIMEOUT", 0.3):
            result = self.c2()
        self.assertEqual(result.status, "error")
        self.assertRegex(result.reason, r"timed out")

    def test_an_unreadable_build_subtree_is_an_error_not_a_fail(self) -> None:
        locked = self.pristine / ".lake" / "packages" / "p0" / ".lake" / "build" / "lib"
        locked.chmod(0)
        self.addCleanup(locked.chmod, 0o755)
        result = self.c2()
        self.assertEqual(result.status, "error")
        self.assertRegex(result.reason, r"Permission denied")

    def test_an_empty_listing_fails(self) -> None:
        for name in self.names:
            shutil.rmtree(self.pristine / ".lake" / "packages" / name / ".lake")
        self.reject(r"build listing is empty")

    def test_a_missing_package_count_in_the_config_fails(self) -> None:
        self.cfg = dataclasses.replace(self.cfg, mathlib_packages=None)
        self.reject(r"mathlib_packages")

    def test_an_unreadable_manifest_fails(self) -> None:
        (self.pristine / "lake-manifest.json").write_text("{")
        self.reject(r"lake-manifest\.json")


class MathlibPinTests(unittest.TestCase):
    REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
    SHA = "ab" * 32

    def write(self, doc: object) -> Path:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        audits = Path(tmp.name) / "audits"
        audits.mkdir()
        # a pinned lean patch is read from audits/patches beside tools.json
        shutil.copytree(REPO_ROOT / "audits" / "patches", audits / "patches")
        path = audits / "tools.json"
        path.write_text(json.dumps(doc), encoding="utf-8")
        return path

    def entry(self, **over: Any) -> dict[str, Any]:
        return {
            "toolchain": "leanprover/lean4:v4.36.0",
            "manifest_sha256": self.SHA,
        } | over

    def test_a_pinned_rev_loads(self) -> None:
        tools = self.write({"mathlib": {self.REV: self.entry()}})
        pin = audit_external.load_mathlib_pin(tools, self.REV)
        self.assertEqual(
            pin,
            audit_external.MathlibPin(
                toolchain="leanprover/lean4:v4.36.0", manifest_sha256=self.SHA
            ),
        )

    def test_no_mathlib_object_or_no_entry_for_the_rev_is_none(self) -> None:
        self.assertIsNone(audit_external.load_mathlib_pin(self.write({}), self.REV))
        other = self.write({"mathlib": {"1" * 40: self.entry()}})
        self.assertIsNone(audit_external.load_mathlib_pin(other, self.REV))

    def test_a_malformed_entry_is_a_config_error(self) -> None:
        bad: list[object] = [
            [],
            self.entry(manifest_sha256="AB" * 32),
            self.entry(manifest_sha256="ab"),
            self.entry(toolchain=""),
            self.entry(extra="x"),
            {"toolchain": "t"},
        ]
        for entry in bad:
            with self.subTest(entry=entry):
                tools = self.write({"mathlib": {self.REV: entry}})
                with self.assertRaises(audit_external.ConfigError):
                    audit_external.load_mathlib_pin(tools, self.REV)
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_mathlib_pin(self.write({"mathlib": []}), self.REV)

    @staticmethod
    def outcome(load: Callable[[Path, str], object], path: Path, toolchain: str) -> str:
        """The reader's result, or the error it raises: both must be unchanged by the pin."""
        try:
            return repr(load(path, toolchain))
        except (
            audit_external.ConfigError,
            audit_external.audit_toolchain.ToolchainError,
        ) as exc:
            return f"{type(exc).__name__}: {exc}"

    def test_the_other_tools_readers_ignore_the_mathlib_key(self) -> None:
        doc = json.loads(TOOLS_JSON.read_text(encoding="utf-8"))
        plain = self.write(doc)
        withpin = self.write({**doc, "mathlib": {self.REV: self.entry()}})
        loaders = (
            audit_external.load_tools,
            audit_external.audit_toolchain.load_source_pins,
        )
        for toolchain in (c for c in doc if c.startswith("leanprover/lean4:")):
            for load in loaders:
                with self.subTest(toolchain=toolchain, loader=load.__name__):
                    self.assertEqual(
                        self.outcome(load, withpin, toolchain),
                        self.outcome(load, plain, toolchain),
                    )
        with_doc = json.loads(withpin.read_text(encoding="utf-8"))
        self.assertEqual(
            audit_external._lean_patches(with_doc), audit_external._lean_patches(doc)
        )
        self.assertEqual(
            render_audit_site._lean_patches(with_doc),
            render_audit_site._lean_patches(doc),
        )


class C18RegistrationTests(unittest.TestCase):
    def test_c18_runs_right_after_c2_and_before_c3(self) -> None:
        checks = audit_external.CHECKS
        self.assertEqual(checks[checks.index("C2") + 1], "C18")
        self.assertEqual(checks[checks.index("C18") + 1], "C3")

    def test_c18_is_always_first_and_stops_the_run(self) -> None:
        self.assertEqual(
            audit_external.ALWAYS_FIRST, ("S0", "C1", "C14", "C2", "C18", "C3", "C4")
        )
        self.assertEqual(audit_external.STOP_ON_NOT_PASS, ("S0", "C1", "C2", "C18"))

    def test_a_subset_plan_still_includes_c18_before_c3(self) -> None:
        plan = audit_external.plan_checks(set())
        self.assertEqual(plan[plan.index("C2") :][:3], ["C2", "C18", "C3"])


class C18RecordTests(unittest.TestCase):
    """A recorded run is published, so C18's detail and reason must survive `_redact_check`."""

    def test_c18_is_public(self) -> None:
        self.assertIn("C18", audit_external.RECORD_PUBLIC)

    def test_redact_keeps_c18_detail_and_reason(self) -> None:
        check = {
            "id": "C18",
            "status": "pass",
            "detail": "lean=source",
            "reason": "",
            "log": None,
            "sources": None,
        }
        out = audit_external._redact_check(check)
        self.assertEqual(out["detail"], "lean=source")
        self.assertEqual(out["reason"], "")

    def test_redact_keeps_a_c18_failure_reason(self) -> None:
        check = {
            "id": "C18",
            "status": "fail",
            "detail": "x: only in pristine",
            "reason": "x: only in pristine",
            "log": None,
        }
        out = audit_external._redact_check(check)
        self.assertEqual(out["reason"], "x: only in pristine")


class C18Tests(unittest.TestCase):
    REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
    FAMILY = "euclid"
    TOOLCHAIN = "leanprover/lean4:v4.36.0"
    FIXTURE = (
        REPO_ROOT / "tests" / "fixtures" / "mathlib-manifests" / "fc4f59e.root.json"
    )
    BUILT: ClassVar[dict[str, dict[str, bytes]]] = {
        "mathlib": {
            "Mathlib/A.olean": b"a-olean",
            "Mathlib/A.ir": b"a-ir",
            "Mathlib/A.olean.trace": b"trace",
            "Mathlib/A.olean.hash": b"hash",
            "bin/cache": b"exe",
        },
        "batteries": {"Batteries/B.olean": b"b-olean", "Batteries/B.c": b"b-c"},
    }

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        env = mock.patch.dict(os.environ)
        env.start()
        self.addCleanup(env.stop)
        for name in GIT_VARS:
            os.environ.pop(name, None)
        self.repo = self.tmp / "repo"
        (self.repo / "audits").mkdir(parents=True)
        self.cache = self.tmp / "cache"
        self.run_dir = self.tmp / "run"
        self.pristine = self.run_dir / "pristine"
        self.pkgs = self.pristine / ".lake" / "packages"
        self.pkgs.mkdir(parents=True)
        shutil.copy(self.FIXTURE, self.pristine / "lake-manifest.json")
        doc = json.loads(self.FIXTURE.read_text(encoding="utf-8"))
        self.revs = {p["name"]: p["rev"] for p in doc["packages"]}
        for name in self.revs:
            self.make_package(name)
        for name, files in self.BUILT.items():
            for rel, data in files.items():
                self.put(name, rel, data)
        self.publish()

    # -- fixture builders -------------------------------------------------------

    def make_package(self, name: str) -> None:
        pkg = self.pkgs / name
        pkg.mkdir()
        (pkg / ".gitignore").write_text(".lake/\n", encoding="utf-8")
        (pkg / "README.md").write_text(name, encoding="utf-8")
        env = {
            **os.environ,
            "GIT_CONFIG_GLOBAL": "/dev/null",
            "GIT_CONFIG_NOSYSTEM": "1",
        }
        identity = ["-c", "user.name=t", "-c", "user.email=t@t"]
        for args in (
            ["init", "-q"],
            ["add", ".gitignore", "README.md"],
            [*identity, "commit", "-q", "-m", "x"],
        ):
            subprocess.run(
                ["git", "-C", str(pkg), *args],
                check=True,
                env=env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
            )

    def put(self, name: str, rel: str, data: bytes) -> Path:
        path = self.pkgs / name / ".lake" / "build" / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        return path

    def publish(
        self,
        lean: str = "source",
        rev: str | None = None,
        toolchain: str | None = None,
        toolchain_pin: str | None = None,
        **over: Any,
    ) -> None:
        """Write MANIFEST.json for the tree as it is now, and the tools.json pin for it."""
        files = audit_external.audit_mathlib.compared_set(self.pkgs)
        tc = audit_external.audit_mathlib.Toolchain(
            kind=lean,
            bin_dir=Path("/unused"),
            tree_manifest_sha256="d" * 64 if lean == "source" else None,
        )
        data = audit_external.audit_mathlib.manifest_bytes(
            rev or self.REV,
            toolchain or self.TOOLCHAIN,
            tc,
            list(self.revs.items()),
            files,
        )
        self.manifest = (
            self.cache / "audit-tools" / "mathlib-src" / self.REV / "MANIFEST.json"
        )
        self.manifest.parent.mkdir(parents=True, exist_ok=True)
        self.manifest.write_bytes(data)
        entry = {
            "toolchain": toolchain_pin or self.TOOLCHAIN,
            "manifest_sha256": hashlib.sha256(data).hexdigest(),
        } | over
        (self.repo / "audits" / "tools.json").write_text(
            json.dumps({"mathlib": {self.REV: entry}}), encoding="utf-8"
        )

    def c18(self) -> Any:
        cfg = dataclasses.replace(
            audit_external.load_config(AUDIT_JSON),
            family=self.FAMILY,
            mathlib_rev=self.REV,
            toolchain=self.TOOLCHAIN,
        )
        ctx = audit_external.Ctx(
            cfg=cfg,
            run_dir=self.run_dir,
            cache_root=self.cache,
            tools={},
            closure={},
            results=[],
            jobs=None,
            timeout_scale=1.0,
            repo_root=self.repo,
        )
        return audit_external.check_c18(ctx)

    def expect(self, status: str, ending: str, *inside: str) -> Any:
        result = self.c18()
        self.assertEqual((result.id, result.status), ("C18", status), result.reason)
        self.assertTrue(result.reason.endswith(ending), result.reason)
        for text in inside:
            self.assertIn(text, result.reason)
        return result

    def fails(self, *inside: str) -> Any:
        result = self.c18()
        self.assertEqual((result.id, result.status), ("C18", "fail"), result.reason)
        self.assertNotEqual(result.reason, "")
        for text in inside:
            self.assertIn(text, result.reason)
        return result

    # -- pass -------------------------------------------------------------------

    def test_a_matching_tree_passes_with_count_and_lean_kind(self) -> None:
        result = self.c18()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(result.counts, {"files": 4})
        self.assertEqual(result.detail, "lean=source")

    def assert_no_host_path(self) -> None:
        """Recorded C18 text is published, so no failure may embed the run or cache root."""
        result = self.c18()
        self.assertNotEqual(result.status, "pass")
        for text in (result.reason, result.detail):
            for root in (self.tmp, self.run_dir, self.cache, self.repo):
                self.assertNotIn(str(root), text)

    def scrub(self, text: str) -> str:
        ctx = types.SimpleNamespace(
            run_dir=self.run_dir, cache_root=self.cache, repo_root=self.repo
        )
        return audit_external._c18_scrub(text, cast(Any, ctx))

    def test_scrub_replaces_a_root_only_up_to_a_path_boundary(self) -> None:
        self.assertEqual(self.scrub(f"{self.run_dir}/x: bad"), "<run>/x: bad")
        for sibling in (f"{self.run_dir}2/x", f"{self.repo}-old/y"):
            self.assertEqual(self.scrub(sibling), sibling)

    def test_scrub_maps_home(self) -> None:
        home = Path.home()
        self.assertEqual(self.scrub(f"{home}/.elan/bin"), "~/.elan/bin")

    def test_a_missing_manifest_names_no_host_path(self) -> None:
        self.manifest.unlink()
        self.assert_no_host_path()

    def test_a_changed_manifest_names_no_host_path(self) -> None:
        self.manifest.write_bytes(self.manifest.read_bytes() + b" ")
        self.assert_no_host_path()

    def test_a_symlink_names_no_host_path(self) -> None:
        build = self.pkgs / "mathlib" / ".lake" / "build" / "Mathlib"
        (build / "L.olean").symlink_to("A.olean")
        self.assert_no_host_path()

    def test_a_fifo_names_no_host_path(self) -> None:
        build = self.pkgs / "mathlib" / ".lake" / "build" / "Mathlib"
        os.mkfifo(build / "fifo")
        self.assert_no_host_path()

    def test_a_stray_file_names_no_host_path(self) -> None:
        (self.pristine / ".lake" / "other").write_bytes(b"o")
        self.assert_no_host_path()

    def test_a_non_directory_packages_names_no_host_path(self) -> None:
        shutil.rmtree(self.pkgs)
        self.pkgs.write_bytes(b"x")
        self.assert_no_host_path()

    def test_a_release_manifest_reports_release(self) -> None:
        self.publish(lean="release")
        self.assertEqual(self.c18().detail, "lean=release")

    def test_bookkeeping_and_native_executables_and_compiled_lakefiles_pass(
        self,
    ) -> None:
        for rel in ("config/123/lakefile.olean", "config/123/lakefile.olean.trace"):
            path = self.pristine / ".lake" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"x")
        self.put("mathlib", "bin/other", b"more")
        self.put("mathlib", "Mathlib/A.setup.json", b"{}")
        self.assertEqual(self.c18().status, "pass")

    def test_cli_with_no_build_and_no_ignored_entries_passes(self) -> None:
        self.assertFalse((self.pkgs / "Cli" / ".lake").exists())
        self.assertEqual(self.c18().status, "pass")

    def test_c18_never_opens_build_json(self) -> None:
        build = self.manifest.parent / "BUILD.json"
        self.assertEqual(self.c18().status, "pass")  # absent
        build.write_text("{", encoding="utf-8")
        build.chmod(0)
        self.addCleanup(build.chmod, 0o600)
        self.assertEqual(self.c18().status, "pass")  # unreadable
        build.chmod(0o600)
        build.unlink()
        build.mkdir()  # unreadable as a file
        self.assertEqual(self.c18().status, "pass")

    # -- error rows -------------------------------------------------------------

    def test_no_pin_is_an_error_naming_the_remedy(self) -> None:
        (self.repo / "audits" / "tools.json").write_text("{}", encoding="utf-8")
        self.expect(
            "error",
            f'add audits/tools.json mathlib["{self.REV}"] by PR from the output of: '
            f"make audit-mathlib FAMILY={self.FAMILY}",
        )

    def test_a_malformed_pin_is_an_error(self) -> None:
        (self.repo / "audits" / "tools.json").write_text(
            json.dumps({"mathlib": {self.REV: []}}), encoding="utf-8"
        )
        self.assertEqual(self.c18().status, "error")

    def test_a_missing_manifest_is_an_error(self) -> None:
        self.manifest.unlink()
        self.expect("error", f"run: make audit-mathlib FAMILY={self.FAMILY}")

    def test_a_manifest_that_does_not_hash_to_the_pin_is_an_error(self) -> None:
        self.manifest.write_bytes(self.manifest.read_bytes() + b" ")
        self.expect(
            "error",
            f"rebuild with: make audit-mathlib FAMILY={self.FAMILY}; "
            "if the new manifest still differs, the pin needs a reviewed PR",
        )

    def test_a_package_commit_that_differs_from_pristine_is_an_error(self) -> None:
        for name in ("mathlib", "Cli"):
            with self.subTest(name=name):
                path = self.pristine / "lake-manifest.json"
                original = path.read_text(encoding="utf-8")
                doc = json.loads(original)
                for pkg in doc["packages"]:
                    if pkg["name"] == name:
                        pkg["rev"] = "0" * 40
                path.write_text(json.dumps(doc), encoding="utf-8")
                self.addCleanup(path.write_text, original, encoding="utf-8")
                self.expect(
                    "error",
                    f"family {self.FAMILY} pins packages that differ from Mathlib "
                    f"{self.REV}'s manifest; it is not auditable under C18",
                )
                path.write_text(original, encoding="utf-8")

    # -- fail rows --------------------------------------------------------------

    SERVED = "if this machine's ~/.cache/mathlib served the file, clear it and re-run the audit"

    def test_a_changed_byte_fails_naming_package_file_and_both_hashes(self) -> None:
        good = hashlib.sha256(b"a-olean").hexdigest()
        bad = hashlib.sha256(b"a-oleaN").hexdigest()
        self.put("mathlib", "Mathlib/A.olean", b"a-oleaN")
        self.expect("fail", self.SERVED, "mathlib", "Mathlib/A.olean", good, bad)

    def test_a_file_only_in_pristine_fails(self) -> None:
        self.put("batteries", "Batteries/New.olean", b"n")
        self.expect("fail", self.SERVED, "batteries", "Batteries/New.olean")

    def test_a_file_only_in_the_manifest_fails(self) -> None:
        (self.pkgs / "batteries" / ".lake" / "build" / "Batteries" / "B.c").unlink()
        self.expect("fail", self.SERVED, "batteries", "Batteries/B.c")

    def test_a_symlink_in_a_build_fails_not_crashes(self) -> None:
        link = self.pkgs / "mathlib" / ".lake" / "build" / "Mathlib" / "L.olean"
        link.symlink_to("A.olean")
        self.fails("mathlib", "L.olean")

    def test_a_symlink_named_bin_fails(self) -> None:
        shutil.rmtree(self.pkgs / "mathlib" / ".lake" / "build" / "bin")
        (self.pkgs / "mathlib" / ".lake" / "build" / "bin").symlink_to("Mathlib")
        self.fails("mathlib", "bin")

    def test_a_symlink_inside_bin_fails(self) -> None:
        (self.pkgs / "mathlib" / ".lake" / "build" / "bin" / "ln").symlink_to("cache")
        self.fails("mathlib", "bin/ln")

    def test_a_fifo_fails(self) -> None:
        os.mkfifo(self.pkgs / "mathlib" / ".lake" / "build" / "Mathlib" / "fifo")
        self.fails("mathlib", "fifo")

    def test_a_non_utf8_name_fails(self) -> None:
        raw = (
            os.fsencode(self.pkgs / "mathlib" / ".lake" / "build" / "Mathlib")
            + b"/bad\xff"
        )
        with open(raw, "wb") as handle:
            handle.write(b"x")
        self.fails("mathlib")

    def test_a_symlinked_package_dot_lake_fails(self) -> None:
        (self.pkgs / "Cli" / ".lake").symlink_to(self.pkgs / "mathlib" / ".lake")
        self.fails("Cli")

    def test_an_empty_set_fails(self) -> None:
        for name in self.BUILT:
            shutil.rmtree(self.pkgs / name / ".lake")
        self.fails("no compared file")

    def test_a_package_with_a_build_and_no_file_fails(self) -> None:
        trace = self.pkgs / "Qq" / ".lake" / "build" / "x.trace"
        trace.parent.mkdir(parents=True)
        trace.write_bytes(b"t")
        self.fails("Qq")

    def test_a_regular_file_under_the_root_build_fails(self) -> None:
        stray = self.pristine / ".lake" / "build" / "stray"
        stray.parent.mkdir(parents=True)
        stray.write_bytes(b"s")
        self.fails(".lake/build/stray")

    def test_an_extra_packages_entry_fails(self) -> None:
        (self.pkgs / "extra").mkdir()
        self.fails("extra")

    def test_a_missing_package_fails(self) -> None:
        shutil.rmtree(self.pkgs / "Cli")
        self.fails("Cli")

    def test_a_file_outside_packages_under_dot_lake_fails(self) -> None:
        (self.pristine / ".lake" / "other").write_bytes(b"o")
        self.fails(".lake/other")

    def test_a_package_dot_lake_file_outside_build_fails(self) -> None:
        (self.pkgs / "mathlib" / ".lake" / "extra.txt").write_bytes(b"e")
        self.fails("mathlib", "extra.txt")

    def test_a_compiled_lakefile_with_a_non_digit_directory_fails(self) -> None:
        path = self.pristine / ".lake" / "config" / "abc" / "lakefile.olean"
        path.parent.mkdir(parents=True)
        path.write_bytes(b"x")
        self.fails("config/abc/lakefile.olean")

    def test_another_file_in_a_config_directory_fails(self) -> None:
        path = self.pristine / ".lake" / "config" / "123" / "lakefile.olean.hash"
        path.parent.mkdir(parents=True)
        path.write_bytes(b"x")
        self.fails("lakefile.olean.hash")

    def test_an_ignored_entry_other_than_dot_lake_fails(self) -> None:
        with (self.pkgs / "Cli" / ".gitignore").open("a", encoding="utf-8") as handle:
            handle.write("*.tmp\n")
        (self.pkgs / "Cli" / "junk.tmp").write_bytes(b"j")
        self.fails("Cli", "junk.tmp")

    # -- reference identity (rev and toolchain) -----------------------------------

    def test_a_pin_for_another_toolchain_is_an_error(self) -> None:
        other = "leanprover/lean4:v4.34.1"
        self.publish(toolchain=other, toolchain_pin=other)
        self.expect(
            "error",
            f"pin toolchain {other} is not the audit's {self.TOOLCHAIN}; "
            "the pin needs a reviewed PR",
        )

    def test_a_manifest_for_another_rev_is_an_error(self) -> None:
        self.publish(rev="1" * 40)
        result = self.c18()
        self.assertEqual(result.status, "error")
        self.assertIn(f"is for rev {'1' * 40}", result.reason)

    def test_a_manifest_built_with_another_toolchain_is_an_error(self) -> None:
        self.publish(toolchain="leanprover/lean4:v4.34.1")
        result = self.c18()
        self.assertEqual(result.status, "error")
        self.assertIn("was built with leanprover/lean4:v4.34.1", result.reason)

    def test_a_manifest_package_absent_from_pristines_manifest_is_an_error(
        self,
    ) -> None:
        path = self.pristine / "lake-manifest.json"
        doc = json.loads(path.read_text(encoding="utf-8"))
        doc["packages"] = [p for p in doc["packages"] if p["name"] != "Cli"]
        path.write_text(json.dumps(doc), encoding="utf-8")
        result = self.c18()
        self.assertEqual(result.status, "error")
        self.assertIn("not auditable under C18", result.reason)

    # -- more coverage and ignored-entry cases --------------------------------------

    def test_a_compiled_lakefile_one_level_too_deep_fails(self) -> None:
        path = self.pristine / ".lake" / "config" / "1" / "x" / "lakefile.olean"
        path.parent.mkdir(parents=True)
        path.write_bytes(b"x")
        self.fails("config/1/x/lakefile.olean")

    def test_a_compiled_lakefile_outside_config_fails(self) -> None:
        path = self.pristine / ".lake" / "other" / "1" / "lakefile.olean"
        path.parent.mkdir(parents=True)
        path.write_bytes(b"x")
        self.fails("other/1/lakefile.olean")

    def test_an_ignored_entry_that_only_starts_like_dot_lake_fails(self) -> None:
        pkg = self.pkgs / "Cli"
        (pkg / ".gitignore").write_text(".lake/\n.lake-x/\n", encoding="utf-8")
        (pkg / ".lake-x").mkdir()
        (pkg / ".lake-x" / "f").write_bytes(b"f")
        self.fails("Cli", ".lake-x")

    def git_config(self, name: str, key: str, value: str) -> None:
        subprocess.run(
            ["git", "-C", str(self.pkgs / name), "config", "--local", key, value],
            check=True,
            stdin=subprocess.DEVNULL,
            capture_output=True,
        )

    def test_a_local_hide_untracked_setting_cannot_hide_an_ignored_file(self) -> None:
        with (self.pkgs / "Cli" / ".gitignore").open("a", encoding="utf-8") as handle:
            handle.write("*.tmp\n")
        (self.pkgs / "Cli" / "junk.tmp").write_bytes(b"j")
        self.git_config("Cli", "status.showUntrackedFiles", "no")
        self.fails("Cli", "junk.tmp")

    def test_a_local_show_all_setting_does_not_fail_a_clean_package(self) -> None:
        self.git_config("mathlib", "status.showUntrackedFiles", "all")
        self.assertEqual(self.c18().status, "pass")

    # -- manifest content, filesystem errors and the problem count -------------------

    def pin_bytes(self, data: bytes) -> None:
        """Replace MANIFEST.json with `data` and pin exactly those bytes in tools.json."""
        self.manifest.write_bytes(data)
        entry = {
            "toolchain": self.TOOLCHAIN,
            "manifest_sha256": hashlib.sha256(data).hexdigest(),
        }
        (self.repo / "audits" / "tools.json").write_text(
            json.dumps({"mathlib": {self.REV: entry}}), encoding="utf-8"
        )

    def test_a_pinned_manifest_that_is_not_a_manifest_is_malformed(self) -> None:
        for data in (b"{}", b"[1]"):
            with self.subTest(data=data):
                self.pin_bytes(data)
                self.expect("error", "", "malformed")

    def test_a_manifest_that_cannot_be_read_is_an_error(self) -> None:
        self.manifest.unlink()
        self.manifest.mkdir()
        result = self.expect("error", "Is a directory", "cannot be read")
        self.assertNotIn("missing", result.reason)

    def refuse_path(self, target: Path, name: str, error: OSError) -> Any:
        """Patch `os.<name>` to raise `error` for `target` only, and run C18."""
        real = getattr(os, name)

        def guarded(path: Any, *args: Any, **kwargs: Any) -> Any:
            if os.fspath(path) == os.fspath(target):
                raise error
            return real(path, *args, **kwargs)

        with mock.patch.object(audit_external.os, name, guarded):
            return self.c18()

    def test_an_uninspectable_path_fails_naming_the_cause(self) -> None:
        result = self.refuse_path(self.pkgs, "lstat", PermissionError(13, "denied"))
        self.assertEqual(result.status, "fail", result.reason)
        self.assertIn("cannot be inspected: denied", result.reason)

    def test_an_unlistable_packages_directory_fails_naming_the_cause(self) -> None:
        result = self.refuse_path(self.pkgs, "scandir", PermissionError(13, "denied"))
        self.assertEqual(result.status, "fail", result.reason)
        self.assertIn("cannot be listed: denied", result.reason)

    def test_two_changed_files_report_the_first_and_one_more(self) -> None:
        self.put("mathlib", "Mathlib/A.olean", b"a-oleaN")
        self.put("batteries", "Batteries/B.olean", b"b-oleaN")
        self.expect("fail", f"(and 1 more); {self.SERVED}", "Batteries/B.olean")

    def test_one_changed_file_reports_no_count(self) -> None:
        self.put("mathlib", "Mathlib/A.olean", b"a-oleaN")
        result = self.expect("fail", f"{self.SERVED}")
        self.assertNotIn("more)", result.reason)


class InputPathsTests(unittest.TestCase):
    def test_every_first_party_module_audit_external_imports_is_a_recorded_input(
        self,
    ) -> None:
        tree = ast.parse(SCRIPT.read_text(encoding="utf-8"))
        imported = {
            alias.name.split(".")[0]
            for node in ast.walk(tree)
            if isinstance(node, ast.Import)
            for alias in node.names
        }
        first_party = {m for m in imported if (SCRIPTS / f"{m}.py").is_file()}
        self.assertIn("audit_mathlib", first_party)
        ctx = audit_external.Ctx(
            cfg=audit_external.load_config(AUDIT_JSON),
            run_dir=Path("/unused"),
            cache_root=Path("/unused"),
            tools={},
            closure={},
            results=[],
            jobs=None,
            timeout_scale=1.0,
            repo_root=REPO_ROOT,
        )
        paths = audit_external._input_paths(ctx, "audits/beal-385/audit.json")
        for module in sorted(first_party):
            with self.subTest(module=module):
                self.assertIn(f"scripts/{module}.py", paths)


class BuildListingTests(unittest.TestCase):
    def test_lists_sorted_size_and_mtime_and_ignores_other_dirs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for pkg, name, body in (("b", "y.olean", b"12"), ("a", "x.olean", b"1")):
                build = root / ".lake" / "packages" / pkg / ".lake" / "build" / "lib"
                build.mkdir(parents=True)
                (build / name).write_bytes(body)
            other = root / ".lake" / "packages" / "a" / "src"
            other.mkdir(parents=True)
            (other / "z.lean").write_bytes(b"zzz")
            lines = audit_external.build_listing(root).splitlines()
            self.assertEqual(len(lines), 2)
            self.assertRegex(
                lines[0], r"^\.lake/packages/a/\.lake/build/lib/x\.olean\t1\t\d+$"
            )
            self.assertRegex(
                lines[1], r"^\.lake/packages/b/\.lake/build/lib/y\.olean\t2\t\d+$"
            )

    def test_symlinks_are_listed_not_followed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            build = root / ".lake" / "packages" / "a" / ".lake" / "build"
            build.mkdir(parents=True)
            target = root / "elsewhere"
            target.mkdir()
            (target / "secret").write_bytes(b"s")
            (build / "link").symlink_to(target)
            lines = audit_external.build_listing(root).splitlines()
            self.assertEqual(len(lines), 1)
            self.assertIn("build/link\t", lines[0])

    def test_no_packages_gives_an_empty_listing(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(audit_external.build_listing(Path(tmp)), "")


# ---------------------------------------------------------------------------
# Task 6: C3 challenge build and export, C4 sanity theorems (R10, R11)
# ---------------------------------------------------------------------------


class ParseAxiomsTests(unittest.TestCase):
    def parse(self, text: str) -> Any:
        return audit_external.parse_axioms(text)

    def test_does_not_depend_is_the_empty_set(self) -> None:
        got = self.parse("'t' does not depend on any axioms\n")
        self.assertEqual(got, {"t": frozenset()})

    def test_depends_form_lists_the_axioms(self) -> None:
        got = self.parse("'A.t' depends on axioms: [propext, Classical.choice]\n")
        self.assertEqual(got, {"A.t": frozenset({"propext", "Classical.choice"})})

    def test_sorry_ax_is_reported_not_dropped(self) -> None:
        got = self.parse("'t' depends on axioms: [sorryAx]\n")
        self.assertEqual(got, {"t": frozenset({"sorryAx"})})

    def test_blank_lines_are_ignored(self) -> None:
        got = self.parse("\n'a' does not depend on any axioms\n\n")
        self.assertEqual(got, {"a": frozenset()})

    def test_any_other_line_gives_none(self) -> None:
        text = "'a' does not depend on any axioms\nwarning: something\n"
        self.assertIsNone(self.parse(text))

    def test_a_repeated_name_gives_none(self) -> None:
        text = "'a' does not depend on any axioms\n'a' depends on axioms: [propext]\n"
        self.assertIsNone(self.parse(text))

    def test_an_empty_axiom_list_gives_none(self) -> None:
        self.assertIsNone(self.parse("'a' depends on axioms: []\n"))

    def test_a_wrapped_list_is_joined(self) -> None:
        name = "a_really_quite_long_sanity_theorem_name_that_goes_on_and_on_xx"
        text = (
            f"'{name}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        )
        got = self.parse(text)
        self.assertEqual(
            got, {name: frozenset({"propext", "Classical.choice", "Quot.sound"})}
        )

    def test_an_unclosed_list_gives_none(self) -> None:
        self.assertIsNone(self.parse("'a' depends on axioms: [propext,\n Quot.sound\n"))

    def test_an_indented_stray_line_gives_none(self) -> None:
        text = "'a' does not depend on any axioms\n  stray\n"
        self.assertIsNone(self.parse(text))

    def test_empty_text_is_an_empty_result(self) -> None:
        self.assertEqual(self.parse(""), {})


def ndjson(
    names: list[str], extra: list[str] | None = None, *, value: bool = True
) -> str:
    """A lean4export-shaped file: meta, interned names, then one `thm` per name."""
    lines = ['{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"}}}']
    index = 0
    ids: dict[str, int] = {}
    for full in names:
        pre = 0
        for part in full.split("."):
            index += 1
            if part.isdigit():
                lines.append(
                    json.dumps({"in": index, "num": {"i": int(part), "pre": pre}})
                )
            else:
                lines.append(
                    json.dumps({"in": index, "str": {"pre": pre, "str": part}})
                )
            pre = index
        ids[full] = pre
    for full in names:
        body: dict[str, Any] = {"all": [ids[full]], "name": ids[full], "type": 0}
        if value:
            body["value"] = 0
        lines.append(json.dumps({"thm": body}))
    lines += extra or []
    return "\n".join(lines) + "\n"


class ExportStatsTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "x.ndjson"

    def stats(self, text: str, names: frozenset[str] = frozenset()) -> Any:
        self.path.write_text(text, encoding="utf-8")
        return audit_external.export_stats(self.path, names)

    def test_counts_each_record_kind_by_its_first_key(self) -> None:
        extra = [
            '{"def":{"name":1}}',
            '{"def":{"name":1}}',
            '{"inductive":{}}',
            '{"opaque":{}}',
            '{"quot":{}}',
            '{"quot":{}}',
            '{"axiom":{"name":2}}',
            '{"app":{"arg":1,"fn":2},"ie":3}',
        ]
        got = self.stats(ndjson(["A.t"], extra))
        self.assertEqual(
            got.counts,
            {"thm": 1, "def": 2, "inductive": 1, "opaque": 1, "quot": 2, "axiom": 1},
        )

    def test_wanted_theorem_is_found_by_its_dotted_name(self) -> None:
        got = self.stats(ndjson(["A.b.t", "C.d"]), frozenset({"A.b.t", "Z.q"}))
        self.assertEqual(got.theorems, frozenset({"A.b.t"}))

    def test_axiom_records_give_their_dotted_names(self) -> None:
        extra = ['{"axiom":{"name":3}}', '{"axiom":{"name":2}}']
        got = self.stats(ndjson(["A.t", "propext"], extra))
        self.assertEqual(got.axioms, frozenset({"propext", "A.t"}))
        self.assertEqual(got.counts["axiom"], 2)

    def test_axiom_without_a_name_is_refused(self) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, "malformed"):
            self.stats(ndjson(["A.t"], ['{"axiom":{}}']))

    def test_axiom_with_an_unbound_name_is_refused(self) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, "not an interned"):
            self.stats(ndjson(["A.t"], ['{"axiom":{"name":99}}']))

    def test_a_dotted_atomic_axiom_name_is_not_a_dotted_name(self) -> None:
        text = ndjson([]) + (
            '{"in":1,"str":{"pre":0,"str":"Quot.sound"}}\n{"axiom":{"name":1}}\n'
        )
        got = self.stats(text)
        self.assertNotIn("Quot.sound", got.axioms)

    def test_numeric_component_never_equals_a_pinned_text_component(self) -> None:
        got = self.stats(ndjson(["A._private.3.t"]), frozenset({"A._private.3.t"}))
        self.assertEqual(got.theorems, frozenset())

    def test_a_dotted_atomic_component_is_not_a_dotted_name(self) -> None:
        text = (
            ndjson([])
            + '{"in":1,"str":{"pre":0,"str":"A.b"}}\n'
            + '{"thm":{"name":1,"value":0}}\n'
        )
        got = self.stats(text, frozenset({"A.b"}))
        self.assertEqual(got.theorems, frozenset())

    def test_numeric_zero_is_not_the_text_zero(self) -> None:
        text = (
            ndjson([])
            + '{"in":1,"str":{"pre":0,"str":"A"}}\n'
            + '{"in":2,"num":{"i":0,"pre":1}}\n'
            + '{"thm":{"name":2,"value":0}}\n'
        )
        got = self.stats(text, frozenset({"A.0"}))
        self.assertEqual(got.theorems, frozenset())

    def refused(self, lines: list[str], regex: str, names: str = "A") -> None:
        text = ndjson([]) + "\n".join(lines) + "\n"
        with self.assertRaisesRegex(audit_external.SetupError, regex):
            self.stats(text, frozenset({names}))

    def test_rebinding_an_index_is_refused(self) -> None:
        self.refused(
            [
                '{"in":1,"str":{"pre":0,"str":"A"}}',
                '{"in":1,"str":{"pre":0,"str":"B"}}',
            ],
            "twice",
        )

    def test_binding_the_anonymous_index_is_refused(self) -> None:
        self.refused(['{"in":0,"str":{"pre":0,"str":"A"}}'], "reserved|twice")

    def test_a_forward_parent_is_refused(self) -> None:
        self.refused(['{"in":1,"str":{"pre":2,"str":"A"}}'], "unbound parent")

    def test_a_boolean_index_is_refused(self) -> None:
        self.refused(['{"in":true,"str":{"pre":0,"str":"A"}}'], "integer")

    def test_a_boolean_parent_is_refused(self) -> None:
        self.refused(['{"in":1,"str":{"pre":false,"str":"A"}}'], "integer")

    def test_a_record_with_both_str_and_num_is_refused(self) -> None:
        self.refused(
            ['{"in":1,"str":{"pre":0,"str":"A"},"num":{"pre":0,"i":1}}'], "exactly one"
        )

    def test_a_record_with_neither_str_nor_num_is_refused(self) -> None:
        self.refused(['{"in":1}'], "exactly one")

    def test_a_non_text_str_component_is_refused(self) -> None:
        self.refused(['{"in":1,"str":{"pre":0,"str":5}}'], "text")

    def test_a_negative_num_component_is_refused(self) -> None:
        self.refused(['{"in":1,"num":{"pre":0,"i":-1}}'], "negative|non-negative")

    def test_a_null_theorem_value_is_refused(self) -> None:
        self.refused(
            ['{"in":1,"str":{"pre":0,"str":"A"}}', '{"thm":{"name":1,"value":null}}'],
            "integer",
        )

    def test_a_second_pinned_theorem_is_refused(self) -> None:
        self.refused(
            [
                '{"in":1,"str":{"pre":0,"str":"A"}}',
                '{"thm":{"name":1,"value":0}}',
                '{"thm":{"name":1,"value":0}}',
            ],
            "twice",
        )

    def test_a_second_pinned_theorem_without_value_is_refused(self) -> None:
        self.refused(
            [
                '{"in":1,"str":{"pre":0,"str":"A"}}',
                '{"thm":{"name":1,"value":0}}',
                '{"thm":{"name":1}}',
            ],
            "twice",
        )

    def test_a_second_meta_line_is_refused(self) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, "line 2"):
            self.stats(ndjson([]) + '{"meta":{}}\n')

    def test_deeply_nested_record_is_refused_not_crashed(self) -> None:
        deep = "[" * 200000 + "]" * 200000
        text = ndjson([]) + '{"in":1,"x":' + deep + "}\n"
        with self.assertRaisesRegex(audit_external.SetupError, "line 2"):
            self.stats(text)

    def test_an_overlong_line_is_refused(self) -> None:
        text = ndjson([]) + '{"in":1,"str":{"pre":0,"str":"' + "x" * 200 + '"}}\n'
        with (
            mock.patch.object(audit_external, "MAX_LINE", 100),
            self.assertRaisesRegex(audit_external.SetupError, "longer than"),
        ):
            self.stats(text)

    def test_a_line_exactly_at_the_limit_is_read(self) -> None:
        text = ndjson([])
        limit = len(text.splitlines()[0]) + 1
        with mock.patch.object(audit_external, "MAX_LINE", limit):
            self.assertEqual(self.stats(text).counts["thm"], 0)

    def test_a_theorem_without_a_value_is_not_found(self) -> None:
        got = self.stats(ndjson(["A.t"], value=False), frozenset({"A.t"}))
        self.assertEqual(got.theorems, frozenset())
        self.assertEqual(got.counts["thm"], 1)

    def test_a_definition_of_the_wanted_name_is_not_a_theorem(self) -> None:
        text = (
            ndjson([])
            + '{"in":1,"str":{"pre":0,"str":"t"}}\n{"def":{"name":1,"value":0}}\n'
        )
        got = self.stats(text, frozenset({"t"}))
        self.assertEqual(got.theorems, frozenset())

    def test_first_line_must_be_meta(self) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, "meta"):
            self.stats('{"in":1,"str":{"pre":0,"str":"A"}}\n')

    def test_empty_file_is_refused(self) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, "meta"):
            self.stats("")

    def test_a_line_that_is_not_a_record_is_refused(self) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, "line 2"):
            self.stats(ndjson([]) + "garbage\n")

    def test_a_theorem_name_with_no_interned_name_is_refused(self) -> None:
        text = ndjson([]) + '{"thm":{"name":9,"value":0}}\n'
        with self.assertRaisesRegex(audit_external.SetupError, "name 9"):
            self.stats(text, frozenset({"A"}))

    def test_name_chain_without_end_is_refused(self) -> None:
        text = (
            ndjson([])
            + '{"in":1,"str":{"pre":1,"str":"A"}}\n{"thm":{"name":1,"value":0}}\n'
        )
        with self.assertRaisesRegex(audit_external.SetupError, "name"):
            self.stats(text, frozenset({"A"}))

    def test_the_file_is_streamed_not_read_whole(self) -> None:
        self.path.write_text(ndjson(["A.t"]), encoding="utf-8")
        with (
            mock.patch.object(Path, "read_bytes", side_effect=AssertionError),
            mock.patch.object(Path, "read_text", side_effect=AssertionError),
        ):
            got = audit_external.export_stats(self.path, frozenset({"A.t"}))
        self.assertEqual(got.theorems, frozenset({"A.t"}))


class AttestTests(unittest.TestCase):
    def test_equal_hash_matches(self) -> None:
        self.assertEqual(audit_external.attest("a" * 64, "a" * 64), "match")

    def test_different_hash_mismatches(self) -> None:
        self.assertEqual(audit_external.attest("a" * 64, "b" * 64), "mismatch")

    def test_no_reference_is_unattested(self) -> None:
        self.assertEqual(audit_external.attest("a" * 64, None), "unattested")


FAKE_EXPORT_BWRAP = """#!/bin/sh
# Fake bwrap for C3 and C4: read the options from the --args fd, enter the mapped
# --chdir, map /w to the run directory in the command, and exec it.
opts=$(cat "/proc/self/fd/$2" | tr '\\0' '\\n')
cwd=$(printf '%s\\n' "$opts" | grep -x -A1 -e --chdir | tail -n 1)
while [ "$#" -gt 0 ]; do a="$1"; shift; [ "$a" = "--" ] && break; done
n=$# direct=
while [ "$n" -gt 0 ]; do
  a="$1"; shift
  case "$a" in
    /w/*) a="$FAKE_W${a#/w}";;
    # a program started by its sandbox path is played by the fake lake
    /home/audit/.elan/*|/tools/*)
      [ -z "$direct" ] && set -- "$@" lake - - direct; direct=1 ;;
  esac
  set -- "$@" "$a"; n=$((n - 1))
done
cd "$FAKE_W${cwd#/w}" || exit 97
exec "$@"
"""
FAKE_EXPORT_LAKE = """#!/bin/sh
printf 'LAKE %s :: %s\\n' "$PWD" "$*" >> "$FAKE_LAKE_LOG"
case "$3" in
  build)
    printf '%s' "$FAKE_BUILD_OUT"
    printf '%s' "$FAKE_BUILD_ERR" >&2
    rc="${FAKE_BUILD_RC:-0}"
    shift 3
    for module in "$@"; do
      path=".lake/build/lib/lean/$(printf '%s' "$module" | tr . /)"
      mkdir -p "${path%/*}" && : > "$path.olean"
    done
    eval "$FAKE_PRISTINE_SCRIPT"
    exit "$rc" ;;
  direct)
    case "$(basename "$4")" in
      lean)
        printf '%s' "$FAKE_LEAN_OUT"
        printf '%s' "$FAKE_LEAN_ERR" >&2
        exit "${FAKE_LEAN_RC:-0}" ;;
      *)
        printf 'exporter stderr\\n' >&2
        [ -f "$FAKE_EXPORT_DIR/$5.ndjson" ] || exit 1
        cat "$FAKE_EXPORT_DIR/$5.ndjson"
        exit "${FAKE_EXPORT_RC:-0}" ;;
    esac ;;
esac
exit 1
"""
SORRY = "declaration uses `sorry`"
EXPORT_VARS = (
    "FAKE_BUILD_OUT",
    "FAKE_BUILD_ERR",
    "FAKE_BUILD_RC",
    "FAKE_LEAN_OUT",
    "FAKE_LEAN_ERR",
    "FAKE_LEAN_RC",
    "FAKE_EXPORT_RC",
)


class ExportCase(WorkspaceCase):
    """Two comparators, a fake lake that prints canned build text and writes a canned export."""

    def setUp(self) -> None:
        super().setUp()
        write_exec(self.bin / "bwrap", FAKE_EXPORT_BWRAP)
        write_exec(self.bin / "lake", FAKE_EXPORT_LAKE)
        for name in EXPORT_VARS:
            os.environ.pop(name, None)
        os.environ["FAKE_W"] = str(self.run_dir)
        self.exports = self.tmp / "canned"
        self.exports.mkdir()
        os.environ["FAKE_EXPORT_DIR"] = str(self.exports)
        self.repo = self.tmp / "repo"
        (self.repo / "audits" / "t").mkdir(parents=True)
        for name in ("A", "B"):
            (self.repo / "audits" / "t" / f"{name}.targets.txt").write_text(
                f"{name}.thm Quot.mk Nat.add\n", encoding="utf-8"
            )
            self.canned(name, ndjson([f"{name}.thm", "Nat.add"]))
        self.cmps = tuple(self.comparator(n) for n in ("A", "B"))
        self.cfg = dataclasses.replace(
            self.cfg,
            comparators=self.cmps,
            sanity_theorems=("s1", "s2"),
        )
        (self.run_dir / "pristine").mkdir()
        audit_external._mount_points(self.run_dir, audit_external.PRISTINE_MOUNTS)
        os.environ["FAKE_BUILD_ERR"] = self.sorry_warnings("A", "B")
        self.binary = self.cache / "audit-tools" / "tc" / "lean4export"

    def comparator(self, name: str, **extra: Any) -> Any:
        kw: dict[str, Any] = {
            "name": name,
            "config": f"ComparatorChallenges/{name}.json",
            "challenge": f"ComparatorChallenges/{name}.lean",
            "challenge_module": f"ComparatorChallenges.{name}",
            "theorem_names": (f"{name}.thm",),
            "targets": f"audits/t/{name}.targets.txt",
        }
        kw.update(extra)
        return audit_external.Comparator(**kw)

    def canned(self, name: str, text: str) -> None:
        path = self.exports / f"ComparatorChallenges.{name}.ndjson"
        path.write_text(text, encoding="utf-8")

    def sorry_warnings(self, *names: str) -> str:
        return "".join(
            f"ComparatorChallenges/{n}.lean:5:8: warning: {SORRY}\n" for n in names
        )

    def ctx(self, **extra: Any) -> Any:
        extra.setdefault("repo_root", self.repo)
        extra.setdefault("tools", {"lean4export": self.binary})
        return super().ctx(**extra)

    def with_cmps(self, *cmps: Any) -> Any:
        self.cfg = dataclasses.replace(self.cfg, comparators=cmps)
        return self.ctx()

    def export_path(self, name: str) -> Path:
        return self.run_dir / "exports" / "challenge" / f"{name}.ndjson"


class C3Tests(ExportCase):
    def c3(self, ctx: Any = None) -> Any:
        return audit_external.check_c3(ctx or self.ctx())

    def fails(self, regex: str, ctx: Any = None) -> Any:
        result = self.c3(ctx)
        self.assertEqual((result.id, result.status), ("C3", "fail"), result.reason)
        self.assertRegex(result.reason, regex)
        return result

    def test_clean_build_and_exports_pass(self) -> None:
        result = self.c3()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(result.counts["A.thm"], 2)
        self.assertEqual(result.counts["B.thm"], 2)
        self.assertEqual(result.counts["A.def"], 0)

    def test_export_file_is_written_and_hash_recorded(self) -> None:
        self.c3()
        for name in ("A", "B"):
            self.assertTrue(self.export_path(name).is_file())
        lines = (self.run_dir / "exports.sha256").read_text().splitlines()
        expect = [
            f"{hashlib.sha256(self.export_path(n).read_bytes()).hexdigest()}"
            f"  exports/challenge/{n}.ndjson"
            for n in ("A", "B")
        ]
        self.assertEqual(lines, expect)

    def test_build_command_names_the_challenge_modules(self) -> None:
        self.c3()
        build = [c for c in self.lake_calls() if " build " in c or c.endswith(" build")]
        self.assertEqual(len(build), 1)
        self.assertIn(
            "-f lakefile.toml build ComparatorChallenges.A ComparatorChallenges.B",
            build[0],
        )
        self.assertIn("/pristine :: ", build[0])

    def test_export_command_has_every_target_name(self) -> None:
        self.c3()
        calls = [c for c in self.lake_calls() if "/tools/" in c]
        self.assertEqual(len(calls), 2)
        self.assertIn(
            "- - direct /tools/tc/lean4export ComparatorChallenges.A -- "
            "A.thm Quot.mk Nat.add",
            calls[0],
        )

    def test_targets_rewritten_after_attestation_do_not_reach_the_export(self) -> None:
        original = (self.repo / "audits" / "t" / "A.targets.txt").read_bytes()
        ctx = self.ctx(cfg=self.cfg)
        audit_external._collect_meta(ctx, self.repo / "audits" / "t" / "audit.json")
        (self.repo / "audits" / "t" / "A.targets.txt").write_text("Evil.thm\n")
        self.c3(ctx)
        calls = [c for c in self.lake_calls() if "/tools/" in c]
        self.assertIn("-- A.thm Quot.mk Nat.add", calls[0])
        self.assertNotIn("Evil.thm", " ".join(calls))
        self.assertEqual(
            ctx.meta["inputs"]["audits/t/A.targets.txt"],
            audit_external._git_blob_sha(original),
        )

    def test_frozen_blob_equals_git_hash_object(self) -> None:
        path = self.repo / "audits" / "t" / "A.targets.txt"
        real = subprocess.run(
            ["/usr/bin/git", "hash-object", "--", str(path)],
            capture_output=True,
            text=True,
            check=True,
            env={"PATH": "/usr/bin:/bin"},
        ).stdout.strip()
        self.assertEqual(audit_external._git_blob_sha(path.read_bytes()), real)

    def test_a_check_without_frozen_targets_is_an_error(self) -> None:
        ctx = self.ctx()
        ctx.targets.clear()
        self.fails("not frozen", ctx)

    def test_export_never_goes_through_the_capped_stdout(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            self.c3()
        exports = [c for c in spy.call_args_list if c.args[0][:2] == ["/bin/sh", "-c"]]
        self.assertEqual(len(exports), 2)
        script, _, out = (
            exports[0].args[0][2],
            exports[0].args[0][3],
            exports[0].args[0][4],
        )
        self.assertNotIn("A.ndjson", script)
        self.assertEqual(out, "/w/exports/challenge/A.ndjson")
        self.assertIn('> "$out"', script)

    def test_writable_sets_follow_the_spec(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            self.c3()
        build = ("pristine/.lake/build", "pristine/.lake/config", "exports/challenge")
        # only the build writes into the tree; an export writes its file alone
        self.assertEqual(
            [c.kwargs["sandbox"].writable for c in spy.call_args_list],
            [build, ("exports/challenge",), ("exports/challenge",)],
        )
        for call in spy.call_args_list:
            sb = call.kwargs["sandbox"]
            self.assertEqual(sb.overlay_tree, "pristine")
            self.assertEqual(call.kwargs["cwd_inside"], "/w/pristine")

    def test_lake_form_of_the_sorry_warning_is_accepted(self) -> None:
        os.environ["FAKE_BUILD_ERR"] = "".join(
            f"warning: ./ComparatorChallenges/{n}.lean:5:8: {SORRY}\n" for n in "AB"
        )
        os.environ["FAKE_BUILD_OUT"] = (
            "⚠ [3/4] Built ComparatorChallenges.A\nBuild completed successfully.\n"
        )
        self.assertEqual(self.c3().status, "pass")

    def test_another_warning_fails(self) -> None:
        os.environ["FAKE_BUILD_ERR"] += (
            "ComparatorChallenges/A.lean:9:0: warning: unused variable\n"
        )
        self.fails("unused variable")

    def test_a_lake_level_warning_fails(self) -> None:
        os.environ["FAKE_BUILD_ERR"] += "warning: manifest out of date\n"
        self.fails("manifest out of date")

    def advisory_lines(self) -> str:
        return "".join(
            f"warning: ComparatorChallenges/{n}.lean: imports `Mathlib.{n}{i}` from "
            "package `mathlib`, which is designed for use with the module system; "
            "consider adding `module` to the start of this file\n"
            for i, n in enumerate(("A", "A", "B"))
        )

    def test_module_system_warning_fails_below_v4_36_0(self) -> None:
        os.environ["FAKE_BUILD_ERR"] += self.advisory_lines()
        self.fails("module system")

    def test_module_system_warnings_are_counted_per_comparator_from_v4_36_0(
        self,
    ) -> None:
        os.environ["FAKE_BUILD_ERR"] += self.advisory_lines()
        cfg = dataclasses.replace(self.cfg, toolchain="leanprover/lean4:v4.36.0")
        counts: dict[str, int] = {}
        audit_external._c3_build(self.ctx(cfg=cfg), audit_external.Evidence(), counts)
        self.assertEqual(
            counts, {"A.module_system_warnings": 2, "B.module_system_warnings": 1}
        )

    def test_a_sorry_warning_in_another_file_fails(self) -> None:
        os.environ["FAKE_BUILD_ERR"] += f"Mathlib/X.lean:1:1: warning: {SORRY}\n"
        self.fails("Mathlib/X.lean")

    def test_a_missing_sorry_warning_fails(self) -> None:
        os.environ["FAKE_BUILD_ERR"] = self.sorry_warnings("A")
        self.fails(r"B: 0 .*sorry")

    def test_a_second_sorry_warning_fails(self) -> None:
        os.environ["FAKE_BUILD_ERR"] += self.sorry_warnings("A")
        self.fails(r"A: 2 .*sorry")

    def test_a_lean_crash_during_the_challenge_build_is_an_error(self) -> None:
        crashed = audit_external.Proc(
            1, "error: Lean exited with code 139\n", "", None, False, None
        )
        with (
            mock.patch.object(audit_external, "_run_in_tree", return_value=crashed),
            self.assertRaisesRegex(audit_external.ToolError, "exit code 139"),
        ):
            audit_external._c3_build(self.ctx(), audit_external.Evidence(), {})

    def test_build_failure_fails(self) -> None:
        os.environ["FAKE_BUILD_RC"] = "1"
        os.environ["FAKE_BUILD_ERR"] = "error: boom\n"
        self.fails("boom")

    def test_nothing_is_exported_after_a_failed_build(self) -> None:
        os.environ["FAKE_BUILD_RC"] = "1"
        self.c3()
        self.assertFalse(self.export_path("A").exists())

    def test_zero_declaration_export_fails(self) -> None:
        self.canned("A", '{"meta":{}}\n')
        self.fails(r"A: .*0 declarations")

    def test_missing_pinned_theorem_fails(self) -> None:
        self.canned("B", ndjson(["Other.thm"]))
        self.fails(r"B: .*B\.thm")

    def test_export_exit_failure_fails(self) -> None:
        os.environ["FAKE_EXPORT_RC"] = "2"
        self.fails("exited 2")

    def test_matching_reference_is_recorded(self) -> None:
        self.c3()
        digest = hashlib.sha256(self.export_path("A").read_bytes()).hexdigest()
        ctx = self.with_cmps(
            self.comparator("A", reference_challenge_export_sha256=digest),
            self.comparator("B"),
        )
        os.environ["FAKE_BUILD_ERR"] = self.sorry_warnings("A", "B")
        result = self.c3(ctx)
        self.assertEqual(result.status, "pass")
        self.assertIn("A: match", result.detail)
        self.assertIn("B: unattested", result.detail)

    def test_a_differing_reference_fails(self) -> None:
        ctx = self.with_cmps(
            self.comparator("A", reference_challenge_export_sha256="0" * 64),
            self.comparator("B"),
        )
        result = self.fails("A: .*mismatch", ctx)
        self.assertIn("A: mismatch", result.detail)

    def test_absent_reference_is_unattested_and_passes(self) -> None:
        result = self.c3()
        self.assertEqual(result.status, "pass")
        self.assertIn("A: unattested", result.detail)

    def test_missing_lean4export_is_an_error(self) -> None:
        result = audit_external.check_c3(self.ctx(tools={}))
        self.assertEqual(result.status, "error")
        self.assertIn("lean4export", result.reason)

    def test_binary_outside_the_tools_directory_is_a_failure(self) -> None:
        result = audit_external.check_c3(
            self.ctx(tools={"lean4export": self.tmp / "x"})
        )
        self.assertEqual(result.status, "fail")

    def test_a_comparator_without_targets_fails(self) -> None:
        ctx = self.with_cmps(self.comparator("A", targets=None))
        os.environ["FAKE_BUILD_ERR"] = self.sorry_warnings("A")
        self.fails("targets", ctx)

    def test_an_empty_targets_file_fails(self) -> None:
        (self.repo / "audits" / "t" / "A.targets.txt").write_text("\n")
        self.fails("targets")

    def test_timeout_is_an_error(self) -> None:
        timed_out = audit_external.Proc(
            rc=-9, out="", err="", peak_rss_kb=None, timed_out=True, signal=9
        )
        with mock.patch.object(audit_external, "run_sandboxed", return_value=timed_out):
            result = self.c3()
        self.assertEqual(result.status, "error")
        self.assertIn("timed out", result.reason)

    def test_a_killed_build_is_an_error(self) -> None:
        killed = audit_external.Proc(
            rc=137, out="", err="", peak_rss_kb=1, timed_out=False, signal=9
        )
        with mock.patch.object(audit_external, "run_sandboxed", return_value=killed):
            result = self.c3()
        self.assertEqual(result.status, "error")

    def test_a_sandbox_that_never_started_is_an_error(self) -> None:
        os.environ["FAKE_BWRAP_FAIL"] = "1"
        write_exec(self.bin / "bwrap", FAKE_BWRAP)
        self.assertEqual(self.c3().status, "error")

    def test_truncated_build_output_is_an_error(self) -> None:
        cut = audit_external.Proc(
            rc=0,
            out="",
            err="",
            peak_rss_kb=1,
            timed_out=False,
            signal=None,
            truncated_bytes=5,
        )
        with mock.patch.object(audit_external, "run_sandboxed", return_value=cut):
            result = self.c3()
        self.assertEqual(result.status, "error")
        self.assertIn("truncated", result.reason)

    def test_a_comparator_named_mismatchy_that_matches_passes(self) -> None:
        digest = hashlib.sha256(ndjson(["A.thm", "Nat.add"]).encode()).hexdigest()
        cmp = dataclasses.replace(
            self.comparator("A", reference_challenge_export_sha256=digest),
            name="mismatchy",
        )
        os.environ["FAKE_BUILD_ERR"] = self.sorry_warnings("A")
        result = self.c3(self.with_cmps(cmp))
        self.assertIn("mismatchy: match", result.detail)
        self.assertEqual((result.status, result.reason), ("pass", ""))

    def test_a_symlinked_export_fails(self) -> None:
        real = audit_external.run_sandboxed
        other = self.tmp / "other.ndjson"
        other.write_text(ndjson(["A.thm"]), encoding="utf-8")

        def swap(cmd: list[str], **kw: Any) -> Any:
            proc = real(cmd, **kw)
            if kw["label"] == "c3export0":
                path = self.export_path("A")
                path.unlink()
                path.symlink_to(other)
            return proc

        with mock.patch.object(audit_external, "run_sandboxed", side_effect=swap):
            self.fails("not a regular file")

    def test_a_missing_export_file_fails(self) -> None:
        real = audit_external.run_sandboxed

        def drop(cmd: list[str], **kw: Any) -> Any:
            proc = real(cmd, **kw)
            if kw["label"] == "c3export0":
                self.export_path("A").unlink()
            return proc

        with mock.patch.object(audit_external, "run_sandboxed", side_effect=drop):
            self.fails("not a regular file")

    def test_a_not_runnable_step_is_an_error(self) -> None:
        for rc in (126, 127):
            proc = audit_external.Proc(
                rc=rc, out="", err="", peak_rss_kb=1, timed_out=False, signal=None
            )
            with mock.patch.object(audit_external, "run_sandboxed", return_value=proc):
                result = self.c3()
            self.assertEqual(result.status, "error", rc)
            self.assertIn(str(rc), result.reason)

    def test_peak_is_the_maximum_over_the_steps(self) -> None:
        real = audit_external.run_sandboxed
        peaks = iter([100, 300, 200])

        def measured(cmd: list[str], **kw: Any) -> Any:
            proc = real(cmd, **kw)
            proc.peak_rss_kb = next(peaks)
            return proc

        with mock.patch.object(audit_external, "run_sandboxed", side_effect=measured):
            result = self.c3()
        self.assertEqual((result.status, result.peak_rss_kb), ("pass", 300))

    def test_the_log_holds_build_and_export_output(self) -> None:
        os.environ["FAKE_BUILD_OUT"] = "build-stdout-marker\n"
        result = self.c3()
        self.assertEqual(result.log, "logs/C3.log")
        text = (self.run_dir / "logs" / "C3.log").read_text()
        self.assertIn("build-stdout-marker", text)
        self.assertIn(SORRY, text)
        self.assertIn("exporter stderr", text)

    def test_the_log_is_written_for_a_failed_step_too(self) -> None:
        os.environ["FAKE_BUILD_RC"] = "1"
        os.environ["FAKE_BUILD_ERR"] = "error: boom\n"
        result = self.c3()
        self.assertEqual(result.log, "logs/C3.log")
        self.assertIn("boom", (self.run_dir / "logs" / "C3.log").read_text())

    def test_no_step_means_no_log(self) -> None:
        ctx = self.with_cmps(self.comparator("A", challenge_module=None))
        result = self.c3(ctx)
        self.assertEqual((result.status, result.log), ("fail", ""))
        self.assertFalse((self.run_dir / "logs").exists())

    def test_build_and_export_get_the_build_timeout(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            self.c3()
        timeouts = {c.kwargs["timeout"] for c in spy.call_args_list}
        self.assertEqual(timeouts, {audit_external.BUILD_TIMEOUT})


SANITY = """import ComparatorChallenges.A
-- example : True := trivial
/- axiom hidden : False -/
/-- docstring with the word example -/
theorem s1 : True := trivial
theorem s2 : 1 = 1 := rfl
#print axioms s1
#print axioms s2
"""
GOOD_LEAN_OUT = (
    "'s1' does not depend on any axioms\n"
    "'s2' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
)


class C4Tests(ExportCase):
    def setUp(self) -> None:
        super().setUp()
        self.set_sanity(SANITY)
        os.environ["FAKE_LEAN_OUT"] = GOOD_LEAN_OUT

    def set_sanity(self, text: str) -> None:
        self.written = text.encode()
        (self.run_dir / "pristine" / "Sanity.lean").write_bytes(self.written)

    def ctx(self, **extra: Any) -> Any:
        ctx = super().ctx(**extra)
        # what the audit froze and wrote
        ctx.sanity_bytes = self.written
        return ctx

    def c4(self, ctx: Any = None) -> Any:
        return audit_external.check_c4(ctx or self.ctx())

    def fails(self, regex: str, ctx: Any = None) -> Any:
        result = self.c4(ctx)
        self.assertEqual((result.id, result.status), ("C4", "fail"), result.reason)
        self.assertRegex(result.reason, regex)
        return result

    def test_both_print_forms_pass(self) -> None:
        result = self.c4()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(result.counts, {"theorems": 2})

    def test_sanity_hash_is_recorded(self) -> None:
        digest = hashlib.sha256(SANITY.encode()).hexdigest()
        self.assertIn(digest, self.c4().detail)

    def test_command_and_writable_set(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            self.c4()
        call = spy.call_args
        self.assertEqual(call.args[0], [f"{SOL_TOOLCHAIN_DIR}/lean", "Sanity.lean"])
        sb = call.kwargs["sandbox"]
        self.assertEqual(sb.writable, ())
        self.assertEqual(sb.overlay_tree, "pristine")
        self.assertEqual(call.kwargs["cwd_inside"], "/w/pristine")

    def test_sorry_ax_fails(self) -> None:
        os.environ["FAKE_LEAN_OUT"] = (
            "'s1' depends on axioms: [sorryAx]\n's2' does not depend on any axioms\n"
        )
        self.fails("sorryAx")

    def test_missing_result_fails(self) -> None:
        os.environ["FAKE_LEAN_OUT"] = "'s1' does not depend on any axioms\n"
        self.fails("s2")

    def test_unexpected_result_fails(self) -> None:
        os.environ["FAKE_LEAN_OUT"] = (
            GOOD_LEAN_OUT + "'s3' does not depend on any axioms\n"
        )
        self.fails("s3")

    def test_an_extra_line_fails(self) -> None:
        os.environ["FAKE_LEAN_OUT"] = GOOD_LEAN_OUT + "some other message\n"
        self.fails("#print axioms")

    def test_empty_output_fails(self) -> None:
        os.environ["FAKE_LEAN_OUT"] = ""
        self.fails("s1")

    def test_stderr_output_fails(self) -> None:
        os.environ["FAKE_LEAN_ERR"] = "warning: x\n"
        self.fails("stderr")

    def test_lean_failure_fails(self) -> None:
        os.environ["FAKE_LEAN_RC"] = "1"
        self.fails("exited 1")

    def test_example_command_fails(self) -> None:
        self.set_sanity(SANITY + "example : True := trivial\n")
        self.fails("example")

    def test_axiom_command_fails(self) -> None:
        self.set_sanity(SANITY + "axiom bad : False\n")
        self.fails("axiom")

    def test_axiom_modifier_form_fails(self) -> None:
        self.set_sanity(SANITY + "private axiom bad : False\n")
        self.fails("axiom")

    def test_example_in_a_string_or_comment_is_not_a_command(self) -> None:
        text = (
            SANITY
            + '/- nested /- example -/ axiom -/\ndef msg : String := "example axiom"\n'
        )
        self.set_sanity(text)
        self.assertEqual(self.c4().status, "pass")

    def test_an_undeclared_sanity_theorem_fails(self) -> None:
        self.set_sanity(SANITY.replace("theorem s2", "-- theorem s2\ndef x"))
        self.fails("s2")

    def test_an_extra_declared_theorem_fails(self) -> None:
        self.set_sanity(SANITY + "theorem s3 : True := trivial\n")
        self.fails("s3")

    def test_a_lemma_counts_as_a_declared_theorem(self) -> None:
        self.set_sanity(SANITY + "lemma s3 : True := trivial\n")
        self.fails("s3")

    def test_no_sanity_theorems_is_a_failure(self) -> None:
        cfg = dataclasses.replace(self.cfg, sanity_theorems=())
        self.set_sanity("import X\n")
        self.fails("no sanity", self.ctx(cfg=cfg))

    def test_missing_sanity_file_fails(self) -> None:
        (self.run_dir / "pristine" / "Sanity.lean").unlink()
        self.fails("Sanity.lean")

    def test_unterminated_comment_fails(self) -> None:
        self.set_sanity(SANITY + "/- never closed\n")
        self.fails("comment")

    def test_raw_strings_hide_commands(self) -> None:
        text = (
            SANITY
            + 'def r1 : String := r#"example axiom "quoted" "#\ndef r2 := r"axiom"\n'
        )
        self.set_sanity(text)
        self.assertEqual(self.c4().status, "pass")

    def test_a_raw_string_has_no_escapes(self) -> None:
        self.set_sanity(SANITY + 'def r1 := r"a\\"\naxiom bad : False\n')
        self.fails("axiom")

    def test_unterminated_string_names_the_file_once(self) -> None:
        self.set_sanity(SANITY + 'def r1 := r#"open "\n')
        result = self.fails("unterminated string literal")
        self.assertEqual(result.reason.count("Sanity.lean"), 1)

    def test_timeout_is_an_error(self) -> None:
        timed_out = audit_external.Proc(
            rc=-9, out="", err="", peak_rss_kb=None, timed_out=True, signal=9
        )
        with mock.patch.object(audit_external, "run_sandboxed", return_value=timed_out):
            result = self.c4()
        self.assertEqual(result.status, "error")

    def test_flat_file_is_required(self) -> None:
        for word in ("namespace", "section", "private", "protected"):
            with self.subTest(word=word):
                self.set_sanity(SANITY + f"{word} X\n")
                self.fails(rf"`{word}`.*flat|flat.*`{word}`")

    def test_commands_that_could_change_meaning_are_refused(self) -> None:
        for word in (
            "#eval 1",
            "run_cmd pure ()",
            "run_tac pure ()",
            'elab "x" : command => pure ()',
            'macro "x" : command => `(#check 1)',
            "macro_rules | `(x) => `(#check 1)",
            "elab_rules : command | `(x) => pure ()",
            'syntax "x" : command',
            'notation "x" => 1',
            "initialize foo : Nat <- pure 1",
            "builtin_initialize foo : Nat <- pure 1",
            "set_option autoImplicit true",
        ):
            with self.subTest(word=word):
                self.set_sanity(SANITY + f"{word}\n")
                self.fails("`" + word.split()[0] + "`")

    def test_open_is_allowed(self) -> None:
        self.set_sanity(SANITY + "open Nat in\ntheorem s3 : True := trivial\n")
        os.environ["FAKE_LEAN_OUT"] = (
            GOOD_LEAN_OUT + "'s3' does not depend on any axioms\n"
        )
        cfg = dataclasses.replace(self.cfg, sanity_theorems=("s1", "s2", "s3"))
        self.assertEqual(self.c4(self.ctx(cfg=cfg)).status, "fail")  # no #print for s3
        self.set_sanity(
            SANITY + "open Nat\ntheorem s3 : True := trivial\n#print axioms s3\n"
        )
        self.assertEqual(self.c4(self.ctx(cfg=cfg)).status, "pass")

    def test_each_name_needs_exactly_one_print_command(self) -> None:
        self.set_sanity(SANITY.replace("#print axioms s2\n", ""))
        self.fails(r"#print axioms.*s1")
        self.set_sanity(SANITY + "#print axioms s1\n")
        self.fails(r"#print axioms")

    def test_a_print_command_for_an_unknown_name_fails(self) -> None:
        self.set_sanity(SANITY + "#print axioms Nat.add\n")
        self.fails("Nat.add")

    def test_a_print_in_a_comment_does_not_count(self) -> None:
        self.set_sanity(SANITY.replace("#print axioms s2\n", "-- #print axioms s2\n"))
        self.fails(r"#print axioms")

    def test_char_literal_quote_does_not_hide_an_example(self) -> None:
        self.set_sanity(SANITY + "def c : Char := '\"'\nexample : True := trivial\n")
        self.fails("example")

    def test_char_literal_quote_does_not_raise_a_false_refusal(self) -> None:
        self.set_sanity(SANITY + "def c : Char := '\"'\n-- example : True := trivial\n")
        self.assertEqual(self.c4().status, "pass")

    def test_escaped_char_literal_quote_is_handled(self) -> None:
        self.set_sanity(SANITY + "def c : Char := '\\\"'\n-- example\n")
        self.assertEqual(self.c4().status, "pass")

    def test_run_gets_the_sanity_timeout(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            self.c4()
        self.assertEqual(spy.call_args.kwargs["timeout"], audit_external.SANITY_TIMEOUT)

    def test_a_not_runnable_step_is_an_error(self) -> None:
        proc = audit_external.Proc(
            rc=127, out="", err="", peak_rss_kb=1, timed_out=False, signal=None
        )
        with mock.patch.object(audit_external, "run_sandboxed", return_value=proc):
            self.assertEqual(self.c4().status, "error")

    def test_peak_and_log_are_recorded(self) -> None:
        real = audit_external.run_sandboxed

        def measured(cmd: list[str], **kw: Any) -> Any:
            proc = real(cmd, **kw)
            proc.peak_rss_kb = 777
            return proc

        with mock.patch.object(audit_external, "run_sandboxed", side_effect=measured):
            result = self.c4()
        self.assertEqual((result.status, result.peak_rss_kb), ("pass", 777))
        self.assertEqual(result.log, "logs/C4.log")
        self.assertIn(
            "depends on axioms", (self.run_dir / "logs" / "C4.log").read_text()
        )

    def test_the_log_is_written_when_the_check_fails(self) -> None:
        os.environ["FAKE_LEAN_OUT"] = "garbage\n"
        result = self.fails("#print axioms")
        self.assertEqual(result.log, "logs/C4.log")
        self.assertIn("garbage", (self.run_dir / "logs" / "C4.log").read_text())


class AppendExportHashTests(WorkspaceCase):
    def test_line_format_and_append(self) -> None:
        ctx = self.ctx()
        first = self.run_dir / "exports" / "challenge" / "A.ndjson"
        second = self.run_dir / "exports" / "challenge" / "B.ndjson"
        first.parent.mkdir(parents=True)
        first.write_bytes(b"one")
        second.write_bytes(b"two")
        got = audit_external.append_export_hash(ctx, first)
        audit_external.append_export_hash(ctx, second)
        self.assertEqual(got, hashlib.sha256(b"one").hexdigest())
        lines = (self.run_dir / "exports.sha256").read_text().splitlines()
        self.assertEqual(
            lines,
            [
                f"{hashlib.sha256(b'one').hexdigest()}  exports/challenge/A.ndjson",
                f"{hashlib.sha256(b'two').hexdigest()}  exports/challenge/B.ndjson",
            ],
        )


FAKE_SOL_LAKE = """#!/bin/sh
case "$PWD" in
  "${FAKE_W:?FAKE_W unset}"/*) ;;
  *) echo "fake lake outside FAKE_W: $PWD" >&2; exit 98 ;;
esac
printf 'LAKE %s :: %s\\n' "$PWD" "$*" >> "$FAKE_LAKE_LOG"
case "$3" in
  build) eval "$FAKE_BUILD_SCRIPT"; exit "${FAKE_BUILD_RC:-0}" ;;
  env) exit "${FAKE_ENV_RC:-0}" ;;
esac
exit 1
"""
FAKE_LOGGING_BWRAP = FAKE_EXPORT_BWRAP.replace(
    "cwd=$(",
    """if [ -n "$FAKE_LOG" ]; then
  { printf '%s\\n' "$@"; printf '%s\\n' =====; printf '%s\\n' "$opts"; } >> "$FAKE_LOG"
fi
cwd=$(""",
    1,
)
C5_MODULES = ("Beal.A", "Beal.B", "Beal.C")
BUILD = ".lake/build"


def build_script(modules: tuple[str, ...] = C5_MODULES, extra: str = "") -> str:
    lines = []
    for name in modules:
        *dirs, leaf = name.split(".")
        folder = f"{BUILD}/lib/lean/{'/'.join(dirs)}"
        lines.append(
            f"mkdir -p {folder}; printf 'olean %s' {name} > {folder}/{leaf}.olean"
        )
        lines.append(f"printf 'ilean' > {folder}/{leaf}.ilean")
        for suffix in ("olean.private", "olean.server"):
            lines.append(f"printf 'x' > {folder}/{leaf}.{suffix}")
        ir = f"{BUILD}/ir/{'/'.join(dirs)}"
        lines.append(
            f"mkdir -p {ir}; printf 'c' > {ir}/{leaf}.c; printf 'h' > {ir}/{leaf}.hash"
        )
    return "\n".join(lines) + "\n" + extra


class SolCase(WorkspaceCase):
    """A fake lake that builds canned files into the bound sol/.lake/build."""

    def setUp(self) -> None:
        super().setUp()
        write_exec(self.bin / "bwrap", FAKE_EXPORT_BWRAP)
        write_exec(self.bin / "lake", FAKE_SOL_LAKE)
        for name in ("FAKE_BUILD_RC", "FAKE_ENV_RC"):
            os.environ.pop(name, None)
        os.environ["FAKE_W"] = str(self.run_dir)
        os.environ["FAKE_BUILD_SCRIPT"] = build_script()
        (self.run_dir / "sol").mkdir()
        audit_external._mount_points(self.run_dir, audit_external.SOL_MOUNTS)
        self.cfg = dataclasses.replace(self.cfg, expected_modules=len(C5_MODULES))
        self.closure = dict.fromkeys(C5_MODULES)

    def ctx(self, **extra: Any) -> Any:
        extra.setdefault("closure", self.closure)
        return super().ctx(**extra)

    def build(self) -> Path:
        return self.run_dir / "sol" / ".lake" / "build"

    def manifest(self) -> list[str]:
        return (self.run_dir / "manifest.txt").read_text().splitlines()


class PrepSolTests(SolCase):
    def test_command_and_writable_set(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            audit_external.prep_sol(self.ctx())
        call = spy.call_args
        self.assertEqual(call.args[0], ["lake", "-f", "lakefile.toml", "env", "true"])
        sb = call.kwargs["sandbox"]
        self.assertEqual(sb.writable, ("sol/.lake/config",))
        self.assertEqual(sb.overlay_tree, "sol")
        self.assertEqual(call.kwargs["cwd_inside"], "/w/sol")

    def test_recorded_bwrap_binds_only_the_config(self) -> None:
        os.environ["FAKE_LOG"] = str(self.tmp / "bwrap.log")
        write_exec(self.bin / "bwrap", FAKE_LOGGING_BWRAP)
        audit_external.prep_sol(self.ctx())
        argv = (self.tmp / "bwrap.log").read_text().splitlines()
        binds = [v for v in flag_values(argv, "--bind") if "/.lake/" in v[1]]
        self.assertEqual(
            binds, [(f"{self.run_dir}/sol/.lake/config", "/w/sol/.lake/config")]
        )

    def test_nonzero_exit_is_a_setup_failure(self) -> None:
        os.environ["FAKE_ENV_RC"] = "1"
        with self.assertRaises(audit_external.SetupError):
            audit_external.prep_sol(self.ctx())

    def test_unstartable_sandbox_is_a_tool_error(self) -> None:
        os.environ["FAKE_BWRAP_FAIL"] = "1"
        write_exec(self.bin / "bwrap", FAKE_BWRAP)
        with self.assertRaises(audit_external.ToolError):
            audit_external.prep_sol(self.ctx())

    def test_missing_tool_is_a_tool_error(self) -> None:
        write_exec(self.bin / "lake", "#!/bin/sh\nexit 127\n")
        with self.assertRaises(audit_external.ToolError):
            audit_external.prep_sol(self.ctx())

    def test_log_is_written(self) -> None:
        audit_external.prep_sol(self.ctx())
        self.assertTrue((self.run_dir / "logs" / "prep.log").is_file())


class C5Tests(SolCase):
    def c5(self, ctx: Any = None) -> Any:
        return audit_external.check_c5(ctx or self.ctx())

    def fails(self, regex: str) -> Any:
        result = self.c5()
        self.assertEqual((result.id, result.status), ("C5", "fail"), result.reason)
        self.assertRegex(result.reason, regex)
        return result

    def test_clean_build_passes_with_counts(self) -> None:
        result = self.c5()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(result.counts, {"modules": 3, "files": 18})

    def test_command_and_writable_set(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            self.c5()
        call = spy.call_args
        self.assertEqual(
            call.args[0],
            ["lake", "-f", "lakefile.toml", "build", "--wfail", "AuditSolution"],
        )
        sb = call.kwargs["sandbox"]
        self.assertEqual(sb.writable, ("sol/.lake/build",))
        self.assertEqual(sb.overlay_tree, "sol")
        self.assertEqual(call.kwargs["cwd_inside"], "/w/sol")

    def test_manifest_is_sorted_with_one_olean_per_module(self) -> None:
        self.c5()
        lines = self.manifest()
        paths = [line[66:] for line in lines]
        self.assertEqual(paths, sorted(paths))
        self.assertEqual(
            [p for p in paths if p.endswith(".olean")],
            [f"lib/lean/Beal/{m}.olean" for m in "ABC"],
        )
        first = lines[0]
        digest = hashlib.sha256((self.build() / first[66:]).read_bytes()).hexdigest()
        self.assertEqual(first[:66], digest + "  ")

    def test_private_and_server_oleans_are_not_modules(self) -> None:
        extra = f"printf x > {BUILD}/lib/lean/Beal/Ghost.olean.private\n"
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(extra=extra)
        self.assertEqual(self.c5().status, "pass")
        listed = "".join(self.manifest())
        self.assertIn("Ghost.olean.private", listed)

    def test_recorded_bwrap_binds_only_the_build(self) -> None:
        os.environ["FAKE_LOG"] = str(self.tmp / "bwrap.log")
        write_exec(self.bin / "bwrap", FAKE_LOGGING_BWRAP)
        self.assertEqual(self.c5().status, "pass")
        argv = (self.tmp / "bwrap.log").read_text().splitlines()
        binds = [v for v in flag_values(argv, "--bind") if "/.lake/" in v[1]]
        self.assertEqual(
            binds, [(f"{self.run_dir}/sol/.lake/build", "/w/sol/.lake/build")]
        )
        self.assertIn((str(self.run_dir), "/w"), flag_values(argv, "--ro-bind"))

    def test_detail_carries_the_manifest_hash(self) -> None:
        result = self.c5()
        digest = hashlib.sha256(
            (self.run_dir / "manifest.txt").read_bytes()
        ).hexdigest()
        self.assertIn(digest, result.detail)

    def test_log_is_written(self) -> None:
        self.assertEqual(self.c5().log, "logs/C5.log")

    def test_924_modules_fail(self) -> None:
        self.cfg = dataclasses.replace(self.cfg, expected_modules=925)
        result = self.fails("925")
        self.assertEqual(result.counts["modules"], 3)

    def test_a_module_missing_from_the_build_fails(self) -> None:
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(C5_MODULES[:2])
        self.fails("Beal.C")

    def test_an_extra_built_module_fails(self) -> None:
        os.environ["FAKE_BUILD_SCRIPT"] = build_script((*C5_MODULES, "Beal.D"))
        self.fails("Beal.D")

    def test_deep_module_names_map_to_dotted_names(self) -> None:
        mods = ("Beal.Sub.A", "Beal.B")
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(mods)
        self.cfg = dataclasses.replace(self.cfg, expected_modules=2)
        result = self.c5(self.ctx(closure=dict.fromkeys(mods)))
        self.assertEqual(result.status, "pass", result.reason)

    def test_a_path_with_a_space_fails(self) -> None:
        extra = f"printf x > '{BUILD}/lib/lean/Beal/a b.trace'\n"
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(extra=extra)
        self.fails("character")
        self.assertFalse((self.run_dir / "manifest.txt").exists())

    def test_a_path_with_a_newline_fails(self) -> None:
        extra = f"printf x > \"{BUILD}/lib/lean/Beal/$(printf 'a\\nb').trace\"\n"
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(extra=extra)
        self.fails("character")

    def test_a_directory_with_a_bad_name_fails(self) -> None:
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(
            extra=f"mkdir '{BUILD}/we ird'\n"
        )
        self.fails("character")

    def test_a_symlink_fails(self) -> None:
        extra = f"ln -s /etc/hostname {BUILD}/lib/lean/Beal/link.trace\n"
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(extra=extra)
        self.fails("symlink")

    def test_a_symlinked_directory_fails(self) -> None:
        extra = f"ln -s /etc {BUILD}/linkdir\n"
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(extra=extra)
        self.fails("symlink")

    def test_a_fifo_fails(self) -> None:
        extra = f"mkfifo {BUILD}/lib/lean/Beal/pipe.trace\n"
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(extra=extra)
        self.fails("not a regular file")

    def crash(self, *lines: str) -> Any:
        """C5 over a build that prints `lines` and exits 1."""
        shown = " ".join(shlex.quote(line) for line in lines)
        os.environ["FAKE_BUILD_SCRIPT"] = f"printf '%s\\n' {shown}"
        os.environ["FAKE_BUILD_RC"] = "1"
        return self.c5()

    def test_a_lean_crash_during_the_build_is_an_error(self) -> None:
        for code in (129, 134, 137, 139):
            with self.subTest(code):
                result = self.crash(f"error: Lean exited with code {code}")
                self.assertEqual(result.status, "error", result.reason)
                self.assertIn(f"Lean crashed (exit code {code})", result.reason)

    def test_the_crash_line_on_stderr_alone_stays_a_fail(self) -> None:
        os.environ["FAKE_BUILD_SCRIPT"] = "echo 'error: Lean exited with code 137' >&2"
        os.environ["FAKE_BUILD_RC"] = "1"
        result = self.c5()
        self.assertEqual(result.status, "fail", result.reason)

    def test_a_compile_error_beside_a_crash_is_an_error(self) -> None:
        result = self.crash(
            "error: A.lean:1:0: type mismatch", "error: Lean exited with code 137"
        )
        self.assertEqual(result.status, "error", result.reason)

    def test_an_ordinary_exit_code_in_that_line_stays_a_fail(self) -> None:
        for line in (
            "error: Lean exited with code 1",
            "error: Lean exited with code 128",
            "info: error: Lean exited with code 137",
            "error: Lean exited with code 137 said the file",
        ):
            with self.subTest(line):
                result = self.crash(line)
                self.assertEqual(result.status, "fail", result.reason)

    def test_build_failure_fails(self) -> None:
        os.environ["FAKE_BUILD_RC"] = "1"
        self.fails("exited 1")

    def test_a_bwrap_that_does_not_start_is_an_error(self) -> None:
        os.environ["FAKE_BWRAP_FAIL"] = "1"
        write_exec(self.bin / "bwrap", FAKE_BWRAP)
        result = self.c5()
        self.assertEqual((result.id, result.status), ("C5", "error"))

    def test_an_empty_build_fails(self) -> None:
        os.environ["FAKE_BUILD_SCRIPT"] = ":"
        self.fails("Beal")


class VerifyManifestTests(SolCase):
    def setUp(self) -> None:
        super().setUp()
        self.assertEqual(audit_external.check_c5(self.ctx()).status, "pass")

    def verify(self) -> str | None:
        return audit_external.verify_manifest(self.ctx())

    def test_untouched_build_verifies(self) -> None:
        self.assertIsNone(self.verify())

    def test_a_changed_byte_is_named(self) -> None:
        path = self.build() / "lib/lean/Beal/B.olean"
        data = bytearray(path.read_bytes())
        data[0] ^= 1
        path.write_bytes(bytes(data))
        self.assertIn("lib/lean/Beal/B.olean", self.verify() or "")

    def test_an_added_file_is_named(self) -> None:
        (self.build() / "lib/lean/Beal/new.trace").write_bytes(b"x")
        self.assertIn("lib/lean/Beal/new.trace", self.verify() or "")

    def test_a_removed_file_is_named(self) -> None:
        (self.build() / "lib/lean/Beal/A.ilean").unlink()
        self.assertIn("lib/lean/Beal/A.ilean", self.verify() or "")

    def test_a_planted_symlink_is_reported(self) -> None:
        (self.build() / "lib/lean/Beal/A.ilean").unlink()
        os.symlink("/etc/hostname", self.build() / "lib/lean/Beal/A.ilean")
        self.assertIn("symlink", self.verify() or "")

    def test_a_duplicated_manifest_line_is_reported(self) -> None:
        path = self.run_dir / "manifest.txt"
        lines = path.read_text().splitlines()
        path.write_text("\n".join([*lines, lines[0]]) + "\n")
        self.assertIn("malformed", self.verify() or "")

    def test_a_missing_manifest_is_reported(self) -> None:
        (self.run_dir / "manifest.txt").unlink()
        self.assertIn("manifest.txt", self.verify() or "")

    def test_an_empty_manifest_is_reported(self) -> None:
        (self.run_dir / "manifest.txt").write_bytes(b"")
        self.assertIsNotNone(self.verify())


C6_SOURCE = """import Mathlib
theorem t : True := by
  sorry
-- axiom in a comment, sorry sorry
/- admit /- nested sorry -/ still comment unsafe -/
def s : String := "native_decide extern IO. sorry"
axiom bad : False
@[extern "c"] opaque f : Nat
@[implemented_by g] def h := 1
unsafe def u := 1
run_cmd pure ()
initialize x : IO.Ref Nat <- IO.mkRef 0
example : 1 = 1 := by decide +kernel
#print Lean.ofReduceBool
def skipKernelTC := 0
sorryAx myaxiom IO
"""


class C6Tests(SolCase):
    def put(self, name: str, text: str) -> None:
        *dirs, leaf = name.split(".")
        path = self.run_dir.joinpath("sol", *dirs, leaf + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def setUp(self) -> None:
        super().setUp()
        for name in C5_MODULES:
            self.put(name, "")

    def test_counts_whole_tokens_outside_comments_and_strings(self) -> None:
        self.put("Beal.A", C6_SOURCE)
        result = audit_external.check_c6(self.ctx())
        self.assertEqual((result.id, result.status, result.reason), ("C6", "pass", ""))
        self.assertEqual(
            result.counts,
            {
                "axiom": 1,
                "sorry": 1,
                "admit": 0,
                "native_decide": 0,
                "implemented_by": 1,
                "extern": 1,
                "ofReduceBool": 1,
                "skipKernelTC": 1,
                "run_cmd": 1,
                "initialize": 1,
                "IO.": 2,
                "unsafe": 1,
                "decide +kernel": 1,
            },
        )

    def test_counts_sum_over_the_closure(self) -> None:
        self.put("Beal.A", "axiom a : False\n")
        self.put("Beal.B", "axiom b : False\n")
        self.assertEqual(audit_external.check_c6(self.ctx()).counts["axiom"], 2)

    def test_never_fails_on_found_tokens(self) -> None:
        self.put("Beal.C", "axiom a : False\nsorry\nunsafe\n")
        self.assertEqual(audit_external.check_c6(self.ctx()).status, "pass")

    def test_runs_no_lean(self) -> None:
        audit_external.check_c6(self.ctx())
        self.assertEqual(self.lake_calls(), [])

    def test_identifier_substrings_do_not_count(self) -> None:
        self.put("Beal.A", "def axiomatic := 1\ndef my_sorry := 2\ndef sorry' := 3\n")
        counts = audit_external.check_c6(self.ctx()).counts
        self.assertEqual(sum(counts.values()), 0)

    def test_unreadable_closure_file_is_an_error_not_a_fail(self) -> None:
        (self.run_dir / "sol" / "Beal" / "A.lean").unlink()
        result = audit_external.check_c6(self.ctx())
        self.assertEqual((result.status, result.counts), ("error", {}))

    def counts(self, text: str) -> dict[str, int]:
        self.put("Beal.A", text)
        return audit_external.check_c6(self.ctx()).counts

    def test_raw_strings_hide_their_contents(self) -> None:
        text = (
            'def a := r"axiom sorry"\n'
            'def b := r#"say "sorry" and unsafe"#\n'
            'def c := r##"x "# sorry"##\n'
            'def d := r"a\\"\n'
            "axiom z : False\n"
        )
        counts = self.counts(text)
        self.assertEqual(
            (counts["axiom"], counts["sorry"], counts["unsafe"]), (1, 0, 0)
        )

    def test_an_identifier_ending_in_r_is_not_a_raw_string(self) -> None:
        self.assertEqual(self.counts('def bar := bar"sorry"\n')["sorry"], 0)
        self.assertEqual(self.counts("def r := 1\naxiom a : False\n")["axiom"], 1)

    def test_unterminated_raw_string_is_an_error(self) -> None:
        self.put("Beal.A", 'def a := r#"never closed "\n')
        result = audit_external.check_c6(self.ctx())
        self.assertEqual(result.status, "error")
        self.assertRegex(result.reason, "Beal.A: unterminated string literal")

    def test_io_needs_a_word_boundary(self) -> None:
        self.assertEqual(self.counts("def x := BaseIO.pure 1\n")["IO."], 0)

    def test_decide_kernel_forms(self) -> None:
        self.assertEqual(self.counts("by decide  +kernel\n")["decide +kernel"], 1)
        self.assertEqual(self.counts("by decide +kernel\n")["decide +kernel"], 1)
        text = "by decide (kernel := true)\n"
        self.assertEqual(self.counts(text)["decide +kernel"], 1)
        self.assertEqual(self.counts("by decide\n")["decide +kernel"], 0)

    def test_builtin_initialize_counts_as_initialize(self) -> None:
        text = "builtin_initialize x : Nat <- pure 0\ninitialize y : Nat <- pure 0\n"
        self.assertEqual(self.counts(text)["initialize"], 2)


FAKE_AUDIT_LAKE = """#!/bin/sh
printf 'LAKE %s :: %s\\n' "$PWD" "$*" >> "$FAKE_LAKE_LOG"
case "$3" in
  build) eval "$FAKE_BUILD_SCRIPT"; exit "${FAKE_BUILD_RC:-0}" ;;
  direct) ;;
  *) exit 1 ;;
esac
case "$(basename "$4")" in
  lean) printf '%s' "$FAKE_AX_OUT"; exit "${FAKE_AX_RC:-0}" ;;
  leanchecker) printf '%s' "$FAKE_LC_OUT"; printf '%s' "$FAKE_LC_ERR" >&2
    exit "${FAKE_LC_RC:-0}" ;;
  lean4lean)
    mod=$6
    if [ -f "$FAKE_L4L_DIR/$mod.sleep" ]; then
      echo $$ > "$FAKE_L4L_DIR/$mod.pid"
      exec sleep 60
    fi
    cat "$FAKE_L4L_DIR/$mod.out"
    if [ -f "$FAKE_L4L_DIR/$mod.err" ]; then cat "$FAKE_L4L_DIR/$mod.err" >&2; fi
    if [ -f "$FAKE_L4L_DIR/$mod.rc" ]; then exit "$(cat "$FAKE_L4L_DIR/$mod.rc")"; fi
    exit 0 ;;
esac
exit 1
"""
AUDIT_VARS = (
    "FAKE_AX_OUT",
    "FAKE_AX_RC",
    "FAKE_LC_OUT",
    "FAKE_LC_RC",
    "FAKE_LC_ERR",
)
SOL_TOOLCHAIN_DIR = "/home/audit/.elan/toolchains/leanprover--lean4---v4.34.1/bin"
AXIOM_LINE = "'{}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"


class AuditCase(SolCase):
    """C5 has run: a manifest exists, two comparators pin three theorems, the
    closure has headers, and the fake lake answers `env lean|leanchecker|lean4lean`."""

    def setUp(self) -> None:
        super().setUp()
        self.binary = self.cache / "audit-tools" / "tc" / "lean4lean"
        write_exec(self.bin / "lake", FAKE_AUDIT_LAKE)
        for name in AUDIT_VARS:
            os.environ.pop(name, None)
        self.l4l = self.tmp / "l4l"
        self.l4l.mkdir()
        os.environ["FAKE_L4L_DIR"] = str(self.l4l)
        self.cmps = (
            audit_external.Comparator(
                name="A",
                config="a.json",
                challenge="a.lean",
                solution_module="Beal.A",
                theorem_names=("Beal.A.thm",),
            ),
            audit_external.Comparator(
                name="B",
                config="b.json",
                challenge="b.lean",
                solution_module="Beal.B",
                theorem_names=("Beal.B.t1", "Beal.B.t2"),
            ),
        )
        self.cfg = dataclasses.replace(self.cfg, comparators=self.cmps)
        self.closure = {m: audit_external.Header((), True) for m in C5_MODULES}
        self.assertEqual(audit_external.check_c5(self.ctx()).status, "pass")
        self.lake_log.unlink()
        for m in C5_MODULES:
            self.l4l_module(m)

    def ctx(self, **extra: Any) -> Any:
        extra.setdefault("tools", {"lean4lean": self.binary})
        return super().ctx(**extra)

    def l4l_module(self, mod: str, text: str | None = None, rc: int = 0) -> None:
        if text is None:
            text = f"replaying {mod}\nchecked 5 declarations\n"
        (self.l4l / f"{mod}.out").write_text(text, encoding="utf-8")
        (self.l4l / f"{mod}.rc").write_text(str(rc), encoding="utf-8")

    def env_calls(self) -> list[str]:
        return [c for c in self.lake_calls() if " :: - - direct " in c]

    def fake_proc(self, rc: int = 0, out: str = "", **extra: Any) -> Any:
        kw: dict[str, Any] = {"peak_rss_kb": 10, "timed_out": False, "signal": None}
        kw.update(extra)
        return audit_external.Proc(rc, out, "", **kw)

    def spoil_build(self) -> None:
        path = self.build() / "lib/lean/Beal/B.olean"
        data = bytearray(path.read_bytes())
        data[0] ^= 1
        path.write_bytes(bytes(data))


class ManifestFirstMixin:
    """Each check refuses a build that no longer re-hashes to manifest.txt."""

    check: Any

    def test_a_changed_build_fails_before_any_tool_runs(self) -> None:
        case: Any = self
        case.spoil_build()
        result = self.check(case.ctx())
        case.assertEqual(result.status, "fail")
        case.assertIn("changed after C5", result.reason)
        case.assertEqual(case.env_calls(), [])


class ManifestSizeTests(unittest.TestCase):
    """R7: `manifest.txt` may be 64 MiB; every other file below a root stays at 16 MiB."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def sparse(self, name: str, size: int) -> None:
        with (self.root / name).open("wb") as handle:
            handle.truncate(size)

    def hashes(self) -> dict[str, str]:
        ctx: Any = types.SimpleNamespace(run_dir=self.root)
        return audit_external._manifest_hashes(ctx)

    def test_a_source_file_over_16_mib_is_refused(self) -> None:
        self.sparse("A.lean", (16 << 20) + 1)
        with self.assertRaisesRegex(
            audit_external.SetupError, r"A\.lean is larger than 16 MiB"
        ):
            audit_external._read_bytes(self.root, ["A.lean"])

    def test_a_manifest_over_16_mib_is_read(self) -> None:
        self.sparse("manifest.txt", (16 << 20) + 1)
        # Read, then judged: zeros are not a manifest line.
        with self.assertRaisesRegex(
            audit_external.SetupError, "malformed manifest line"
        ):
            self.hashes()

    def test_a_manifest_of_64_mib_is_read(self) -> None:
        self.sparse("manifest.txt", 64 << 20)
        data = audit_external._read_bytes(
            self.root, ["manifest.txt"], audit_external.MAX_MANIFEST_BYTES
        )
        self.assertEqual(len(data), 64 << 20)

    def test_a_manifest_over_64_mib_is_refused(self) -> None:
        self.sparse("manifest.txt", (64 << 20) + 1)
        with self.assertRaisesRegex(
            audit_external.SetupError, r"manifest\.txt is larger than 64 MiB"
        ):
            self.hashes()

    def test_a_small_manifest_is_parsed(self) -> None:
        digest = "a" * 64
        (self.root / "manifest.txt").write_text(f"{digest}  lib/A.olean\n", "ascii")
        self.assertEqual(self.hashes(), {"lib/A.olean": digest})


class WorkerCountTests(unittest.TestCase):
    def workers(self, jobs: Any, cpus: Any, gib: float) -> int:
        return int(audit_external.worker_count(jobs, cpus, int(gib * (1 << 30))))

    def test_cpu_bound(self) -> None:
        self.assertEqual(self.workers(None, 4, 256), 4)

    def test_memory_bound_is_available_over_eight_gib(self) -> None:
        self.assertEqual(self.workers(None, 48, 100), 12)

    def test_jobs_bound(self) -> None:
        self.assertEqual(self.workers(3, 48, 256), 3)

    def test_at_least_one(self) -> None:
        self.assertEqual(self.workers(None, 8, 3), 1)
        self.assertEqual(self.workers(None, None, 256), 1)

    def test_jobs_below_one_is_refused(self) -> None:
        for jobs in (0, -1):
            with self.subTest(jobs=jobs), self.assertRaises(ValueError):
                audit_external.worker_count(jobs, 4, 64 << 30)

    def test_unbounded_jobs_do_not_cap(self) -> None:
        self.assertEqual(self.workers(None, 4096, 1 << 20), 4096)

    def test_usable_cpus_follow_the_affinity_mask(self) -> None:
        with mock.patch.object(
            os, "sched_getaffinity", create=True, return_value={0, 1, 2}
        ):
            self.assertEqual(audit_external._usable_cpus(), 3)

    def test_usable_cpus_fall_back_to_the_machine_count(self) -> None:
        with (
            mock.patch.object(
                os, "sched_getaffinity", create=True, side_effect=OSError
            ),
            mock.patch.object(os, "cpu_count", return_value=7),
        ):
            self.assertEqual(audit_external._usable_cpus(), 7)
        with (
            mock.patch.object(
                os, "sched_getaffinity", create=True, side_effect=OSError
            ),
            mock.patch.object(os, "cpu_count", return_value=None),
        ):
            self.assertEqual(audit_external._usable_cpus(), 1)

    def test_meminfo_is_read_in_bytes(self) -> None:
        path = Path(tempfile.mkdtemp()) / "meminfo"
        self.addCleanup(shutil.rmtree, path.parent)
        path.write_text("MemTotal: 9 kB\nMemAvailable:  2048 kB\nX: 1 kB\n")
        self.assertEqual(audit_external.mem_available_bytes(path), 2048 * 1024)

    def test_unreadable_meminfo_is_a_tool_error(self) -> None:
        path = Path(tempfile.mkdtemp()) / "none"
        self.addCleanup(shutil.rmtree, path.parent)
        with self.assertRaises(audit_external.ToolError):
            audit_external.mem_available_bytes(path)
        path.write_text("MemTotal: 9 kB\n")
        with self.assertRaises(audit_external.ToolError):
            audit_external.mem_available_bytes(path)


class C7Tests(ManifestFirstMixin, AuditCase):
    check = staticmethod(lambda ctx: audit_external.check_c7(ctx))

    def setUp(self) -> None:
        super().setUp()
        os.environ["FAKE_AX_OUT"] = "".join(
            AXIOM_LINE.format(n) for n in ("Beal.A.thm", "Beal.B.t1", "Beal.B.t2")
        )

    def test_passes_and_is_labelled_corroboration(self) -> None:
        result = audit_external.check_c7(self.ctx())
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertIn("corroboration", result.detail)
        self.assertEqual(result.counts, {"theorems": 3})

    def test_host_writes_the_file_and_runs_lean_on_it(self) -> None:
        audit_external.check_c7(self.ctx())
        text = (self.run_dir / "sol" / "AuditAxioms.lean").read_text()
        self.assertEqual(
            text.splitlines(),
            [
                "import Beal.A",
                "import Beal.B",
                "#print axioms Beal.A.thm",
                "#print axioms Beal.B.t1",
                "#print axioms Beal.B.t2",
            ],
        )
        self.assertEqual(
            self.env_calls(),
            [
                (
                    f"LAKE {self.run_dir}/sol :: - - direct "
                    f"{SOL_TOOLCHAIN_DIR}/lean AuditAxioms.lean"
                )
            ],
        )

    def test_no_writable_bind(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            audit_external.check_c7(self.ctx())
        self.assertEqual(spy.call_args.kwargs["sandbox"].writable, ())
        self.assertEqual(spy.call_args.kwargs["cwd_inside"], "/w/sol")

    def test_both_forms_and_wrapped_lists_pass(self) -> None:
        os.environ["FAKE_AX_OUT"] = (
            "'Beal.A.thm' does not depend on any axioms\n"
            "'Beal.B.t1' depends on axioms: [propext, Classical.choice,\n"
            "  Quot.sound]\n"
            "'Beal.B.t2' depends on axioms: [propext]\n"
        )
        self.assertEqual(audit_external.check_c7(self.ctx()).status, "pass")

    def test_sorry_ax_fails(self) -> None:
        os.environ["FAKE_AX_OUT"] = (
            AXIOM_LINE.format("Beal.A.thm")
            + AXIOM_LINE.format("Beal.B.t1")
            + "'Beal.B.t2' depends on axioms: [propext, sorryAx]\n"
        )
        result = audit_external.check_c7(self.ctx())
        self.assertEqual(result.status, "fail")
        self.assertIn("sorryAx", result.reason)

    def test_a_missing_theorem_fails(self) -> None:
        os.environ["FAKE_AX_OUT"] = AXIOM_LINE.format("Beal.A.thm")
        result = audit_external.check_c7(self.ctx())
        self.assertEqual(result.status, "fail")
        self.assertIn("Beal.B.t1", result.reason)

    def test_an_extra_result_fails(self) -> None:
        os.environ["FAKE_AX_OUT"] += AXIOM_LINE.format("Other.x")
        self.assertEqual(audit_external.check_c7(self.ctx()).status, "fail")

    def test_other_stdout_fails(self) -> None:
        os.environ["FAKE_AX_OUT"] += "hello from an initializer\n"
        self.assertEqual(audit_external.check_c7(self.ctx()).status, "fail")

    def test_nonzero_exit_fails(self) -> None:
        os.environ["FAKE_AX_RC"] = "1"
        self.assertEqual(audit_external.check_c7(self.ctx()).status, "fail")

    def test_unrunnable_lean_is_an_error(self) -> None:
        os.environ["FAKE_AX_RC"] = "126"
        self.assertEqual(audit_external.check_c7(self.ctx()).status, "error")

    def c7_with(self, proc: Any) -> Any:
        with mock.patch.object(audit_external, "run_sandboxed", return_value=proc):
            return audit_external.check_c7(self.ctx())

    def test_truncated_output_with_exit_zero_is_an_error(self) -> None:
        proc = self.fake_proc(0, os.environ["FAKE_AX_OUT"], truncated_bytes=5)
        self.assertEqual(self.c7_with(proc).status, "error")

    def test_truncated_output_with_a_failing_exit_is_a_fail(self) -> None:
        proc = self.fake_proc(1, os.environ["FAKE_AX_OUT"], truncated_bytes=5)
        self.assertEqual(self.c7_with(proc).status, "fail")

    def test_reasons_name_c7_not_sanity(self) -> None:
        os.environ["FAKE_AX_OUT"] += "noise\n"
        reason = audit_external.check_c7(self.ctx()).reason
        self.assertIn("C7 axioms output", reason)
        self.assertNotIn("Sanity", reason)
        os.environ["FAKE_AX_OUT"] = AXIOM_LINE.format("Beal.A.thm")
        reason = audit_external.check_c7(self.ctx()).reason
        self.assertIn("the pinned theorem names", reason)
        self.assertNotIn("sanity_theorems", reason)

    def test_a_planted_symlink_is_not_followed(self) -> None:
        target = self.tmp / "victim.txt"
        target.write_text("keep", encoding="utf-8")
        link = self.run_dir / "sol" / "AuditAxioms.lean"
        os.symlink(target, link)
        self.assertEqual(audit_external.check_c7(self.ctx()).status, "pass")
        self.assertEqual(target.read_text(encoding="utf-8"), "keep")
        self.assertFalse(link.is_symlink())
        self.assertIn("import Beal.A", link.read_text(encoding="utf-8"))


class ReplayOnceTests(AuditCase):
    """R9: one replay per distinct solution module; a replay covers the whole closure."""

    def setUp(self) -> None:
        super().setUp()
        os.environ["FAKE_LC_OUT"] = (
            "replaying Beal.A with --fresh\nreplaying Beal.B with --fresh\n"
        )

    def with_modules(self, *modules: str | None) -> None:
        cmps = tuple(
            dataclasses.replace(self.cmps[0], name=f"c{i}", solution_module=m)
            for i, m in enumerate(modules)
        )
        self.cfg = dataclasses.replace(self.cfg, comparators=cmps)

    def run_c9(self) -> tuple[Any, list[str]]:
        """C9's result and the labels of the steps it ran."""
        with mock.patch.object(
            audit_external, "_run_step", wraps=audit_external._run_step
        ) as spy:
            result = audit_external.check_c9(self.ctx())
        return result, [c.args[3].label for c in spy.call_args_list]

    def replayed(self) -> list[str]:
        return [c.rsplit(" ", 1)[1] for c in self.env_calls()]

    def test_three_comparators_on_one_module_start_one_checker(self) -> None:
        self.with_modules("Beal.A", "Beal.A", "Beal.A")
        result, labels = self.run_c9()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(result.counts, {"modules": 1})
        self.assertEqual(self.replayed(), ["Beal.A"])
        self.assertEqual(labels, ["c9leanchecker0"])

    def test_two_modules_run_in_the_order_first_named(self) -> None:
        self.with_modules("Beal.B", "Beal.A", "Beal.B")
        result, labels = self.run_c9()
        self.assertEqual(result.counts, {"modules": 2})
        self.assertEqual(self.replayed(), ["Beal.B", "Beal.A"])
        self.assertEqual(labels, ["c9leanchecker0", "c9leanchecker1"])

    def test_a_comparator_without_a_module_among_shared_ones_runs_nothing(
        self,
    ) -> None:
        self.with_modules("Beal.A", None, "Beal.A")
        result, _ = self.run_c9()
        self.assertEqual(result.status, "fail")
        self.assertIn("a comparator has no solution_module", result.reason)
        self.assertEqual(self.env_calls(), [])


class C9Tests(ManifestFirstMixin, AuditCase):
    check = staticmethod(lambda ctx: audit_external.check_c9(ctx))

    def setUp(self) -> None:
        super().setUp()
        os.environ["FAKE_LC_OUT"] = (
            "replaying Beal.A with --fresh\nreplaying Beal.B with --fresh\n"
        )

    def test_passes_with_both_lines(self) -> None:
        result = audit_external.check_c9(self.ctx())
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(result.counts, {"modules": 2})

    def test_one_run_per_comparator_by_absolute_path(self) -> None:
        audit_external.check_c9(self.ctx())
        bin_dir = SOL_TOOLCHAIN_DIR
        self.assertEqual(
            [c.split(" :: ")[1] for c in self.env_calls()],
            [
                f"- - direct {bin_dir}/leanchecker -v --fresh Beal.A",
                f"- - direct {bin_dir}/leanchecker -v --fresh Beal.B",
            ],
        )

    def test_no_writable_bind(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            audit_external.check_c9(self.ctx())
        for call in spy.call_args_list:
            self.assertEqual(call.kwargs["sandbox"].writable, ())
            self.assertEqual(call.kwargs["cwd_inside"], "/w/sol")

    def test_a_comparator_without_a_solution_module_fails_and_runs_nothing(
        self,
    ) -> None:
        first, second = self.cmps
        self.cfg = dataclasses.replace(
            self.cfg,
            comparators=(dataclasses.replace(first, solution_module=None), second),
        )
        result = audit_external.check_c9(self.ctx())
        self.assertEqual(result.status, "fail")
        self.assertIn("a comparator has no solution_module", result.reason)
        self.assertEqual(self.env_calls(), [])

    def test_a_missing_line_fails(self) -> None:
        os.environ["FAKE_LC_OUT"] = "replaying Beal.A with --fresh\n"
        result = audit_external.check_c9(self.ctx())
        self.assertEqual(result.status, "fail")
        self.assertIn("Beal.B", result.reason)

    def test_extra_text_on_the_line_fails(self) -> None:
        os.environ["FAKE_LC_OUT"] = (
            "replaying Beal.A with --fresh\nreplaying Beal.B with --fresh now\n"
        )
        self.assertEqual(audit_external.check_c9(self.ctx()).status, "fail")

    def test_the_line_without_fresh_fails(self) -> None:
        os.environ["FAKE_LC_OUT"] = "replaying Beal.A\nreplaying Beal.B\n"
        self.assertEqual(audit_external.check_c9(self.ctx()).status, "fail")

    def test_nonzero_exit_fails_even_with_the_line(self) -> None:
        os.environ["FAKE_LC_RC"] = "1"
        self.assertEqual(audit_external.check_c9(self.ctx()).status, "fail")

    def test_unrunnable_tool_is_an_error(self) -> None:
        os.environ["FAKE_LC_RC"] = "127"
        self.assertEqual(audit_external.check_c9(self.ctx()).status, "error")


class C10Case(AuditCase):
    """AuditCase with no expected lists, four CPUs and memory for every worker."""

    def setUp(self) -> None:
        super().setUp()
        guard_hang(self, 30)
        # The fixture closure is synthetic: the committed beal-385 dupskip pin does not apply.
        self.cfg = dataclasses.replace(self.cfg, expected_dupskips=())
        for name, value in (
            ("_usable_cpus", 4),
            ("_mem_available", 64 << 30),
        ):
            patcher = mock.patch.object(audit_external, name, return_value=value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def run_c10(self, **extra: Any) -> Any:
        return audit_external.check_c10(self.ctx(**extra))

    def per_module(self, **by_module: Any) -> Any:
        """A run_sandboxed fake: each module's Proc, or a clean one."""

        def fake(cmd: list[str], **_k: Any) -> Any:
            mod = cmd[-1]
            if mod in by_module:
                return by_module[mod]
            return self.fake_proc(0, f"replaying {mod}\nchecked 1 declarations\n")

        return mock.patch.object(audit_external, "run_sandboxed", side_effect=fake)

    def says(self, mod: str, *lines: str, checked: int = 5) -> None:
        body = "".join(f"{line}\n" for line in lines)
        self.l4l_module(mod, f"replaying {mod}\n{body}checked {checked} declarations\n")


class C10Tests(ManifestFirstMixin, C10Case):
    check = staticmethod(lambda ctx: audit_external.check_c10(ctx))

    def test_passes_and_records_counts(self) -> None:
        result = self.run_c10()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(
            result.counts,
            {"modules": 3, "replays": 3, "dupskips": 0, "workers": 4},
        )
        self.assertEqual(len(self.env_calls()), 3)
        tails = sorted(c.split(" :: ")[1] for c in self.env_calls())
        self.assertEqual(
            tails,
            [f"- - direct /tools/tc/lean4lean -v {m}" for m in C5_MODULES],
        )

    def test_no_writable_bind(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            self.run_c10()
        for call in spy.call_args_list:
            self.assertEqual(call.kwargs["sandbox"].writable, ())
            self.assertEqual(call.kwargs["cwd_inside"], "/w/sol")

    def test_workers_follow_cpu_memory_and_jobs(self) -> None:
        self.assertEqual(self.run_c10(jobs=2).counts["workers"], 2)
        with mock.patch.object(audit_external, "_mem_available", return_value=9 << 30):
            self.assertEqual(self.run_c10().counts["workers"], 1)

    def scoped_limits(self) -> tuple[Any, list[int]]:
        """C10 with scopes on, and the MemoryMax of each module's scope."""
        limits: list[int] = []

        def fake_run(argv: list[str], **_kw: Any) -> Any:
            stats = argv[argv.index(audit_external.SCOPE_WRAPPER) + 2]
            Path(stats).write_text("peak=4096\noom=0\n", encoding="utf-8")
            limits.extend(
                int(a.partition("=")[2]) for a in argv if a.startswith("MemoryMax=")
            )
            said = f"replaying {argv[-1]}\nchecked 1 declarations\n"
            out = f"{audit_external.READY_LINE}\n{said}"
            return audit_external.Proc(0, out, "", None, False, None)

        with mock.patch.object(audit_external, "run", fake_run):
            return self.run_c10(scope=True, workers=3), limits

    def test_every_module_gets_eight_gib_whatever_is_available(self) -> None:
        with mock.patch.object(audit_external, "_mem_available") as available:
            result, limits = self.scoped_limits()
        self.assertEqual(result.status, "pass", result.reason)
        self.assertEqual(limits, [8 << 30] * 3)
        self.assertEqual(available.call_count, 0)

    def test_without_scopes_eight_gib_available_passes_and_sets_no_limit(
        self,
    ) -> None:
        with (
            mock.patch.object(audit_external, "_mem_available", return_value=8 << 30),
            mock.patch.object(
                audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
            ) as spy,
        ):
            result = self.run_c10()
        self.assertEqual(result.status, "pass", result.reason)
        self.assertEqual(
            [c.kwargs["sandbox"].memory_max for c in spy.call_args_list], [None] * 3
        )

    def test_import_only_module_passes_with_zero_declarations(self) -> None:
        self.closure["Beal.C"] = audit_external.Header((), False)
        self.l4l_module("Beal.C", "replaying Beal.C\nchecked 0 declarations\n")
        self.assertEqual(self.run_c10().status, "pass")

    def test_declaring_module_with_zero_declarations_fails(self) -> None:
        self.l4l_module("Beal.C", "replaying Beal.C\nchecked 0 declarations\n")
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertIn("Beal.C", result.reason)

    def test_an_earlier_forged_checked_line_is_ignored(self) -> None:
        self.l4l_module(
            "Beal.C",
            "checked 9 declarations\nreplaying Beal.C\nchecked 0 declarations\n",
        )
        self.assertEqual(self.run_c10().status, "fail")

    def test_a_trailing_forged_line_after_the_real_one_counts_as_last(self) -> None:
        self.l4l_module("Beal.C", "replaying Beal.C\nchecked 5 declarations\nbye\n")
        self.assertEqual(self.run_c10().status, "fail")

    def test_missing_checked_line_fails(self) -> None:
        self.l4l_module("Beal.C", "replaying Beal.C\n")
        self.assertEqual(self.run_c10().status, "fail")

    def test_replay_set_short_of_the_closure_fails(self) -> None:
        self.l4l_module("Beal.C", "checked 5 declarations\n")
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertIn("Beal.C", result.reason)

    def test_replay_name_outside_the_closure_fails(self) -> None:
        self.l4l_module(
            "Beal.C", "replaying Beal.C\nreplaying Evil.X\nchecked 5 declarations\n"
        )
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertIn("Evil.X", result.reason)

    def test_a_second_replaying_line_fails_the_module(self) -> None:
        self.l4l_module(
            "Beal.A", "replaying Beal.A\nreplaying Beal.B\nchecked 5 declarations\n"
        )
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertIn("Beal.A", result.reason)
        self.assertEqual(result.counts["replays"], 4)

    def test_the_only_replaying_line_naming_another_module_fails(self) -> None:
        self.l4l_module("Beal.C", "replaying Beal.B\nchecked 5 declarations\n")
        self.assertEqual(self.run_c10().status, "fail")

    def test_the_own_replaying_line_printed_twice_fails(self) -> None:
        self.says("Beal.C", "replaying Beal.C")
        self.assertEqual(self.run_c10().status, "fail")

    def test_replaying_lines_with_extra_text_are_ignored(self) -> None:
        self.l4l_module(
            "Beal.C", "replaying Beal.C now\nadding Beal.C.x\nchecked 5 declarations\n"
        )
        self.assertEqual(self.run_c10().status, "fail")

    def test_nonzero_exit_fails(self) -> None:
        self.l4l_module("Beal.B", rc=1)
        self.assertEqual(self.run_c10().status, "fail")

    def dupskip(self, *names: str) -> None:
        body = "".join(f"dupskip: skipped identical duplicate {n}\n" for n in names)
        self.l4l_module("Beal.B", f"replaying Beal.B\n{body}checked 5 declarations\n")

    def test_an_unlisted_dupskip_fails(self) -> None:
        self.dupskip("x.y", "z")
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertIn("dupskip", result.reason)
        self.assertEqual(result.counts["dupskips"], 2)

    def test_dupskips_equal_to_expected_pass(self) -> None:
        self.cfg = dataclasses.replace(self.cfg, expected_dupskips=("x.y", "z"))
        self.dupskip("z", "x.y")
        self.assertEqual(self.run_c10().status, "pass")

    def test_dupskips_different_from_expected_fail(self) -> None:
        self.cfg = dataclasses.replace(self.cfg, expected_dupskips=("x.y",))
        self.dupskip("x.y", "z")
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertIn("dupskip", result.reason)

    def test_log_prefixes_each_module(self) -> None:
        result = self.run_c10()
        text = (self.run_dir / result.log).read_text()
        for m in C5_MODULES:
            self.assertIn(f"== {m}: exit 0 ==", text)

    def test_unrunnable_invocation_is_an_error(self) -> None:
        self.l4l_module("Beal.B", "", rc=126)
        self.assertEqual(self.run_c10().status, "error")

    def test_killed_invocation_is_an_error(self) -> None:
        self.l4l_module("Beal.B", "", rc=137)
        self.assertEqual(self.run_c10().status, "error")

    def test_fail_wins_over_error(self) -> None:
        self.l4l_module("Beal.B", "", rc=126)
        self.l4l_module("Beal.C", "replaying Beal.C\nchecked 0 declarations\n")
        self.assertEqual(self.run_c10().status, "fail")

    def test_a_killed_invocation_keeps_its_evidence_and_peak(self) -> None:
        killed = self.fake_proc(137, "", peak_rss_kb=900, signal=9)
        with self.per_module(**{"Beal.B": killed}):
            result = self.run_c10()
        self.assertEqual(result.status, "error")
        self.assertEqual(result.peak_rss_kb, 900)
        self.assertIn("== Beal.B: exit 137 ==", (self.run_dir / result.log).read_text())

    def test_a_timed_out_invocation_keeps_its_evidence(self) -> None:
        slow = self.fake_proc(-9, "", timed_out=True, signal=9)
        with self.per_module(**{"Beal.C": slow}):
            result = self.run_c10()
        self.assertEqual(result.status, "error")
        self.assertIn("== Beal.C: exit -9 ==", (self.run_dir / result.log).read_text())

    def test_truncated_output_with_exit_zero_is_an_error(self) -> None:
        cut = self.fake_proc(
            0, "replaying Beal.B\nchecked 1 declarations\n", truncated_bytes=3
        )
        with self.per_module(**{"Beal.B": cut}):
            self.assertEqual(self.run_c10().status, "error")

    def test_truncated_output_with_a_failing_exit_is_a_fail(self) -> None:
        cut = self.fake_proc(1, "replaying Beal.B\n", truncated_bytes=3)
        with self.per_module(**{"Beal.B": cut}):
            self.assertEqual(self.run_c10().status, "fail")

    def test_dupskip_names_may_contain_spaces_and_guillemets(self) -> None:
        self.cfg = dataclasses.replace(self.cfg, expected_dupskips=("Foo.«a b»",))
        self.dupskip("Foo.«a b»")
        result = self.run_c10()
        self.assertEqual((result.status, result.counts["dupskips"]), ("pass", 1))

    def test_a_malformed_dupskip_line_fails(self) -> None:
        for bad in ("dupskip: skipped identical duplicate", "dupskip: something else"):
            with self.subTest(line=bad):
                self.l4l_module(
                    "Beal.B", f"replaying Beal.B\n{bad}\nchecked 5 declarations\n"
                )
                result = self.run_c10()
                self.assertEqual(result.status, "fail")
                self.assertIn("dupskip", result.reason)

    def test_a_dupskip_phrase_inside_another_line_is_not_a_skip(self) -> None:
        self.cfg = dataclasses.replace(self.cfg, expected_dupskips=())
        self.l4l_module(
            "Beal.B",
            "replaying Beal.B\nnote dupskip: skipped identical duplicate z\n"
            "checked 5 declarations\n",
        )
        self.assertEqual(self.run_c10().status, "pass")

    def test_invocations_bind_nothing_under_w(self) -> None:
        launches: list[Any] = []
        real = audit_external.sandboxed

        def spy(*args: Any, **kwargs: Any) -> Any:
            launch = real(*args, **kwargs)
            launches.append(launch)
            return launch

        with mock.patch.object(audit_external, "sandboxed", side_effect=spy):
            self.run_c10()
        self.assertEqual(len(launches), 3)
        for launch in launches:
            self.assertEqual(flag_values(launch.options, "--bind"), [])
            self.assertEqual(flag_values(launch.options, "--chdir"), [("/w/sol",)])

    def test_an_interrupt_kills_the_live_process_groups(self) -> None:
        (self.l4l / "Beal.B.sleep").write_text("", encoding="utf-8")
        pid_file = self.l4l / "Beal.B.pid"
        real = audit_external._c10_run

        def run_or_interrupt(*args: Any) -> Any:
            if args[-1] != "Beal.A":
                return real(*args)
            deadline = time.monotonic() + 10
            while not pid_file.exists() and time.monotonic() < deadline:
                time.sleep(0.02)
            raise KeyboardInterrupt

        with (
            mock.patch.object(audit_external, "_c10_run", side_effect=run_or_interrupt),
            self.assertRaises(KeyboardInterrupt),
        ):
            self.run_c10()
        pid = int(pid_file.read_text().strip())
        deadline = time.monotonic() + 5
        while time.monotonic() < deadline:
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                break
            time.sleep(0.05)
        with self.assertRaises(ProcessLookupError):
            os.kill(pid, 0)

    def test_peak_is_the_maximum(self) -> None:
        peaks = iter([100, 900, 300])

        def fake(*_a: Any, **_k: Any) -> Any:
            return audit_external.Proc(
                0, "replaying x\nchecked 1 declarations\n", "", next(peaks), False, None
            )

        with mock.patch.object(audit_external, "run_sandboxed", side_effect=fake):
            result = self.run_c10(
                closure=dict.fromkeys(C5_MODULES, audit_external.Header((), True))
            )
        self.assertEqual(result.peak_rss_kb, 900)


# ---------------------------------------------------------------------------
# Task 9: C11 solution export and C12 lake comparator (R11, R15, R17)
# ---------------------------------------------------------------------------

FAKE_CMP_BWRAP = """#!/bin/sh
# Fake bwrap for C11 and C12: like the export one, and the audited toolchain's lake
# by its absolute path inside the sandbox is the fake lake on PATH.
opts=$(cat "/proc/self/fd/$2" | tr '\\0' '\\n')
cwd=$(printf '%s\\n' "$opts" | grep -x -A1 -e --chdir | tail -n 1)
while [ "$#" -gt 0 ]; do a="$1"; shift; [ "$a" = "--" ] && break; done
n=$# direct=
while [ "$n" -gt 0 ]; do
  a="$1"; shift
  case "$a" in
    /w/*) a="$FAKE_W${a#/w}";;
    /home/audit/.elan/toolchains/*/bin/lake) a=lake;;
    /home/audit/.elan/*|/tools/*)
      [ -z "$direct" ] && set -- "$@" lake - - direct; direct=1 ;;
  esac
  set -- "$@" "$a"; n=$((n - 1))
done
cd "$FAKE_W${cwd#/w}" || exit 97
exec "$@"
"""
FAKE_CMP_LAKE = """#!/bin/sh
printf 'LAKE %s :: %s\\n' "$PWD" "$*" >> "$FAKE_LAKE_LOG"
case "$1" in
  comparator)
    name=${2#--config=/w/cmp/}
    name=${name%.json}
    cat "$FAKE_CMP_DIR/$name.out"
    if [ -f "$FAKE_CMP_DIR/$name.err" ]; then cat "$FAKE_CMP_DIR/$name.err" >&2; fi
    if [ -f "$FAKE_CMP_DIR/$name.rc" ]; then exit "$(cat "$FAKE_CMP_DIR/$name.rc")"; fi
    exit 0 ;;
esac
case "$3" in
  direct) cat "$FAKE_EXPORT_DIR/$5.ndjson"; exit 0 ;;
esac
exit 1
"""
AXIOM_NAMES = ("propext", "Classical.choice", "Quot.sound")
KERNELS = ("Lean paranoid", "con-leche", "con-ron", "nanoda", "Lean default")
# the real output of `lake comparator` on Beal, measured on claude (probe, 125664)
C14_LOG = """Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running con-leche kernel on solution
con-leche: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-leche: accepted 125664 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 125664 declarations (--verified)
con-ron kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
"""
SANDBOX_WARNING = "WARNING: Sandbox disabled, this run is not trustworthy.\n"
K436 = "/home/audit/.elan/toolchains/leanprover--lean4---v4.36.0/bin/"


def solution_export(
    theorem: str, axioms: tuple[str, ...] = AXIOM_NAMES, *, value: bool = True
) -> str:
    """A solution export: the theorem, then one `axiom` record per axiom name."""
    names = [theorem, *axioms]
    last, total = [], 0
    for full in names:
        total += len(full.split("."))
        last.append(total)
    extra = [json.dumps({"axiom": {"name": index}}) for index in last[1:]]
    return ndjson(names, extra, value=value)


SKIP = "dupskip: skipped identical duplicate "
PROOF = "dupproof: checked second proof of "


class C10ListTests(C10Case):
    """R12, R14: the duplicate lines and the empty modules against audit.json."""

    def expect(self, **lists: tuple[str, ...]) -> None:
        self.cfg = dataclasses.replace(self.cfg, **lists)

    def lists(self, result: Any, key: str) -> tuple[Any, Any, Any]:
        entry = result.c10[key]
        return entry["observed"], entry["missing"], entry["extra"]

    def test_a_listed_dupproof_passes_under_its_module(self) -> None:
        self.expect(expected_dupproofs=("Beal.B: x.«a b»",))
        self.says("Beal.B", PROOF + "x.«a b»")
        result = self.run_c10()
        self.assertEqual(result.status, "pass", result.reason)
        self.assertEqual(self.lists(result, "dupproofs"), (["Beal.B: x.«a b»"], [], []))

    def test_an_unlisted_dupproof_fails(self) -> None:
        self.says("Beal.B", PROOF + "x")
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertIn("dupproofs", result.reason)
        self.assertEqual(
            self.lists(result, "dupproofs"), (["Beal.B: x"], [], ["Beal.B: x"])
        )

    def test_a_listed_dupproof_from_another_module_fails(self) -> None:
        self.expect(expected_dupproofs=("Beal.A: x",))
        self.says("Beal.B", PROOF + "x")
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertEqual(
            self.lists(result, "dupproofs"),
            (["Beal.B: x"], ["Beal.A: x"], ["Beal.B: x"]),
        )

    def test_a_missing_dupproof_of_a_completed_module_fails(self) -> None:
        self.expect(expected_dupproofs=("Beal.B: x",))
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertEqual(self.lists(result, "dupproofs"), ([], ["Beal.B: x"], []))

    def test_a_missing_dupproof_of_a_killed_module_is_no_fail(self) -> None:
        self.expect(expected_dupproofs=("Beal.B: x",))
        killed = self.fake_proc(137, "", oom_killed=True)
        with self.per_module(**{"Beal.B": killed}):
            result = self.run_c10()
        self.assertEqual(result.status, "error", result.reason)
        self.assertIn("ran out of resources", result.reason)
        self.assertEqual(self.lists(result, "dupproofs"), ([], ["Beal.B: x"], []))
        self.assertEqual(result.c10["not_passed"], ["Beal.B"])

    def test_an_extra_line_of_a_killed_module_fails(self) -> None:
        killed = self.fake_proc(137, f"{PROOF}x\n", oom_killed=True)
        with self.per_module(**{"Beal.B": killed}):
            result = self.run_c10()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertEqual(result.c10["dupproofs"]["extra"], ["Beal.B: x"])

    def test_an_unlisted_dupskip_of_a_killed_module_fails(self) -> None:
        killed = self.fake_proc(137, f"{SKIP}x\n", oom_killed=True)
        with self.per_module(**{"Beal.B": killed}):
            result = self.run_c10()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertEqual(result.c10["dupskips"]["extra"], ["x"])

    def test_the_lines_of_a_module_that_exits_1_are_observed(self) -> None:
        refused = self.fake_proc(1, f"replaying Beal.B\n{PROOF}x\n{SKIP}y\n")
        with self.per_module(**{"Beal.B": refused}):
            result = self.run_c10()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertEqual(result.c10["dupproofs"]["observed"], ["Beal.B: x"])
        self.assertEqual(result.c10["dupskips"]["observed"], ["y"])

    def test_a_line_a_kill_cut_short_is_not_read(self) -> None:
        killed = self.fake_proc(137, f"{PROOF}x\n{SKIP}ha", oom_killed=True)
        self.expect(expected_dupproofs=("Beal.B: x",))
        with self.per_module(**{"Beal.B": killed}):
            result = self.run_c10()
        self.assertEqual(result.status, "error", result.reason)
        self.assertEqual(result.c10["dupskips"]["observed"], [])

    def test_a_missing_dupskip_fails_only_when_every_module_completed(self) -> None:
        self.expect(expected_dupskips=("y",))
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertEqual(self.lists(result, "dupskips"), ([], ["y"], []))
        with self.per_module(**{"Beal.B": self.fake_proc(137, "", oom_killed=True)}):
            result = self.run_c10()
        self.assertEqual(result.status, "error", result.reason)
        self.assertEqual(self.lists(result, "dupskips"), ([], ["y"], []))

    def test_a_malformed_dupproof_line_fails(self) -> None:
        for bad in ("dupproof: checked second proof of ", "dupproof: something else"):
            with self.subTest(line=bad):
                self.says("Beal.B", bad)
                result = self.run_c10()
                self.assertEqual(result.status, "fail")
                self.assertIn("malformed dupproof line", result.reason)

    def test_zero_declarations_with_either_duplicate_line_passes(self) -> None:
        for field, line, entry in (
            ("expected_dupskips", SKIP + "x", "x"),
            ("expected_dupproofs", PROOF + "x", "Beal.C: x"),
        ):
            with self.subTest(field=field):
                self.expect(expected_dupskips=(), expected_dupproofs=())
                self.expect(**{field: (entry,)})
                self.says("Beal.C", line, checked=0)
                result = self.run_c10()
                self.assertEqual(result.status, "pass", result.reason)
                self.assertEqual(self.lists(result, "empty_modules"), ([], [], []))

    def test_the_reason_says_how_many_problems_it_leaves_out(self) -> None:
        # The BSD trial's reason named five of sixteen modules and read as all of them.
        five = "p0; p1; p2; p3; p4"
        for count, expected in ((5, five), (6, f"{five} (and 1 more)")):
            found = [f"p{i}" for i in range(count)]
            with (
                self.subTest(count=count),
                mock.patch.object(audit_external, "_c10_problems", return_value=found),
            ):
                result = self.run_c10()
                self.assertEqual((result.status, result.reason), ("fail", expected))

    def test_a_list_problem_says_how_many_entries_it_leaves_out(self) -> None:
        for count, more in ((3, ""), (5, " (and 2 more)")):
            with self.subTest(count=count):
                self.says("Beal.A", *(f"{SKIP}d{i}" for i in range(count)))
                self.assertEqual(
                    self.run_c10().reason,
                    f"expected_dupskips: extra d0, d1, d2{more}, missing none",
                )

    def test_the_first_items_of_a_list(self) -> None:
        shown = audit_external.first_items
        self.assertEqual(shown([], 2), "none")
        self.assertEqual(shown(["a"], 2), "a")
        self.assertEqual(shown(["a", "b"], 2), "a, b")
        self.assertEqual(shown(["a", "b", "c", "d"], 2), "a, b (and 2 more)")
        self.assertEqual(shown(["a", "b"], 1, "; "), "a (and 1 more)")

    def test_an_unlisted_empty_module_fails(self) -> None:
        self.says("Beal.C", checked=0)
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertEqual(
            self.lists(result, "empty_modules"), (["Beal.C"], [], ["Beal.C"])
        )
        self.assertEqual(result.c10["not_passed"], ["Beal.C"])

    def test_cut_output_gives_no_list_entry_and_stays_an_error(self) -> None:
        out = f"{PROOF}x\n{SKIP}y\n"
        killed = self.fake_proc(137, out, oom_killed=True, truncated_bytes=3)
        with self.per_module(**{"Beal.B": killed}):
            result = self.run_c10()
        self.assertEqual(result.status, "error", result.reason)
        for key in ("dupskips", "dupproofs"):
            self.assertEqual(self.lists(result, key), ([], [], []))

    def test_a_failing_exit_with_cut_output_fails_without_list_entries(self) -> None:
        refused = self.fake_proc(1, f"{PROOF}x\n{SKIP}y\n", truncated_bytes=3)
        with self.per_module(**{"Beal.B": refused}):
            result = self.run_c10()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertIn("Beal.B: exit 1", result.reason)
        for key in ("dupskips", "dupproofs"):
            self.assertEqual(self.lists(result, key), ([], [], []))

    def test_only_a_newline_ends_a_line_of_the_checker(self) -> None:
        for mark in ("\u2028", "\x85", "\x1c", "\x0c"):
            with self.subTest(mark=repr(mark)):
                name = f"a{mark}{PROOF}forged"
                self.expect(expected_dupskips=(name,))
                self.says("Beal.B", SKIP + name)
                result = self.run_c10()
                self.assertEqual(result.status, "pass", result.reason)
                self.assertEqual(self.lists(result, "dupskips"), ([name], [], []))
                self.assertEqual(self.lists(result, "dupproofs"), ([], [], []))

    def test_a_dupproof_entry_outside_the_closure_fails(self) -> None:
        self.expect(expected_dupproofs=("Beal.Z: x",))
        result = self.run_c10()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertEqual(self.lists(result, "dupproofs"), ([], ["Beal.Z: x"], []))

    def test_the_log_has_one_line_per_entry(self) -> None:
        self.expect(expected_dupproofs=("Beal.A: gone",))
        self.says("Beal.B", SKIP + "x")
        result = self.run_c10()
        lines = (self.run_dir / result.log).read_text().splitlines()
        for line in (
            "dupskips observed: x",
            "dupskips extra: x",
            "dupproofs missing: Beal.A: gone",
        ):
            self.assertIn(line, lines)


class C10RecordTests(C10Case):
    """R15: the c10 record, whatever C10's status."""

    EMPTY: ClassVar = {"observed": [], "missing": [], "extra": []}

    def test_a_pass_records_the_largest_and_the_longest_run(self) -> None:
        def fake(cmd: list[str], **_k: Any) -> Any:
            mod = cmd[-1]
            if mod == "Beal.C":
                time.sleep(0.3)
            out = f"replaying {mod}\nchecked 1 declarations\n"
            return self.fake_proc(0, out, peak_rss_kb=900 if mod == "Beal.B" else 10)

        with mock.patch.object(audit_external, "run_sandboxed", side_effect=fake):
            result = self.run_c10()
        self.assertEqual(audit_external._c10_problem(result.c10, True), "")
        record = dict(result.c10)
        self.assertGreaterEqual(record.pop("longest_seconds"), 0.3)
        self.assertEqual(
            record,
            {
                "limit_gib": 8,
                "peak_rss_kb": 900,
                "peak_module": "Beal.B",
                "longest_module": "Beal.C",
                "not_passed": [],
                "away": [],
                "own_limits": [],
                "dupskips": self.EMPTY,
                "dupproofs": self.EMPTY,
                "empty_modules": self.EMPTY,
            },
        )

    def test_runs_that_did_not_pass_give_the_largest_and_longest(self) -> None:
        def fake(cmd: list[str], **_k: Any) -> Any:
            mod = cmd[-1]
            out = f"replaying {mod}\nchecked 1 declarations\n"
            if mod == "Beal.B":
                time.sleep(0.3)
                return self.fake_proc(-9, "", timed_out=True, peak_rss_kb=10)
            if mod == "Beal.A":
                return self.fake_proc(1, out, peak_rss_kb=900)
            return self.fake_proc(0, out, peak_rss_kb=10)

        with mock.patch.object(audit_external, "run_sandboxed", side_effect=fake):
            result = self.run_c10()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertGreaterEqual(result.c10["longest_seconds"], 0.3)
        self.assertEqual(result.c10["longest_module"], "Beal.B")
        self.assertEqual(result.c10["peak_rss_kb"], 900)
        self.assertEqual(result.c10["peak_module"], "Beal.A")

    def test_a_fail_beside_a_kill_is_a_fail_and_names_both(self) -> None:
        refused = self.fake_proc(1, "replaying Beal.A\n")
        killed = self.fake_proc(137, "", peak_rss_kb=900, oom_killed=True)
        with self.per_module(**{"Beal.A": refused, "Beal.B": killed}):
            result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertEqual(result.c10["not_passed"], ["Beal.A", "Beal.B"])
        self.assertEqual(result.c10["peak_module"], "Beal.B")
        self.assertEqual(audit_external._c10_problem(result.c10, False), "")

    def test_a_run_that_never_started_is_not_passed(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", side_effect=OSError("no bwrap")
        ):
            result = self.run_c10()
        self.assertEqual(result.status, "error")
        self.assertEqual(result.c10["not_passed"], list(C5_MODULES))
        self.assertEqual(
            (result.c10["peak_rss_kb"], result.c10["longest_seconds"]), (None, None)
        )

    def test_a_refused_build_passes_no_module(self) -> None:
        self.cfg = dataclasses.replace(self.cfg, expected_dupskips=("x",))
        self.spoil_build()
        result = self.run_c10()
        self.assertEqual(result.status, "fail")
        self.assertEqual(result.c10["not_passed"], list(C5_MODULES))
        self.assertEqual(result.c10["dupskips"]["missing"], ["x"])

    def test_another_check_has_no_record(self) -> None:
        self.assertIsNone(audit_external.check_c9(self.ctx()).c10)


def empty_line(module: str, verdict: str = "0 constants") -> str:
    return f"export-check: empty {module}: {verdict}\n"


class C10EmptyCase(C10Case):
    """Beal.C is listed and checks nothing; `run_sandboxed` is faked for every step."""

    def setUp(self) -> None:
        super().setUp()
        self.cfg = dataclasses.replace(self.cfg, expected_empty_modules=("Beal.C",))
        self.steps: list[tuple[str, list[str], str, Any]] = []
        self.modules: dict[str, Any] = {}
        self.answers: dict[str, Any] = {}

    def fake(self, cmd: list[str], **kw: Any) -> Any:
        self.steps.append((kw["label"], cmd, kw["cwd_inside"], kw["sandbox"]))
        program = cmd[0].rsplit("/", 1)[1] if "/bin/" in cmd[0] else ""
        if program in ("lean", "leanc"):
            return self.answers.get(program, self.fake_proc())
        if "/w/c10/export-check" in cmd:
            found = self.answers.get("empty", self.fake_proc(0, empty_line(cmd[-1])))
            if isinstance(found, BaseException):
                raise found
            return found
        mod = cmd[-1]
        checked = 0 if mod == "Beal.C" else 1
        out = f"replaying {mod}\nchecked {checked} declarations\n"
        return self.modules.get(mod, self.fake_proc(0, out))

    def c10(self, **extra: Any) -> Any:
        self.steps.clear()
        with mock.patch.object(audit_external, "run_sandboxed", side_effect=self.fake):
            return self.run_c10(**extra)

    def labels(self) -> list[str]:
        return [step[0] for step in self.steps]

    def empty_runs(self) -> list[str]:
        return [c[-1] for _, c, _, _ in self.steps if "/w/c10/export-check" in c]


class C10EmptyModuleTests(C10EmptyCase):
    """R14: a listed module passes only when `empty` finds no constant."""

    def test_a_listed_empty_module_passes(self) -> None:
        result = self.c10(jobs=1)
        self.assertEqual(result.status, "pass", result.reason)
        self.assertEqual(result.c10["not_passed"], [])
        self.assertEqual(result.c10["empty_modules"]["observed"], ["Beal.C"])
        self.assertEqual(
            self.labels(),
            ["c10lean", "c10leanc", "c10m0", "c10m1", "c10m2", "c10empty2"],
        )
        self.assertIn(empty_line("Beal.C"), (self.run_dir / result.log).read_text())

    def test_the_empty_run_is_c19s_command_with_nothing_writable(self) -> None:
        self.c10(scope=True, jobs=1)
        _, cmd, cwd, sandbox = self.steps[-1]
        self.assertEqual(cmd, audit_external.c19_command("empty", "Beal.C", (), "c10"))
        self.assertIn("/w/c10/export-check", cmd)
        self.assertEqual(cwd, "/w/sol")
        self.assertEqual(
            (sandbox.writable, sandbox.env, sandbox.memory_max, sandbox.overlay_tree),
            ((), (*audit_external.C19_ENV, *direct_env("sol")), 8 << 30, "sol"),
        )
        for _, _, cwd, build in self.steps[:2]:
            self.assertEqual(
                (cwd, build.writable, build.bind_run, build.overlay_tree),
                ("/w/c10", ("c10",), False, None),
            )

    def test_a_refusal_fails(self) -> None:
        refused = empty_line("Beal.C", "refused: 1 constants")
        self.answers["empty"] = self.fake_proc(1, refused)
        result = self.c10()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertIn("Beal.C: `empty` refused: 1 constants", result.reason)
        self.assertEqual(result.c10["not_passed"], ["Beal.C"])

    def test_anything_else_is_no_judgment(self) -> None:
        ok = empty_line("Beal.C")
        refused = empty_line("Beal.C", "refused: 1 constants")
        noisy = audit_external.Proc(0, ok, "warning\n", 10, False, None)
        for name, found in (
            ("exit 2", self.fake_proc(2)),
            ("another module", self.fake_proc(0, empty_line("Beal.A"))),
            ("a second line", self.fake_proc(0, ok + ok)),
            ("no newline", self.fake_proc(0, ok.rstrip())),
            ("stderr", noisy),
            ("cut", self.fake_proc(0, ok, truncated_bytes=1)),
            ("cut refusal", self.fake_proc(1, refused, truncated_bytes=1)),
            ("exit 1 other text", self.fake_proc(1, ok)),
            ("exit 0 refusal", self.fake_proc(0, refused)),
            ("signal", self.fake_proc(-6, ok, signal=6)),
            ("did not start", OSError("no bwrap")),
        ):
            with self.subTest(name=name):
                self.answers["empty"] = found
                result = self.c10()
                self.assertEqual(result.status, "error", result.reason)
                self.assertEqual(result.c10["not_passed"], ["Beal.C"])

    def test_every_listed_module_is_asked_after_one_gives_no_judgment(
        self,
    ) -> None:
        self.cfg = dataclasses.replace(
            self.cfg, expected_empty_modules=("Beal.A", "Beal.C")
        )
        empty = "replaying Beal.A\nchecked 0 declarations\n"
        self.modules["Beal.A"] = self.fake_proc(0, empty)
        plain = self.fake

        def fake(cmd: list[str], **kw: Any) -> Any:
            found = plain(cmd, **kw)
            if "/w/c10/export-check" not in cmd:
                return found
            if cmd[-1] == "Beal.A":
                return self.fake_proc(2)
            return self.fake_proc(1, empty_line("Beal.C", "refused: 1 constants"))

        with mock.patch.object(self, "fake", fake):
            result = self.c10(jobs=1)
        self.assertEqual(result.status, "fail", result.reason)
        self.assertIn("Beal.C: `empty` refused", result.reason)
        self.assertEqual(self.empty_runs(), ["Beal.A", "Beal.C"])

    def test_a_listed_module_that_declares_or_repeats_is_not_asked(self) -> None:
        skip = f"replaying Beal.C\n{SKIP}x\nchecked 0 declarations\n"
        for name, out in (
            ("declares", "replaying Beal.C\nchecked 5 declarations\n"),
            ("duplicate", skip),
        ):
            with self.subTest(name=name):
                self.modules["Beal.C"] = self.fake_proc(0, out)
                result = self.c10()
                self.assertEqual(result.status, "fail", result.reason)
                missing = result.c10["empty_modules"]["missing"]
                self.assertEqual(missing, ["Beal.C"])
                self.assertEqual(self.empty_runs(), [])

    def test_a_listed_module_that_checks_a_second_proof_is_not_asked(self) -> None:
        self.cfg = dataclasses.replace(self.cfg, expected_dupproofs=("Beal.C: x",))
        out = f"replaying Beal.C\n{PROOF}x\nchecked 0 declarations\n"
        self.modules["Beal.C"] = self.fake_proc(0, out)
        result = self.c10()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertEqual(result.c10["dupproofs"]["observed"], ["Beal.C: x"])
        self.assertEqual(result.c10["empty_modules"]["missing"], ["Beal.C"])
        self.assertEqual(self.empty_runs(), [])

    def test_only_the_listed_one_of_two_empty_modules_is_asked(self) -> None:
        out = "replaying Beal.A\nchecked 0 declarations\n"
        self.modules["Beal.A"] = self.fake_proc(0, out)
        result = self.c10()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertIn("Beal.A: checked 0 declarations", result.reason)
        self.assertEqual(self.empty_runs(), ["Beal.C"])

    def test_a_listed_module_whose_run_was_killed_or_failed_is_not_asked(
        self,
    ) -> None:
        for status, proc in (
            ("error", self.fake_proc(137, "", oom_killed=True)),
            ("fail", self.fake_proc(1, "replaying Beal.C\n")),
        ):
            with self.subTest(status=status):
                self.modules["Beal.C"] = proc
                result = self.c10()
                self.assertEqual(result.status, status, result.reason)
                self.assertEqual(self.empty_runs(), [])
                self.assertEqual(result.c10["not_passed"], ["Beal.C"])

    def test_a_listed_module_outside_the_closure_starts_nothing(self) -> None:
        self.cfg = dataclasses.replace(
            self.cfg, expected_empty_modules=("Beal.C", "Beal.Z")
        )
        result = self.c10()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertIn("Beal.Z", result.reason)
        self.assertEqual(self.empty_runs(), ["Beal.C"])

    def test_a_build_that_is_not_clean_is_an_error_and_runs_no_module(self) -> None:
        for name, proc in (
            ("lean", self.fake_proc(1)),
            ("leanc", self.fake_proc(0, "warning\n")),
        ):
            with self.subTest(name=name):
                self.answers = {name: proc}
                result = self.c10()
                self.assertEqual(result.status, "error", result.reason)
                self.assertIn(f"c10{name}", result.reason)
                self.assertNotIn("c10m0", self.labels())
                self.assertEqual(result.c10["not_passed"], list(C5_MODULES))

    def test_without_a_list_no_checker_is_built(self) -> None:
        self.cfg = dataclasses.replace(self.cfg, expected_empty_modules=())
        result = self.c10(jobs=1)
        self.assertEqual(result.status, "fail", result.reason)
        self.assertEqual(self.labels(), ["c10m0", "c10m1", "c10m2"])
        self.assertFalse((self.run_dir / "c10").exists())


class ExportCheckBuildTests(C10EmptyCase):
    """C10's checker is built afresh: audited code has run over the run directory."""

    probe: ClassVar[Any]
    root_bin: ClassVar[Path | None]
    host_path: ClassVar[str]

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        # here, not in the test: `setUp` points HOME and PATH at fixtures
        cls.host_path = os.environ["PATH"]
        cls.probe = _load_export_check_tests()
        cls.root_bin = cls.probe._required_toolchain_bin(cls.probe.ROOT_TOOLCHAIN)

    def plant(self) -> tuple[Path, Path]:
        victim = self.tmp / "victim"
        victim.mkdir()
        (victim / "kept").write_text("kept", encoding="utf-8")
        return self.run_dir / "c10", victim

    def test_a_planted_directory_is_removed(self) -> None:
        build, victim = self.plant()
        build.mkdir()
        (build / "export-check").write_text("forged", encoding="utf-8")
        (build / "ExportCheck.lean").symlink_to(victim / "kept")
        (build / "ExportCheck.c").symlink_to(victim / "kept")
        (build / "more").symlink_to(victim)
        result = self.c10()
        self.assertEqual(result.status, "pass", result.reason)
        self.assertEqual([p.name for p in build.iterdir()], ["ExportCheck.lean"])
        self.assertFalse((build / "ExportCheck.lean").is_symlink())
        self.assertEqual(
            (build / "ExportCheck.lean").read_bytes(),
            (REPO_ROOT / "scripts" / "ExportCheck.lean").read_bytes(),
        )
        self.assertEqual((victim / "kept").read_text(), "kept")

    def test_a_link_in_the_way_is_refused(self) -> None:
        build, victim = self.plant()
        for name, target in (("to a directory", victim), ("dangling", "nowhere")):
            with self.subTest(name=name):
                build.symlink_to(target)
                result = self.c10()
                self.assertEqual(result.status, "error", result.reason)
                self.assertIn("symbolic link", result.reason)
                self.assertEqual(self.labels(), [])
                self.assertEqual([p.name for p in victim.iterdir()], ["kept"])
                build.unlink()

    def test_a_file_in_the_way_is_an_error(self) -> None:
        build, _ = self.plant()
        build.write_text("forged", encoding="utf-8")
        result = self.c10()
        self.assertEqual(result.status, "error", result.reason)
        self.assertEqual(self.labels(), [])

    def test_the_real_checker_judges_real_modules(self) -> None:
        """The checker built and started as C10 does it, on a real built project; only
        lean4lean is faked, and reports 0 declarations for both modules."""
        probe, bin_dir = self.probe, self.root_bin
        if bin_dir is None or shutil.which("bwrap") is None:
            if os.environ.get("CI"):
                self.fail("the root toolchain and bwrap are needed")
            self.skipTest("the root toolchain or bwrap is not installed")
        guard_hang(self, 300)
        sol = self.run_dir / "sol"
        shutil.rmtree(sol)
        sol.mkdir()
        for name, text in (
            (
                "lakefile.toml",
                (
                    'name = "p"\ndefaultTargets = ["Vacant", "Hidden"]\n'
                    '[[lean_lib]]\nname = "Vacant"\n[[lean_lib]]\nname = "Hidden"\n'
                ),
            ),
            ("lean-toolchain", f"{probe.ROOT_TOOLCHAIN}\n"),
            ("Vacant.lean", "module\n"),
            ("Hidden.lean", "module\n\nprivate theorem t : True := trivial\n"),
        ):
            (sol / name).write_text(text, encoding="utf-8")
        probe._run([str(bin_dir / "lake"), "build"], sol, probe._env())
        # the two trees' package directories, which the sol sandbox binds
        for tree in ("pristine", "sol"):
            (self.run_dir / tree / ".lake" / "packages").mkdir(
                parents=True, exist_ok=True
            )
        self.binary.parent.mkdir(parents=True, exist_ok=True)
        write_exec(
            self.binary,
            '#!/bin/sh\nprintf "replaying %s\\nchecked 0 declarations\\n" "$2"\n',
        )
        names = ("Hidden", "Vacant")
        self.closure = {m: audit_external.Header((), True) for m in names}
        self.cfg = dataclasses.replace(
            self.cfg, toolchain=probe.ROOT_TOOLCHAIN, expected_empty_modules=names
        )
        with (
            mock.patch.object(audit_external, "_manifest_gate"),
            # the real bwrap and nice, not the fixture's
            mock.patch.dict(os.environ, {"PATH": self.host_path}),
        ):
            result = self.run_c10(elan_dir=bin_dir.parents[2], jobs=1)
        log = (self.run_dir / result.log).read_text()
        self.assertEqual(result.status, "fail", log)
        self.assertEqual(result.reason.count("Hidden: `empty` refused: 1"), 1, log)
        self.assertEqual(result.c10["not_passed"], ["Hidden"])
        self.assertEqual(result.c10["empty_modules"]["observed"], list(names))
        self.assertIn(empty_line("Vacant"), log)


@unittest.skipUnless(
    scope_works(),
    "systemd-run --user --scope: no working user scope on this machine",
)
class RealC10LimitTests(C10Case):
    """R10: a module that needs more than its scope's MemoryMax reaches no judgment."""

    def test_a_module_over_the_limit_is_an_error(self) -> None:
        guard_hang(self, 60)
        hog = "b = bytearray(b'x') * (200 << 20)"
        write_exec(
            self.bin / "lake",
            "#!/bin/sh\n"
            f'if [ "$6" = Beal.B ]; then exec {sys.executable} -c "{hog}"; fi\n'
            'printf "replaying %s\\nchecked 1 declarations\\n" "$6"\n',
        )
        with mock.patch.object(audit_external, "WORKER_MEMORY", 64 << 20):
            result = self.run_c10(scope=True, workers=1)
        self.assertEqual(result.status, "error", result.reason)
        self.assertIn("ran out of resources", result.reason)
        self.assertEqual(result.c10["not_passed"], ["Beal.B"])


class CmpCase(AuditCase):
    """C5 has run; two comparators with pinned configs, targets and canned exports."""

    repo: Path | None = None  # the repository holding the targets files, once set up

    def setUp(self) -> None:
        super().setUp()
        write_exec(self.bin / "bwrap", FAKE_CMP_BWRAP)
        write_exec(self.bin / "lake", FAKE_CMP_LAKE)
        self.lake_log.unlink(missing_ok=True)
        audit_external._mount_points(self.run_dir, audit_external.PRISTINE_MOUNTS)
        self.repo = self.tmp / "repo"
        (self.repo / "audits" / "t").mkdir(parents=True)
        self.canned = self.tmp / "canned"
        self.canned.mkdir()
        self.cmp_out = self.tmp / "cmpout"
        self.cmp_out.mkdir()
        os.environ["FAKE_EXPORT_DIR"] = str(self.canned)
        os.environ["FAKE_CMP_DIR"] = str(self.cmp_out)
        self.pinned: dict[str, dict[str, Any]] = {}
        cmps = []
        for name in ("A", "B"):
            theorem = f"Beal.{name}.thm"
            (self.repo / "audits" / "t" / f"{name}.targets.txt").write_text(
                f"{theorem} Quot.mk\n", encoding="utf-8"
            )
            doc = {
                "challenge_module": f"ComparatorChallenges.{name}",
                "solution_module": f"Beal.{name}",
                "theorem_names": [theorem],
                "definition_names": [],
                "permitted_axioms": list(AXIOM_NAMES),
            }
            self.pinned[name] = doc
            data = json.dumps(doc, indent=1).encode()
            path = self.run_dir / "pristine" / "cfg" / f"{name}.json"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            (self.canned / f"Beal.{name}.ndjson").write_text(
                solution_export(theorem), encoding="utf-8"
            )
            cmps.append(
                audit_external.Comparator(
                    name=name,
                    config=f"cfg/{name}.json",
                    config_sha256=hashlib.sha256(data).hexdigest(),
                    challenge=f"cfg/{name}.lean",
                    challenge_module=f"ComparatorChallenges.{name}",
                    solution_module=f"Beal.{name}",
                    theorem_names=(theorem,),
                    targets=f"audits/t/{name}.targets.txt",
                )
            )
        self.cmps = tuple(cmps)
        self.cfg = dataclasses.replace(self.cfg, comparators=self.cmps)
        self.binary = self.cache / "audit-tools" / "tc" / "lean4export"

    def ctx(self, **extra: Any) -> Any:
        extra.setdefault("tools", {"lean4export": self.binary})
        if self.repo is not None:
            extra.setdefault("repo_root", self.repo)
        return super().ctx(**extra)

    def with_ref(self, name: str, ref: str | None) -> None:
        self.cmps = tuple(
            dataclasses.replace(c, reference_solution_export_sha256=ref)
            if c.name == name
            else c
            for c in self.cmps
        )
        self.cfg = dataclasses.replace(self.cfg, comparators=self.cmps)

    def lake_env_calls(self) -> list[str]:
        return [c for c in self.lake_calls() if " :: - - direct " in c]


class C11Tests(ManifestFirstMixin, CmpCase):
    check = staticmethod(lambda ctx: audit_external.check_c11(ctx))

    def c11(self, ctx: Any = None) -> Any:
        return audit_external.check_c11(ctx or self.ctx())

    def fails(self, regex: str) -> Any:
        result = self.c11()
        self.assertEqual((result.id, result.status), ("C11", "fail"), result.reason)
        self.assertRegex(result.reason, regex)
        return result

    def canned_solution(self, name: str, text: str) -> None:
        (self.canned / f"Beal.{name}.ndjson").write_text(text, encoding="utf-8")

    def test_passes_unattested_and_records_counts(self) -> None:
        result = self.c11()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertIn("A: unattested", result.detail)
        self.assertIn("B: unattested", result.detail)
        self.assertEqual(result.counts["A.thm"], 4)
        self.assertEqual(result.counts["A.axiom"], 3)

    def test_targets_rewritten_after_attestation_do_not_reach_the_export(self) -> None:
        assert self.repo is not None
        original = (self.repo / "audits" / "t" / "A.targets.txt").read_bytes()
        ctx = self.ctx()
        audit_external._collect_meta(ctx, self.repo / "audits" / "t" / "audit.json")
        (self.repo / "audits" / "t" / "A.targets.txt").write_text("Evil.thm\n")
        (self.repo / "audits" / "t" / "B.targets.txt").write_text("Evil.thm\n")
        self.c11(ctx)
        calls = [c.split(" :: ")[1] for c in self.lake_env_calls()]
        self.assertEqual(calls[0].split(" -- ")[1], "Beal.A.thm Quot.mk")
        self.assertNotIn("Evil.thm", " ".join(calls))
        self.assertEqual(
            ctx.meta["inputs"]["audits/t/A.targets.txt"],
            audit_external._git_blob_sha(original),
        )

    def test_a_sanity_rewritten_after_attestation_is_not_copied(self) -> None:
        repo = self.tmp / "sanrepo"
        (repo / "audits" / "t").mkdir(parents=True)
        san = repo / "audits" / "t" / "Sanity.lean"
        san.write_bytes(b"-- original\n")
        cfg = dataclasses.replace(
            self.cfg, sanity="audits/t/Sanity.lean", comparators=()
        )
        ctx = self.ctx(cfg=cfg, repo_root=repo)
        audit_external._collect_meta(ctx, repo / "audits" / "t" / "audit.json")
        san.write_bytes(b"-- evil\n")
        audit_external.write_pristine(ctx)
        self.assertEqual(
            (self.run_dir / "pristine" / "Sanity.lean").read_bytes(), b"-- original\n"
        )

    def test_export_command_and_hash_record(self) -> None:
        self.c11()
        calls = self.lake_env_calls()
        self.assertEqual(
            [c.split(" :: ")[1] for c in calls],
            [
                "- - direct /tools/tc/lean4export Beal.A -- Beal.A.thm Quot.mk",
                "- - direct /tools/tc/lean4export Beal.B -- Beal.B.thm Quot.mk",
            ],
        )
        lines = (self.run_dir / "exports.sha256").read_text().splitlines()
        for name, line in zip("AB", lines, strict=True):
            path = self.run_dir / "exports" / "solution" / f"{name}.ndjson"
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            self.assertEqual(line, f"{digest}  exports/solution/{name}.ndjson")

    def test_stats_are_kept_on_the_context_for_c12(self) -> None:
        ctx = self.ctx()
        self.c11(ctx)
        self.assertEqual(sorted(ctx.solution_stats), ["A", "B"])
        self.assertEqual(ctx.solution_stats["A"].counts["axiom"], 3)

    def test_writable_set_is_exactly_exports_solution(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            self.c11()
        self.assertEqual(len(spy.call_args_list), 2)
        for call in spy.call_args_list:
            self.assertEqual(call.kwargs["sandbox"].writable, ("exports/solution",))
            self.assertEqual(call.kwargs["cwd_inside"], "/w/sol")
            self.assertEqual(call.args[0][:2], ["/bin/sh", "-c"])
            self.assertRegex(call.args[0][4], r"^/w/exports/solution/[AB]\.ndjson$")

    def test_zero_declarations_fails(self) -> None:
        self.canned_solution("A", ndjson([]))
        self.fails(r"A: the export has 0 declarations")

    def test_a_missing_pinned_theorem_fails(self) -> None:
        self.canned_solution("A", solution_export("Beal.Other.thm"))
        self.fails(r"A: .*lacks theorem Beal\.A\.thm")

    def test_a_theorem_without_a_value_fails(self) -> None:
        self.canned_solution("B", solution_export("Beal.B.thm", value=False))
        self.fails(r"B: .*lacks theorem Beal\.B\.thm")

    def test_a_fourth_axiom_fails(self) -> None:
        extra = (*AXIOM_NAMES, "Beal.cheat")
        self.canned_solution("A", solution_export("Beal.A.thm", extra))
        self.fails(r"A: .*axiom Beal\.cheat")

    def test_each_of_the_three_axioms_alone_passes(self) -> None:
        self.canned_solution("A", solution_export("Beal.A.thm", ("Quot.sound",)))
        self.assertEqual(self.c11().status, "pass")

    def test_matching_reference_passes_as_match(self) -> None:
        digest = hashlib.sha256(
            (self.canned / "Beal.A.ndjson").read_bytes()
        ).hexdigest()
        self.with_ref("A", digest)
        result = self.c11()
        self.assertEqual(result.status, "pass")
        self.assertIn("A: match", result.detail)
        self.assertIn("B: unattested", result.detail)

    def test_reference_mismatch_fails(self) -> None:
        self.with_ref("B", "0" * 64)
        self.fails(r"reference hash differs: .*B: mismatch")

    def test_stats_are_kept_only_for_a_comparator_that_passed_every_rule(self) -> None:
        self.with_ref("B", "0" * 64)
        ctx = self.ctx()
        self.c11(ctx)
        self.assertEqual(sorted(ctx.solution_stats), ["A"])

    def test_no_stats_after_a_reference_mismatch_on_the_first(self) -> None:
        self.with_ref("A", "0" * 64)
        ctx = self.ctx()
        self.c11(ctx)
        self.assertEqual(ctx.solution_stats, {})

    def test_no_stats_after_a_fourth_axiom(self) -> None:
        extra = (*AXIOM_NAMES, "Beal.cheat")
        self.canned_solution("A", solution_export("Beal.A.thm", extra))
        ctx = self.ctx()
        self.c11(ctx)
        self.assertNotIn("A", ctx.solution_stats)

    def test_a_failed_export_command_fails(self) -> None:
        (self.canned / "Beal.A.ndjson").unlink()
        os.environ["FAKE_EXPORT_RC"] = "1"
        result = self.c11()
        self.assertEqual(result.status, "fail")

    def test_log_is_written(self) -> None:
        result = self.c11()
        self.assertEqual(result.log, "logs/C11.log")
        self.assertTrue((self.run_dir / "logs" / "C11.log").is_file())


class C12Tests(CmpCase):
    EXPECTED: ClassVar[dict[str, int]] = {
        "thm": 120000,
        "def": 5000,
        "inductive": 600,
        "opaque": 60,
    }

    def setUp(self) -> None:
        super().setUp()
        self.ctx_ = self.ctx()
        for name in "AB":
            path = self.run_dir / "exports" / "challenge" / f"{name}.ndjson"
            path.write_text(f"challenge {name}\n", encoding="utf-8")
            audit_external.append_export_hash(self.ctx_, path)
            (self.cmp_out / f"{name}.out").write_text(C14_LOG, encoding="utf-8")
        self.set_stats(125664)

    def set_stats(self, total: int) -> None:
        counts = {**self.EXPECTED, "quot": 3, "axiom": 4}
        counts["thm"] += total - 125664
        self.ctx_.solution_stats = {
            name: audit_external.ExportStats(
                dict(counts), frozenset(), frozenset(AXIOM_NAMES)
            )
            for name in "AB"
        }

    def c12(self) -> Any:
        return audit_external.check_c12(self.ctx_)

    def fails(self, regex: str, status: str = "fail") -> Any:
        result = self.c12()
        self.assertEqual((result.id, result.status), ("C12", status), result.reason)
        self.assertRegex(result.reason, regex)
        return result

    def cmp_calls(self) -> list[str]:
        return [c for c in self.lake_calls() if " :: comparator " in c]

    def reject_kernels(self, err: str, *kernels: str) -> None:
        text = C14_LOG
        for kernel in kernels:
            text = text.replace(
                f"{kernel} kernel accepts the solution",
                f"{kernel} kernel rejected the solution",
            )
        (self.cmp_out / "A.out").write_text(text, encoding="utf-8")
        (self.cmp_out / "A.rc").write_text("1", encoding="utf-8")
        (self.cmp_out / "A.err").write_text(err, encoding="utf-8")

    def test_a_crashed_kernel_is_an_error_and_recorded_as_one(self) -> None:
        self.reject_kernels("error: nanoda exited with 139\n", "nanoda")
        result = self.fails(r"A: nanoda crashed \(exit 139\)$", "error")
        verdicts = {k["name"]: k["verdict"] for k in result.kernels}
        self.assertEqual(verdicts["nanoda"], "error")

    def test_a_crash_with_another_kernel_rejecting_is_an_error(self) -> None:
        self.reject_kernels("error: con-ron exited with 134\n", "con-ron", "nanoda")
        self.fails(
            r"A: con-ron crashed \(exit 134\); also not accepted by nanoda, "
            r"whose exit codes lake comparator does not show$",
            "error",
        )

    def test_a_con_kernel_that_declines_is_an_error_and_recorded_as_one(self) -> None:
        self.reject_kernels("error: con-ron exited with 3\n", "con-ron")
        result = self.fails(r"A: con-ron gave no verdict \(exit 3\)$", "error")
        verdicts = {k["name"]: k["verdict"] for k in result.kernels}
        self.assertEqual(verdicts["con-ron"], "error")

    def test_a_silent_kernels_rejection_is_a_fail_that_says_so(self) -> None:
        note = "lake comparator runs this kernel silently, so a limit of its own"
        for kernel in ("Lean default", "Lean paranoid"):
            with self.subTest(kernel=kernel):
                self.reject_kernels(f"error: {kernel} exited with 1\n", kernel)
                self.fails(f"exited 1: .*{note} would look the same$")

    def test_another_kernels_rejection_has_no_silence_note(self) -> None:
        self.reject_kernels("error: nanoda exited with 1\n", "nanoda")
        self.assertNotIn("silently", self.fails("exited 1").reason)

    def test_a_rejection_without_a_crash_is_a_fail(self) -> None:
        self.reject_kernels("error: nanoda exited with 1\n", "nanoda")
        self.fails("A: lake comparator: exited 1")

    def test_the_real_beal_output_passes_against_matching_counts(self) -> None:
        result = self.c12()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(len(self.cmp_calls()), 2)
        self.assertEqual(
            result.kernels,
            [
                {"comparator": c, "name": k, "verdict": "accepts"}
                for c in "AB"
                for k in KERNELS
            ],
        )

    def test_the_sandbox_warning_is_allowed(self) -> None:
        (self.cmp_out / "A.out").write_text(SANDBOX_WARNING + C14_LOG)
        self.assertEqual(self.c12().status, "pass")

    def test_a_count_one_higher_than_the_export_fails(self) -> None:
        self.set_stats(125665)
        self.fails(r"125664.*125665|125665.*125664")

    def test_a_missing_kernel_line_fails_and_is_marked_missing(self) -> None:
        text = C14_LOG.replace("nanoda kernel accepts the solution\n", "")
        (self.cmp_out / "A.out").write_text(text, encoding="utf-8")
        result = self.fails(r"A: .*nanoda")
        self.assertEqual(
            [k["verdict"] for k in result.kernels if k["name"] == "nanoda"],
            ["missing"],
        )
        self.assertEqual(
            sorted({k["name"] for k in result.kernels if k["verdict"] == "accepts"}),
            sorted(set(KERNELS) - {"nanoda"}),
        )

    def test_a_duplicated_con_count_line_fails(self) -> None:
        line = "con-leche: accepted 125664 declarations (--verified)\n"
        text = C14_LOG.replace(line, line + line)
        (self.cmp_out / "A.out").write_text(text, encoding="utf-8")
        self.fails(r"A: .*con-leche: 2 accepted-count lines")

    def kernel_log(self, kernel: str, line: str) -> None:
        text = C14_LOG.replace(f"{kernel} kernel accepts the solution", line)
        text = text.replace("Your solution is okay!\n", "")
        (self.cmp_out / "A.out").write_text(text, encoding="utf-8")
        (self.cmp_out / "A.rc").write_text("1", encoding="utf-8")

    def verdicts(self, result: Any) -> dict[str, str]:
        return {
            k["name"]: k["verdict"] for k in result.kernels if k["comparator"] == "A"
        }

    def test_a_rejecting_kernel_is_recorded_and_fails_with_exit_one(self) -> None:
        self.kernel_log("nanoda", "nanoda kernel rejected the solution")
        result = self.fails(r"A: .*exited 1")
        want = dict.fromkeys(KERNELS, "accepts") | {"nanoda": "rejected"}
        self.assertEqual(self.verdicts(result), want)

    def test_an_erroring_kernel_alone_is_an_error(self) -> None:
        self.kernel_log("con-ron", "Error while interacting with con-ron kernel")
        result = self.fails(r"A: .*con-ron", status="error")
        want = dict.fromkeys(KERNELS, "accepts") | {"con-ron": "error"}
        self.assertEqual(self.verdicts(result), want)

    def test_an_error_beside_a_rejection_stays_a_fail(self) -> None:
        self.kernel_log("con-ron", "Error while interacting with con-ron kernel")
        text = (self.cmp_out / "A.out").read_text()
        text = text.replace(
            "nanoda kernel accepts the solution", "nanoda kernel rejected the solution"
        )
        (self.cmp_out / "A.out").write_text(text, encoding="utf-8")
        err = "error: nanoda exited with 1\n"
        (self.cmp_out / "A.err").write_text(err, encoding="utf-8")
        result = self.fails(r"A: .*exited 1")
        self.assertEqual(self.verdicts(result)["nanoda"], "rejected")
        self.assertEqual(self.verdicts(result)["con-ron"], "error")

    def test_a_kernel_line_on_stderr_is_not_read(self) -> None:
        self.kernel_log("nanoda", "")
        line = "nanoda kernel accepts the solution\n"
        (self.cmp_out / "A.err").write_text(line, encoding="utf-8")
        result = self.fails(r"A: .*exited 1")
        self.assertEqual(self.verdicts(result)["nanoda"], "missing")

    def test_a_failure_with_no_kernel_line_marks_every_kernel_missing(self) -> None:
        (self.cmp_out / "A.out").write_text("", encoding="utf-8")
        (self.cmp_out / "A.rc").write_text("1", encoding="utf-8")
        result = self.fails(r"A: .*exited 1")
        self.assertEqual(set(self.verdicts(result).values()), {"missing"})

    def test_exit_two_still_records_the_kernel_lines(self) -> None:
        (self.cmp_out / "A.rc").write_text("2", encoding="utf-8")
        result = self.fails(r"cannot run", status="error")
        self.assertEqual(set(self.verdicts(result).values()), {"accepts"})

    def test_a_pinned_config_with_external_kernels_fails_with_no_lake_call(
        self,
    ) -> None:
        doc = {**self.pinned["B"], "external_kernels": {"x": ["/bin/true"]}}
        data = json.dumps(doc, indent=1).encode()
        (self.run_dir / "pristine" / "cfg" / "B.json").write_bytes(data)
        b = dataclasses.replace(
            self.cmps[1], config_sha256=hashlib.sha256(data).hexdigest()
        )
        self.ctx_.cfg = dataclasses.replace(
            self.ctx_.cfg, comparators=(self.cmps[0], b)
        )
        self.fails(r"B: .*external_kernels")
        self.assertEqual(self.lake_calls(), [])

    def test_a_missing_final_line_fails(self) -> None:
        text = C14_LOG.replace("Your solution is okay!\n", "")
        (self.cmp_out / "B.out").write_text(text, encoding="utf-8")
        self.fails(r"B: .*Your solution is okay")

    def test_unequal_con_counts_fail(self) -> None:
        text = C14_LOG.replace("con-ron: accepted 125664", "con-ron: accepted 125663")
        (self.cmp_out / "A.out").write_text(text, encoding="utf-8")
        self.fails(r"A: .*con-leche 125664.*con-ron 125663")

    def test_a_missing_count_line_fails(self) -> None:
        text = C14_LOG.replace(
            "con-leche: accepted 125664 declarations (--verified)\n", ""
        )
        (self.cmp_out / "A.out").write_text(text, encoding="utf-8")
        self.fails(r"A: .*con-leche")

    def test_a_changed_challenge_export_fails_before_any_comparator_runs(self) -> None:
        path = self.run_dir / "exports" / "challenge" / "B.ndjson"
        path.write_text("tampered\n", encoding="utf-8")
        self.fails(r"B: the challenge export changed after C3")
        self.assertEqual(self.lake_calls(), [])
        self.assertEqual(list((self.run_dir / "cmp").iterdir()), [])

    def test_a_challenge_export_with_no_recorded_hash_fails(self) -> None:
        sums = self.run_dir / "exports.sha256"
        sums.write_text(sums.read_text().splitlines()[0] + "\n", encoding="utf-8")
        self.fails(r"B: .*exports\.sha256")
        self.assertEqual(self.lake_calls(), [])

    def test_exit_two_is_an_error(self) -> None:
        (self.cmp_out / "A.rc").write_text("2", encoding="utf-8")
        self.fails(r"A: .*cannot run \(exit 2\)", status="error")

    def test_exit_one_fails(self) -> None:
        (self.cmp_out / "A.rc").write_text("1", encoding="utf-8")
        self.fails(r"A: .*exited 1")

    def test_another_nonzero_exit_fails(self) -> None:
        (self.cmp_out / "A.rc").write_text("3", encoding="utf-8")
        self.fails(r"A: .*exited 3")

    def test_a_nonzero_exit_fails_even_with_the_good_output(self) -> None:
        (self.cmp_out / "B.rc").write_text("1", encoding="utf-8")
        self.assertEqual(self.c12().status, "fail")

    def test_c11_must_have_run(self) -> None:
        self.ctx_.solution_stats = {}
        self.fails(r"A: .*C11")
        self.assertEqual(self.lake_calls(), [])

    def test_comparators_run_one_at_a_time_in_order(self) -> None:
        self.c12()
        names = [
            c.split("--config=/w/cmp/")[1].split(".json")[0] for c in self.cmp_calls()
        ]
        self.assertEqual(names, ["A", "B"])

    def test_the_command_line(self) -> None:
        self.c12()
        expect = [
            f"LAKE {self.run_dir}/cmp :: comparator --config=/w/cmp/{n}.json "
            f"--challenge-from-export=/w/exports/challenge/{n}.ndjson "
            f"--solution-from-export=/w/exports/solution/{n}.ndjson "
            "--inadvisably-no-sandbox"
            for n in "AB"
        ]
        self.assertEqual(self.cmp_calls(), expect)
        self.assertNotIn("--paranoid", " ".join(self.lake_calls()))

    def test_sandbox_has_no_writable_bind_no_tunables_and_runs_in_cmp(self) -> None:
        with mock.patch.object(
            audit_external, "run_sandboxed", wraps=audit_external.run_sandboxed
        ) as spy:
            self.c12()
        self.assertEqual(len(spy.call_args_list), 2)
        for call in spy.call_args_list:
            sb = call.kwargs["sandbox"]
            self.assertEqual(sb.writable, ())
            self.assertFalse(sb.tunables)
            self.assertIsNone(sb.overlay_tree)
            self.assertEqual(call.kwargs["cwd_inside"], "/w/cmp")
            self.assertEqual(call.args[0][0], K436 + "lake")
            options = audit_external.bwrap_options(sb)
            self.assertNotIn("GLIBC_TUNABLES", options)

    def test_generated_config_is_the_pinned_one_plus_four_external_kernels(
        self,
    ) -> None:
        self.c12()
        for name in "AB":
            text = (self.run_dir / "cmp" / f"{name}.json").read_text(encoding="utf-8")
            doc = json.loads(text)
            kernels = doc.pop("external_kernels")
            self.assertEqual(doc, self.pinned[name])
            self.assertEqual(
                kernels,
                {
                    "Lean paranoid": [
                        K436 + "leanchecker-paranoid",
                        "--silent",
                        "--from-export",
                    ],
                    "nanoda": [K436 + "nanoda_bin"],
                    "con-leche": [K436 + "con-leche"],
                    "con-ron": [K436 + "con-ron"],
                },
            )
            for host in (str(self.run_dir), str(self.tmp), str(Path.home())):
                self.assertNotIn(host, text)

    def test_peak_and_log(self) -> None:
        result = self.c12()
        self.assertEqual(result.log, "logs/C12.log")
        log = (self.run_dir / "logs" / "C12.log").read_text(encoding="utf-8")
        self.assertIn("Your solution is okay!", log)

    def test_peak_is_the_maximum(self) -> None:
        peaks = iter([100, 900])

        def fake(*_a: Any, **_k: Any) -> Any:
            return audit_external.Proc(0, C14_LOG, "", next(peaks), False, None)

        with mock.patch.object(audit_external, "run_sandboxed", side_effect=fake):
            result = self.c12()
        self.assertEqual(result.peak_rss_kb, 900)

    def test_a_truncated_output_is_an_error(self) -> None:
        proc = audit_external.Proc(0, C14_LOG, "", 1, False, None, truncated_bytes=5)
        with mock.patch.object(audit_external, "run_sandboxed", return_value=proc):
            self.fails(r"truncated", status="error")

    def test_a_timeout_is_an_error(self) -> None:
        proc = audit_external.Proc(-9, "", "", 1, True, None)
        with mock.patch.object(audit_external, "run_sandboxed", return_value=proc):
            self.fails(r"timed out", status="error")


# ---------------------------------------------------------------------------
# Task 10: C13, the check sequence, verdicts and results.json (R1, R9, R17, R18, R25)
# ---------------------------------------------------------------------------

ALWAYS_FIRST = ["S0", "C1", "C14", "C2", "C18", "C3", "C4"]
FULL_PLAN = [
    *ALWAYS_FIRST,
    "C5",
    "C6",
    "C7",
    "C9",
    "C10",
    "C11",
    "C19",
    "C12",
    "C15",
    "C16",
    "C17",
    "C13",
]
ONE_DAY = 6 * 3600.0


def check_result(
    cid: str, status: str = "pass", seconds: float = 1.0, **kw: Any
) -> Any:
    fields: dict[str, Any] = {
        "id": cid,
        "name": f"name {cid}",
        "status": status,
        "seconds": seconds,
        "peak_rss_kb": None,
        "counts": {},
        "log": "",
        "detail": "" if status == "pass" else f"{cid} {status}",
        "reason": "" if status == "pass" else f"{cid} {status}",
    }
    fields.update(kw)
    return audit_external.CheckResult(**fields)


class VerdictTests(unittest.TestCase):
    def verdict(self, statuses: dict[str, str], partial: bool = False) -> str:
        results = [check_result(cid, st) for cid, st in statuses.items()]
        return str(audit_external.verdict(results, partial))

    def test_all_pass_is_pass(self) -> None:
        self.assertEqual(self.verdict({"S0": "pass", "C1": "pass"}), "pass")

    def test_one_fail_is_fail(self) -> None:
        self.assertEqual(self.verdict({"S0": "pass", "C7": "fail"}), "fail")

    def test_c6_never_counts(self) -> None:
        self.assertEqual(self.verdict({"C1": "pass", "C6": "fail"}), "pass")
        self.assertEqual(self.verdict({"C1": "pass", "C6": "error"}), "pass")

    def test_an_error_alone_is_error(self) -> None:
        self.assertEqual(self.verdict({"C1": "pass", "C9": "error"}), "error")

    def test_fail_beats_error(self) -> None:
        self.assertEqual(self.verdict({"C9": "error", "C10": "fail"}), "fail")

    def test_a_subset_run_is_partial(self) -> None:
        self.assertEqual(self.verdict({"C1": "pass"}, partial=True), "partial")

    def test_a_subset_run_is_partial_whatever_the_statuses(self) -> None:
        self.assertEqual(self.verdict({"C1": "fail"}, partial=True), "partial")
        self.assertEqual(self.verdict({"C1": "error"}, partial=True), "partial")


class PlanChecksTests(unittest.TestCase):
    def test_no_request_is_the_full_sequence(self) -> None:
        self.assertEqual(audit_external.plan_checks(None), FULL_PLAN)

    def test_c12_pulls_in_c5_and_c11_in_order(self) -> None:
        self.assertEqual(
            audit_external.plan_checks({"C12"}), [*ALWAYS_FIRST, "C5", "C11", "C12"]
        )

    def test_c17_pulls_in_c3_c5_c11_and_c16(self) -> None:
        self.assertEqual(
            audit_external.plan_checks({"C17"}),
            [*ALWAYS_FIRST, "C5", "C11", "C16", "C17"],
        )

    def test_c15_pulls_in_c5_and_c16_in_c3_and_c11(self) -> None:
        self.assertEqual(
            audit_external.plan_checks({"C15"}), [*ALWAYS_FIRST, "C5", "C15"]
        )
        self.assertEqual(
            audit_external.plan_checks({"C16"}), [*ALWAYS_FIRST, "C5", "C11", "C16"]
        )

    def test_the_source_checks_sit_between_c12_and_c13(self) -> None:
        checks = audit_external.CHECKS
        self.assertEqual(
            checks[checks.index("C12") :], ("C12", "C15", "C16", "C17", "C13")
        )

    def test_c13_pulls_in_c5_and_c11(self) -> None:
        self.assertEqual(
            audit_external.plan_checks({"C13"}), [*ALWAYS_FIRST, "C5", "C11", "C13"]
        )

    def test_c7_c9_c10_each_pull_in_c5(self) -> None:
        for cid in ("C7", "C9", "C10", "C11"):
            with self.subTest(cid=cid):
                self.assertEqual(
                    audit_external.plan_checks({cid}), [*ALWAYS_FIRST, "C5", cid]
                )

    def test_the_always_first_checks_always_run(self) -> None:
        self.assertEqual(
            audit_external.plan_checks({"C6"})[: len(ALWAYS_FIRST)], ALWAYS_FIRST
        )
        self.assertEqual(audit_external.plan_checks(set()), ALWAYS_FIRST)

    def test_unknown_ids_and_c8_are_refused(self) -> None:
        for bad in ("C8", "C99", "c1", "S1"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                audit_external.plan_checks({"C1", bad})


class TimeoutForTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        self.cfg = audit_external.load_config(AUDIT_JSON)

    def record(self, stamp: str, verdict: str, checks: Any) -> None:
        folder = self.repo / "docs" / "audits" / self.cfg.family / "runs" / stamp
        folder.mkdir(parents=True)
        doc = {"verdict": verdict, "checks": checks}
        (folder / "results.json").write_text(json.dumps(doc), encoding="utf-8")

    def ctx(self, scale: float = 3.0, jobs: int | None = None) -> Any:
        return audit_external.Ctx(
            cfg=self.cfg,
            run_dir=self.repo / "run",
            cache_root=self.repo / "cache",
            tools={},
            closure={},
            results=[],
            jobs=jobs,
            timeout_scale=scale,
            repo_root=self.repo,
        )

    def timeout(self, cid: str, **kw: Any) -> float:
        with (
            mock.patch.object(audit_external, "_usable_cpus", return_value=48),
            mock.patch.object(audit_external, "_mem_available", return_value=2**40),
        ):
            return float(audit_external.timeout_for(self.ctx(**kw), cid))

    def test_no_recorded_run_is_six_hours(self) -> None:
        self.assertEqual(self.timeout("C5"), ONE_DAY)

    def test_scaled_seconds_of_the_last_pass(self) -> None:
        self.record("20261201T000000Z", "pass", [{"id": "C5", "seconds": 100.0}])
        self.assertEqual(self.timeout("C5"), 300.0)
        self.assertEqual(self.timeout("C5", scale=5.0), 500.0)

    def test_newest_pass_wins_and_non_pass_runs_are_skipped(self) -> None:
        self.record("20261201T000000Z", "pass", [{"id": "C5", "seconds": 100.0}])
        self.record("20261202T000000Z", "pass", [{"id": "C5", "seconds": 200.0}])
        self.record("20261203T000000Z", "fail", [{"id": "C5", "seconds": 999.0}])
        self.assertEqual(self.timeout("C5"), 600.0)

    def test_a_check_missing_from_the_pass_is_six_hours(self) -> None:
        self.record("20261201T000000Z", "pass", [{"id": "C5", "seconds": 100.0}])
        self.assertEqual(self.timeout("C7"), ONE_DAY)

    def test_workers_ratio_scales_the_timeout(self) -> None:
        check = {"id": "C10", "seconds": 100.0, "counts": {"workers": 8}}
        self.record("20261201T000000Z", "pass", [check])
        # 100 s x 3 x (8 recorded workers / 4 workers now)
        self.assertEqual(self.timeout("C10", jobs=4), 600.0)
        self.assertEqual(self.timeout("C10", jobs=16), 300.0 * 8 / 16)

    def test_a_malformed_results_file_is_ignored(self) -> None:
        folder = self.repo / "docs" / "audits" / self.cfg.family / "runs" / "9999"
        folder.mkdir(parents=True)
        (folder / "results.json").write_text("{not json", encoding="utf-8")
        self.record("20261201T000000Z", "pass", [{"id": "C5", "seconds": 100.0}])
        self.assertEqual(self.timeout("C5"), 300.0)

    def test_a_small_recorded_time_is_floored_at_a_minute(self) -> None:
        self.record("20261201T000000Z", "pass", [{"id": "C5", "seconds": 1.0}])
        self.assertEqual(self.timeout("C5"), 60.0)

    def test_a_non_finite_or_non_positive_time_is_not_a_record(self) -> None:
        for bad in (0, -5.0, float("nan"), float("inf"), True, "7"):
            with self.subTest(bad=bad):
                folder = self.repo / "docs" / "audits" / self.cfg.family / "runs"
                shutil.rmtree(folder, ignore_errors=True)
                self.record("20261201T000000Z", "pass", [{"id": "C5", "seconds": bad}])
                self.assertEqual(self.timeout("C5"), ONE_DAY)

    def test_a_results_file_with_odd_shapes_is_not_a_record(self) -> None:
        for checks in ({"id": "C5"}, "C5", [3, None, "x"], None):
            with self.subTest(checks=checks):
                folder = self.repo / "docs" / "audits" / self.cfg.family / "runs"
                shutil.rmtree(folder, ignore_errors=True)
                self.record("20261201T000000Z", "pass", checks)
                self.assertEqual(self.timeout("C5"), ONE_DAY)

    def test_the_c10_worker_count_is_computed_once_per_run(self) -> None:
        ctx = self.ctx(jobs=None)
        with (
            mock.patch.object(audit_external, "_usable_cpus", return_value=4),
            mock.patch.object(audit_external, "_mem_available", return_value=2**40),
        ):
            first = audit_external._workers(ctx)
        with mock.patch.object(audit_external, "_usable_cpus", return_value=2):
            self.assertEqual(audit_external._workers(ctx), first)
        self.assertEqual(ctx.workers, 4)

    def test_limit_reads_ctx_and_falls_back_to_the_constant(self) -> None:
        ctx = self.ctx()
        self.assertEqual(audit_external._limit(ctx, 7.0), 7.0)
        ctx.deadline = time.monotonic() + 1000.0
        self.assertAlmostEqual(audit_external._limit(ctx, 7.0), 1000.0, delta=5)
        ctx.deadline = time.monotonic() - 50.0
        self.assertEqual(audit_external._limit(ctx, 7.0), 1.0)


class C13Tests(SolCase):
    def setUp(self) -> None:
        super().setUp()
        self.ctx_ = self.ctx()
        self.assertEqual(audit_external.check_c5(self.ctx_).status, "pass")
        build = self.run_dir / "pristine/.lake/packages/p/.lake/build/lib"
        build.mkdir(parents=True)
        (build / "x.olean").write_bytes(b"pkg")
        self.ctx_.pristine_listing = audit_external.build_listing(
            self.run_dir / "pristine"
        )
        for kind in ("challenge", "solution"):
            for cmp in self.cfg.comparators:
                path = self.run_dir / "exports" / kind / f"{cmp.name}.ndjson"
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(f"{kind} {cmp.name}".encode())
                audit_external.append_export_hash(self.ctx_, path)

    def c13(self) -> Any:
        return audit_external.check_c13(self.ctx_)

    def fails(self, pattern: str) -> None:
        result = self.c13()
        self.assertEqual(result.status, "fail", result.detail)
        self.assertRegex(result.reason, pattern)

    def test_an_intact_run_passes(self) -> None:
        result = self.c13()
        self.assertEqual(result.status, "pass", result.detail)
        self.assertEqual(result.id, "C13")

    def test_a_changed_pristine_listing_fails(self) -> None:
        extra = self.run_dir / "pristine/.lake/packages/p/.lake/build/lib/new.olean"
        extra.write_bytes(b"planted")
        self.fails(r"listing")

    def test_a_third_exports_line_fails(self) -> None:
        with (self.run_dir / "exports.sha256").open("a", encoding="utf-8") as handle:
            handle.write(f"{'0' * 64}  exports/solution/Extra.ndjson\n")
        self.fails(r"exports\.sha256")

    def test_a_missing_exports_line_fails(self) -> None:
        path = self.run_dir / "exports.sha256"
        lines = path.read_text().splitlines()
        path.write_text("\n".join(lines[:-1]) + "\n")
        self.fails(r"exports\.sha256")

    def test_an_empty_or_absent_exports_file_fails(self) -> None:
        path = self.run_dir / "exports.sha256"
        path.write_bytes(b"")
        self.fails(r"exports\.sha256")
        path.unlink()
        self.fails(r"exports\.sha256")

    def test_a_changed_export_fails(self) -> None:
        path = (
            self.run_dir
            / "exports/challenge"
            / f"{self.cfg.comparators[0].name}.ndjson"
        )
        path.write_bytes(b"tampered")
        self.fails(r"changed")

    def test_a_symlinked_export_with_the_same_bytes_fails(self) -> None:
        name = self.cfg.comparators[0].name
        path = self.run_dir / "exports/challenge" / f"{name}.ndjson"
        copy = self.run_dir / "elsewhere.ndjson"
        copy.write_bytes(path.read_bytes())
        path.unlink()
        path.symlink_to(copy)
        self.fails(r"regular file")

    def test_a_missing_export_file_fails(self) -> None:
        name = self.cfg.comparators[0].name
        (self.run_dir / "exports/solution" / f"{name}.ndjson").unlink()
        self.fails(r"regular file")

    def test_a_changed_build_file_fails_the_manifest(self) -> None:
        (self.build() / "lib/lean/Beal/B.olean").write_bytes(b"changed")
        self.fails(r"changed after C5")

    def test_an_empty_manifest_fails(self) -> None:
        (self.run_dir / "manifest.txt").write_bytes(b"")
        self.fails(r"manifest")

    def test_a_manifest_without_a_closure_olean_fails(self) -> None:
        self.ctx_.closure = {**self.closure, "Beal.Extra": None}
        self.fails(r"Beal\.Extra")


REAL_ATTEST = audit_external.attest_sources


class PressureKillerTests(FakeToolCase):
    """R5: no audit starts when systemd-oomd may kill the user's steps."""

    UNITS = ("user@1234.service", "user-1234.slice", "user.slice", "-.slice")
    SETTINGS = ("ManagedOOMMemoryPressure", "ManagedOOMSwap")

    def blocks(
        self, units: Sequence[str], kill: tuple[str, str] | None = None
    ) -> list[str]:
        return [
            "".join(
                [f"Id={unit}\n"]
                + [
                    f"{name}={'kill' if (unit, name) == kill else 'auto'}\n"
                    for name in self.SETTINGS
                ]
            )
            for unit in units
        ]

    USER_UNITS = ("app.slice", "-.slice")

    def systemctl(
        self,
        shown: str,
        *,
        active: int = 0,
        state: str | None = None,
        user: str | None = None,
        shows: tuple[int, int] = (0, 0),
    ) -> None:
        """A fake systemctl: `shown` for the system's units, `user` for the manager's,
        and the exit status of `show` for each."""
        if state is None:
            state = "active" if active == 0 else "inactive"
        if user is None:
            user = "\n".join(self.blocks(self.USER_UNITS))
        (self.tmp / "shown").write_text(shown, encoding="utf-8")
        (self.tmp / "user").write_text(user, encoding="utf-8")
        write_exec(
            self.bin / "systemctl",
            "#!/bin/sh\n"
            f'echo "$@" >> {self.tmp}/argv\n'
            f'if [ "$1" = is-active ]; then echo {state}; exit {active}; fi\n'
            "echo 'Failed to connect to bus' >&2\n"
            "echo 'No medium found' >&2\n"
            f'if [ "$1" = --user ]; then cat {self.tmp}/user; exit {shows[1]}; fi\n'
            f"cat {self.tmp}/shown\n"
            f"exit {shows[0]}\n",
        )

    def refusal(self) -> str:
        text = audit_external.pressure_killer(1234)
        assert text is not None
        self.assertNotIn("\n", text)
        return text

    def test_without_an_active_oomd_no_setting_matters(self) -> None:
        kill = (self.UNITS[0], self.SETTINGS[0])
        for code, state in ((3, "inactive"), (3, "failed"), (4, "inactive")):
            with self.subTest(is_active=code, state=state):
                shown = "\n".join(self.blocks(self.UNITS, kill))
                self.systemctl(shown, active=code, state=state)
                self.assertIsNone(audit_external.pressure_killer(1234))

    def test_an_oomd_that_is_not_stopped_has_its_settings_read(self) -> None:
        kill = (self.UNITS[0], self.SETTINGS[0])
        for state in ("activating", "deactivating", "reloading"):
            with self.subTest(state):
                shown = "\n".join(self.blocks(self.UNITS, kill))
                self.systemctl(shown, active=3, state=state)
                self.assertIn("=kill", self.refusal())

    def test_all_auto_passes_and_asks_for_every_unit(self) -> None:
        self.systemctl("\n".join(self.blocks(self.UNITS)))
        self.assertIsNone(audit_external.pressure_killer(1234))
        self.assertEqual(
            (self.tmp / "argv").read_text(encoding="utf-8").splitlines(),
            [
                "is-active systemd-oomd",
                "show -p Id -p ManagedOOMMemoryPressure -p ManagedOOMSwap -- "
                + " ".join(self.UNITS),
                "--user show -p Id -p ManagedOOMMemoryPressure -p ManagedOOMSwap -- "
                + " ".join(self.USER_UNITS),
            ],
        )

    def test_kill_on_any_unit_names_unit_property_value_and_remedy(self) -> None:
        for unit, name in itertools.product(self.UNITS, self.SETTINGS):
            with self.subTest(unit=unit, setting=name):
                # blocks in reverse order: a unit is matched by its Id=
                shown = self.blocks(self.UNITS, (unit, name))[::-1]
                self.systemctl("\n".join(shown))
                text = self.refusal()
                self.assertIn(f"{unit} has {name}=kill", text)
                target = f"-- {unit}" if unit.startswith("-") else unit
                self.assertIn(
                    f"set {name}=auto with `sudo systemctl edit {target}`", text
                )

    def test_kill_on_a_slice_of_the_user_manager_is_a_refusal(self) -> None:
        good = "\n".join(self.blocks(self.UNITS))
        for unit, name in itertools.product(self.USER_UNITS, self.SETTINGS):
            with self.subTest(unit=unit, setting=name):
                user = "\n".join(self.blocks(self.USER_UNITS, (unit, name)))
                self.systemctl(good, user=user)
                text = self.refusal()
                self.assertIn(f"{unit} of the user manager has {name}=kill", text)
                target = f"-- {unit}" if unit.startswith("-") else unit
                self.assertIn(f"`systemctl --user edit {target}`", text)
                self.assertNotIn("sudo", text)

    def test_every_bad_setting_is_named(self) -> None:
        first = (self.UNITS[0], self.SETTINGS[0])
        shown = self.blocks(self.UNITS, first)
        shown[2] = self.blocks(self.UNITS, (self.UNITS[2], self.SETTINGS[1]))[2]
        user = self.blocks(self.USER_UNITS, ("app.slice", self.SETTINGS[1]))
        self.systemctl("\n".join(shown), user="\n".join(user))
        text = self.refusal()
        for want in (
            f"{self.UNITS[0]} has {self.SETTINGS[0]}=kill",
            f"{self.UNITS[2]} has {self.SETTINGS[1]}=kill",
            f"app.slice of the user manager has {self.SETTINGS[1]}=kill",
        ):
            self.assertIn(want, text)

    def test_a_refusal_names_the_systemctl_command_that_failed(self) -> None:
        good = "\n".join(self.blocks(self.UNITS))
        self.systemctl(good, active=1)
        self.assertIn("`systemctl is-active` failed", self.refusal())
        self.systemctl(good, shows=(1, 0))
        self.assertIn("`systemctl show` failed", self.refusal())

    def test_an_unreadable_setting_is_a_refusal(self) -> None:
        good = "\n".join(self.blocks(self.UNITS))
        short = "\n".join(self.blocks(self.UNITS[:-1]))
        self.systemctl(good, shows=(0, 1))
        self.assertIn("could not be read", self.refusal())
        self.systemctl(good, user=self.blocks(self.USER_UNITS)[0])
        self.assertIn("could not be read", self.refusal())
        cases: dict[str, tuple[str, int, int]] = {
            "is-active fails": (good, 1, 0),
            "show fails": (good, 0, 1),
            "a unit is missing": (short, 0, 0),
            "a property is missing": (
                good.replace("ManagedOOMSwap=auto\n", "", 1),
                0,
                0,
            ),
            "an unknown value": (good.replace("=auto", "=maybe", 1), 0, 0),
        }
        for label, (shown, active, show) in cases.items():
            with self.subTest(label):
                self.systemctl(shown, active=active, shows=(show, 0))
                self.assertIn("could not be read", self.refusal())

    def test_no_systemctl_is_a_refusal(self) -> None:
        with mock.patch.dict(os.environ, {"PATH": str(self.home)}):
            self.assertIn("could not be read", self.refusal())

    def test_a_hanging_systemctl_is_a_refusal(self) -> None:
        hung = subprocess.TimeoutExpired("systemctl", 30)
        with mock.patch.object(subprocess, "run", side_effect=hung) as run:
            self.assertIn("could not be read", self.refusal())
        self.assertGreater(run.call_args.kwargs["timeout"], 0)

    def args(self, *argv: str) -> list[str]:
        return ["--config", str(AUDIT_JSON), *argv]

    def kill_everywhere(self) -> None:
        unit = f"user@{os.getuid()}.service"
        units = (unit, f"user-{os.getuid()}.slice", "user.slice", "-.slice")
        self.systemctl("\n".join(self.blocks(units, (unit, self.SETTINGS[0]))))

    def test_the_audit_entry_refuses_before_it_makes_a_run_directory(self) -> None:
        self.kill_everywhere()
        err = io.StringIO()
        with (
            contextlib.redirect_stderr(err),
            # stubbed so a missing refusal cannot start a real run
            mock.patch.object(audit_external, "_collect_meta"),
            mock.patch.object(audit_external, "run_audit", return_value=0) as run,
        ):
            rc = audit_external.main(self.args("--cache-root", str(self.tmp / "cache")))
        self.assertEqual(rc, 3)
        self.assertEqual(err.getvalue().count("\n"), 1, err.getvalue())
        self.assertIn("ManagedOOMMemoryPressure=kill", err.getvalue())
        run.assert_not_called()
        self.assertFalse((self.tmp / "cache").exists())

    def test_pins_and_scopes_off_ask_nothing(self) -> None:
        self.kill_everywhere()
        cfg = audit_external.load_config(AUDIT_JSON, partial=True)
        for label, argv, scope in (("pins", ["--pins"], True), ("off", [], False)):
            with (
                self.subTest(label),
                mock.patch.object(audit_external.Ctx, "scope", scope),
            ):
                # a cache each: two run directories of one second collide
                cache = str(self.tmp / label)
                args = audit_external._parse_args(
                    self.args("--cache-root", cache, *argv)
                )
                audit_external._make_ctx(args, cfg)
                self.assertFalse((self.tmp / "argv").exists())

    def test_record_and_partial_ask_nothing(self) -> None:
        self.kill_everywhere()
        with mock.patch.object(audit_external, "record", return_value=0) as record:
            self.assertEqual(audit_external.main(["--record", str(self.tmp)]), 0)
        record.assert_called_once()
        self.assertEqual(audit_external.main(self.args("--partial")), 0)
        self.assertFalse((self.tmp / "argv").exists())


class RunnerCase(unittest.TestCase):
    """`main` end to end with every setup step and check replaced by a stub."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.cache = self.tmp / "cache"
        self.calls: list[str] = []
        self.statuses: dict[str, str] = {}
        self.seen: dict[str, Any] = {}
        self.hooks: dict[str, Callable[[Any], None]] = {}
        patches = []
        for name in (
            "write_pristine",
            "fetch_src",
            "fetch_sources",
            "update_pristine",
            "copy_challenges",
            "make_sol",
            "prep_sol",
        ):
            patches.append(mock.patch.object(audit_external, name, self.step(name)))
        patches.append(
            mock.patch.object(audit_external, "pressure_killer", return_value=None)
        )
        patches.append(mock.patch.object(audit_external, "build_tool", self.build_tool))
        patches.append(
            mock.patch.object(audit_external, "compute_closure", self.closure)
        )
        patches.append(
            mock.patch.object(audit_external, "src_root", return_value=self.tmp)
        )
        patches.append(
            mock.patch.object(audit_external, "_last_pass", return_value=None)
        )
        self.attest = mock.Mock(return_value=None)
        patches.append(mock.patch.object(audit_external, "attest_sources", self.attest))
        # hashes real trees; `AwayInputsTests` covers it
        patches.append(mock.patch.object(audit_external, "_away_inputs"))
        for name in (
            "s0",
            *(
                f"c{n}"
                for n in (
                    1,
                    2,
                    3,
                    4,
                    5,
                    6,
                    7,
                    9,
                    10,
                    11,
                    12,
                    13,
                    14,
                    15,
                    16,
                    17,
                    18,
                    19,
                )
            ),
        ):
            patches.append(
                mock.patch.object(audit_external, f"check_{name}", self.check(name))
            )
        for patch in patches:
            patch.start()
            self.addCleanup(patch.stop)

    def step(self, name: str) -> Any:
        def fake(ctx: Any) -> None:
            self.calls.append(name)
            self.seen[name] = ctx
            error = self.statuses.get(name)
            if error == "setup-error":
                raise audit_external.SetupError(f"{name} refused")
            if error == "tool-error":
                raise audit_external.ToolError(f"{name} could not start")
            if error == "no-memory":
                raise audit_external.MeasurementError(f"{name} ran out of resources")

        return fake

    def build_tool(self, ctx: Any, name: str) -> Path:
        self.calls.append(f"build_tool {name}")
        binary = self.tmp / name
        binary.write_bytes(name.encode())
        ctx.tools[name] = binary
        return binary

    def closure(self, *_a: Any, **_k: Any) -> dict[str, Any]:
        self.calls.append("closure")
        return {"OAI.A": None}

    def check(self, name: str) -> Any:
        cid = name.upper()

        def fake(ctx: Any) -> Any:
            self.calls.append(cid)
            self.seen[cid] = ctx
            hook = self.hooks.get(cid)
            if hook is not None:
                hook(ctx)
            return check_result(cid, self.statuses.get(cid, "pass"))

        return fake

    def main(self, *argv: str) -> tuple[int, str]:
        err = io.StringIO()
        args = ["--config", str(AUDIT_JSON), "--cache-root", str(self.cache), *argv]
        with contextlib.redirect_stderr(err):
            rc = audit_external.main(args)
        return rc, err.getvalue()

    def results(self) -> dict[str, Any]:
        found = list(self.cache.glob("audit/runs/*/*/results.json"))
        self.assertEqual(len(found), 1)
        doc = json.loads(found[0].read_text(encoding="utf-8"))
        assert isinstance(doc, dict)
        return doc

    def checks_called(self) -> list[str]:
        return [c for c in self.calls if c in FULL_PLAN]


class C10AloneTests(RunnerCase):
    def test_c10_alone_has_the_checkers_source_and_runs_no_c19(self) -> None:
        _, err = self.main("--checks", "C10")
        self.assertIn("C10", self.checks_called(), err)
        self.assertNotIn("C19", self.checks_called())
        self.assertEqual(
            self.seen["C10"].export_check_bytes,
            (REPO_ROOT / "scripts" / "ExportCheck.lean").read_bytes(),
        )


class RunSequenceTests(RunnerCase):
    def test_a_full_run_passes_in_the_binding_order(self) -> None:
        rc, _ = self.main()
        self.assertEqual(rc, 0)
        self.assertEqual(
            self.calls,
            [
                "write_pristine",
                "S0",
                "fetch_src",
                "fetch_sources",
                "closure",
                "update_pristine",
                "copy_challenges",
                "build_tool lean4export",
                "build_tool lean4lean",
                "make_sol",
                "C1",
                "C14",
                "C2",
                "C18",
                "C3",
                "C4",
                "prep_sol",
                "C5",
                "C6",
                "C7",
                "C9",
                "C10",
                "C11",
                "C19",
                "C12",
                "C15",
                "C16",
                "C17",
                "C13",
            ],
        )
        self.assertEqual(self.results()["verdict"], "pass")

    def test_the_tools_directory_is_created_under_the_cache_root(self) -> None:
        self.main()
        self.assertTrue((self.cache / "audit-tools").is_dir())

    def test_checks_c12_runs_the_needed_subset_in_order(self) -> None:
        rc, _ = self.main("--checks", "C12")
        self.assertEqual(self.checks_called(), [*ALWAYS_FIRST, "C5", "C11", "C12"])
        self.assertEqual(rc, 1)
        self.assertEqual(self.results()["verdict"], "partial")

    def test_prep_runs_only_when_c5_does(self) -> None:
        self.main("--checks", "C1")
        self.assertNotIn("prep_sol", self.calls)

    def test_one_fail_is_exit_1_and_later_checks_still_run(self) -> None:
        self.statuses["C7"] = "fail"
        rc, err = self.main()
        self.assertEqual(rc, 1)
        self.assertIn("C13", self.calls)
        self.assertEqual(self.results()["verdict"], "fail")
        self.assertIn("audit: beal-385: C7: C7 fail", err)

    def test_c6_never_changes_the_verdict(self) -> None:
        for status in ("fail", "error"):
            with self.subTest(status=status):
                self.calls.clear()
                self.statuses["C6"] = status
                shutil.rmtree(self.cache, ignore_errors=True)
                rc, _ = self.main()
                self.assertEqual(rc, 0)
                self.assertEqual(self.results()["verdict"], "pass")

    def test_an_error_alone_is_exit_3(self) -> None:
        self.statuses["C9"] = "error"
        rc, _ = self.main()
        self.assertEqual(rc, 3)
        self.assertEqual(self.results()["verdict"], "error")

    def test_fail_beats_error(self) -> None:
        self.statuses["C9"] = "error"
        self.statuses["C10"] = "fail"
        rc, _ = self.main()
        self.assertEqual(rc, 1)
        self.assertEqual(self.results()["verdict"], "fail")

    def test_s0_not_pass_stops_before_any_setup(self) -> None:
        self.statuses["S0"] = "error"
        rc, _ = self.main()
        self.assertEqual(rc, 3)
        self.assertEqual(self.calls, ["write_pristine", "S0"])

    def test_c1_not_pass_stops_the_run(self) -> None:
        self.statuses["C1"] = "fail"
        rc, _ = self.main()
        self.assertEqual(rc, 1)
        self.assertEqual(self.checks_called(), ["S0", "C1"])

    def test_c2_not_pass_stops_the_run(self) -> None:
        self.statuses["C2"] = "error"
        rc, _ = self.main()
        self.assertEqual(rc, 3)
        self.assertEqual(self.checks_called(), ["S0", "C1", "C14", "C2"])

    def test_update_pristine_runs_before_copy_challenges(self) -> None:
        self.main()
        self.assertLess(
            self.calls.index("update_pristine"), self.calls.index("copy_challenges")
        )

    def test_a_setup_error_is_a_failed_setup_pseudo_check(self) -> None:
        self.statuses["copy_challenges"] = "setup-error"
        rc, err = self.main()
        self.assertEqual(rc, 1)
        entry = self.results()["checks"][-1]
        self.assertEqual((entry["id"], entry["status"]), ("setup", "fail"))
        self.assertIn("copy_challenges refused", entry["reason"])
        self.assertNotIn("make_sol", self.calls)
        self.assertNotIn("C1", self.calls)
        self.assertIn("audit: beal-385: setup: copy_challenges refused", err)

    def test_a_tool_error_in_setup_is_an_error_pseudo_check(self) -> None:
        self.statuses["fetch_src"] = "tool-error"
        rc, _ = self.main()
        self.assertEqual(rc, 3)
        entry = self.results()["checks"][-1]
        self.assertEqual((entry["id"], entry["status"]), ("setup", "error"))
        self.assertNotIn("update_pristine", self.calls)

    def test_a_step_without_memory_in_setup_is_an_error_pseudo_check(self) -> None:
        self.statuses["fetch_src"] = "no-memory"
        rc, err = self.main()
        self.assertEqual(rc, 3)
        entry = self.results()["checks"][-1]
        self.assertEqual((entry["id"], entry["status"]), ("setup", "error"))
        self.assertIn("fetch_src ran out of resources", entry["reason"])
        self.assertNotIn("update_pristine", self.calls)
        self.assertNotIn("Traceback", err)

    def test_a_prep_failure_is_an_error_and_stops(self) -> None:
        self.statuses["prep_sol"] = "setup-error"
        rc, _ = self.main()
        self.assertEqual(rc, 3)
        self.assertNotIn("C5", self.calls)
        self.assertNotIn("C6", self.calls)
        self.assertEqual(self.results()["checks"][-1]["status"], "error")

    def test_each_check_gets_a_deadline_from_the_history(self) -> None:
        left: list[float] = []
        self.hooks["C3"] = lambda ctx: left.append(ctx.deadline - time.monotonic())
        self.main()
        self.assertAlmostEqual(left[0], ONE_DAY, delta=60)


class UsageTests(RunnerCase):
    def refused(self, *argv: str) -> None:
        err = io.StringIO()
        with (
            contextlib.redirect_stderr(err),
            self.assertRaises(SystemExit) as caught,
        ):
            audit_external.main(
                ["--config", str(AUDIT_JSON), "--cache-root", str(self.cache), *argv]
            )
        self.assertEqual(caught.exception.code, 2)
        self.assertEqual(self.calls, [])

    def test_jobs_below_one_is_refused(self) -> None:
        self.refused("--jobs", "0")

    def test_timeout_scale_must_be_positive(self) -> None:
        self.refused("--timeout-scale", "0")
        self.refused("--timeout-scale", "-2")

    def test_unknown_check_ids_and_c8_are_refused(self) -> None:
        self.refused("--checks", "C8")
        self.refused("--checks", "C1,C99")

    def test_family_resolves_under_the_repo_root(self) -> None:
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = audit_external.main(
                ["--family", "beal-385", "--cache-root", str(self.cache)]
            )
        self.assertEqual(rc, 0)
        self.assertEqual(self.results()["family"], "beal-385")

    def test_a_bad_family_is_a_usage_error(self) -> None:
        err = io.StringIO()
        with contextlib.redirect_stderr(err), self.assertRaises(SystemExit):
            audit_external.main(["--family", "../x", "--cache-root", str(self.cache)])

    def test_jobs_and_scale_reach_the_context(self) -> None:
        self.main("--jobs", "3", "--timeout-scale", "2.5")
        self.assertEqual(self.seen["C1"].jobs, 3)
        self.assertEqual(self.seen["C1"].timeout_scale, 2.5)


class ResultsFileTests(RunnerCase):
    def test_results_json_carries_its_version_first(self) -> None:
        self.main()
        self.assertEqual(next(iter(self.results().items())), ("results_version", 3))

    def test_c10_names_are_scrubbed_and_stay_sorted(self) -> None:
        home = str(Path.home())
        record = c10_record(not_passed=[f"{home}/<b>.M", "A.z"])
        record["dupproofs"]["extra"] = [f"{home}/<b>.M: t", "M: a"]

        def add(ctx: Any) -> None:
            result = audit_external._not_run("C10", "r")
            ctx.results.append(dataclasses.replace(result, c10=record))

        self.hooks["C3"] = add
        self.main()
        (found,) = [c["c10"] for c in self.results()["checks"] if c["c10"]]
        self.assertEqual(found["not_passed"], ["A.z", "~/<b>.M"])
        self.assertEqual(found["dupproofs"]["extra"], ["M: a", "~/<b>.M: t"])

    def test_c10_names_keep_listed_entries_and_lose_every_other_home(self) -> None:
        home = str(Path.home())
        record = c10_record()
        record["dupskips"]["observed"] = sorted([f"{home}.L", f"{home}.M"])

        def add(ctx: Any) -> None:
            ctx.cfg = dataclasses.replace(ctx.cfg, expected_dupskips=(f"{home}.L",))
            result = audit_external._not_run("C10", "r")
            ctx.results.append(dataclasses.replace(result, c10=record))

        self.hooks["C3"] = add
        self.main()
        (found,) = [c["c10"] for c in self.results()["checks"] if c["c10"]]
        self.assertEqual(found["dupskips"]["observed"], sorted([f"{home}.L", "~.M"]))

    def test_results_json_says_running_mid_run_then_the_verdict(self) -> None:
        observed: dict[str, Any] = {}

        def peek(ctx: Any) -> None:
            observed.update(self.results())

        self.hooks["C3"] = peek
        self.main()
        self.assertEqual(observed["verdict"], "running")
        self.assertEqual(
            [c["id"] for c in observed["checks"]], ["S0", "C1", "C14", "C2", "C18"]
        )
        self.assertEqual(self.results()["verdict"], "pass")

    def test_the_documented_fields_are_present(self) -> None:
        self.main()
        doc = self.results()
        for key in (
            "family",
            "repo",
            "sha",
            "toolchain",
            "mathlib_rev",
            "inputs",
            "tree_clean",
            "machine",
            "tools",
            "started",
            "finished",
            "checks",
            "verdict",
        ):
            self.assertIn(key, doc)
        self.assertEqual(doc["family"], "beal-385")
        self.assertIsInstance(doc["tree_clean"], bool)
        self.assertEqual(
            set(doc["checks"][0]),
            {
                "id",
                "name",
                "status",
                "seconds",
                "peak_rss_kb",
                "counts",
                "log",
                "detail",
                "reason",
                "kernels",
                "sources",
                "c10",
            },
        )

    def test_comparators_and_sanity_fields_track_the_run(self) -> None:
        early: dict[str, Any] = {}
        mid: dict[str, Any] = {}

        def at_c3(ctx: Any) -> None:
            early.update(self.results())
            first, second = ctx.cfg.comparators
            (ctx.run_dir / "exports.sha256").write_text(
                f"{first.reference_challenge_export_sha256}  "
                f"exports/challenge/{first.name}.ndjson\n"
                f"{'0' * 64}  exports/challenge/{second.name}.ndjson\n",
                encoding="utf-8",
            )

        self.hooks["C3"] = at_c3
        self.hooks["C4"] = lambda ctx: mid.update(self.results())
        self.main()
        cfg = self.seen["C3"].cfg
        (first,) = cfg.comparators[:1]
        empty = {"sha256": None, "reference": None, "attestation": None}
        self.assertEqual(
            early["comparators"][0],
            {
                "name": first.name,
                "theorem_names": list(first.theorem_names),
                "challenge_export": {
                    **empty,
                    "reference": first.reference_challenge_export_sha256,
                },
                "solution_export": {
                    **empty,
                    "reference": first.reference_solution_export_sha256,
                },
            },
        )
        got = mid["comparators"]
        ref = first.reference_challenge_export_sha256
        self.assertEqual(
            got[0]["challenge_export"],
            {"sha256": ref, "reference": ref, "attestation": "match"},
        )
        self.assertEqual(got[1]["challenge_export"]["attestation"], "mismatch")
        self.assertEqual(got[1]["challenge_export"]["sha256"], "0" * 64)
        self.assertIsNone(got[1]["solution_export"]["attestation"])
        final = self.results()
        self.assertEqual(final["comparators"], got)
        self.assertEqual(final["sanity_theorems"], list(cfg.sanity_theorems))

    def test_a_missing_reference_is_unattested_not_null(self) -> None:
        cmp = audit_external.Comparator(
            name="Beal", config="c.json", challenge="c.lean", theorem_names=("A.thm",)
        )
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            (run / "exports.sha256").write_text(
                f"{'7' * 64}  exports/challenge/{cmp.name}.ndjson\n", "utf-8"
            )
            ctx = types.SimpleNamespace(
                run_dir=run, cfg=types.SimpleNamespace(comparators=(cmp,))
            )
            (entry,) = audit_external._comparator_records(ctx)
        self.assertEqual(
            entry["challenge_export"],
            {"sha256": "7" * 64, "reference": None, "attestation": "unattested"},
        )

    def test_inputs_are_repo_relative_git_blob_shas(self) -> None:
        self.main()
        inputs = self.results()["inputs"]
        self.assertEqual(set(inputs), BEAL_INPUTS)
        for rel, blob in inputs.items():
            self.assertRegex(blob, r"^[0-9a-f]{40}$", rel)

    def test_run_record_and_site_derive_the_same_input_set(self) -> None:
        self.main()
        doc = self.results()
        ctx = self.seen["C3"]
        run_side = set(audit_external._input_paths(ctx, "audits/beal-385/audit.json"))

        def origin_json(repo: Path, rel: str) -> dict[str, Any]:
            found = json.loads((repo / rel).read_text(encoding="utf-8"))
            assert isinstance(found, dict)
            return found

        with mock.patch.object(audit_external, "_origin_json", origin_json):
            record_side = set(audit_external._required_inputs(doc, REPO_ROOT))

        class FileReader:
            def blob(self, path: str) -> str | None:
                # The site requires a helper script only where the reader holds it.
                return "0" * 40 if (REPO_ROOT / path).is_file() else None

            def json(self, path: str) -> dict[str, Any] | None:
                return origin_json(REPO_ROOT, path)

        site_side = render_audit_site._required_inputs(doc, "beal-385", FileReader())
        self.assertIsNotNone(site_side)
        self.assertEqual(run_side, BEAL_INPUTS)
        self.assertEqual(record_side, run_side)
        self.assertEqual(set(site_side or []), run_side)

    def test_lean_patches_are_listed_once_in_key_order(self) -> None:
        def src(path: object) -> dict[str, Any]:
            return {"source": {"lean_patch": {"path": path, "sha256": "0" * 64}}}

        tools = {
            "builder": src("builder.patch"),
            "leanprover/lean4:v4.33.0": src("a.patch"),
            "leanprover/lean4:v4.34.1": {"lean4export": {}},
            "leanprover/lean4:v4.35.0": src("a.patch"),
            "leanprover/lean4:v4.36.0": src("b.patch"),
            "leanprover/lean4:v4.37.0": src(7),
            "leanprover/lean4:v4.38.0": {"source": "odd"},
            "leanprover/lean4:v4.39.0": {"source": {"lean_patch": []}},
            "leanprover/lean4:v4.40.0": "odd",
        }
        self.assertEqual(audit_external._lean_patches(tools), ["a.patch", "b.patch"])
        self.assertEqual(audit_external._lean_patches({}), [])

    def test_both_lean_patches_copies_agree(self) -> None:
        def src(path: object) -> dict[str, Any]:
            return {"source": {"lean_patch": {"path": path}}}

        tools = {
            "leanprover/lean4:v4.33.0": src("a.patch"),
            "leanprover/lean4:v4.34.0": src("b.patch"),
            "leanprover/lean4:v4.35.0": src("a.patch"),
            "leanprover/lean4:v4.36.0": src("c.patch"),
            "other": src("d.patch"),
            "leanprover/lean4:v4.37.0": "odd",
            "leanprover/lean4:v4.38.0": {"source": "odd"},
            "leanprover/lean4:v4.39.0": {"source": {"lean_patch": "odd"}},
            "leanprover/lean4:v4.40.0": src(7),
        }
        got = audit_external._lean_patches(tools)
        self.assertEqual(got, ["a.patch", "b.patch", "c.patch"])
        self.assertEqual(render_audit_site._lean_patches(tools), got)

    def test_record_refuses_a_malformed_lean_patch(self) -> None:
        good = {"source": {"lean_patch": {"path": "audits/patches/a.patch"}}}
        bad_cases = (
            {"source": {"lean_patch": {"path": 7}}},
            {"source": {"lean_patch": []}},
            {"source": {"lean_patch": {}}},
        )
        doc = {"family": "f", "toolchain": "leanprover/lean4:v4.34.1"}
        for bad in bad_cases:
            with self.subTest(bad=bad):
                tools = {**self._patch_tools(), "leanprover/lean4:v4.99.0": bad}

                def origin_json(repo: Path, rel: str, t: Any = tools) -> dict[str, Any]:
                    return t if rel == "audits/tools.json" else {}

                with (
                    mock.patch.object(audit_external, "_origin_json", origin_json),
                    self.assertRaises(audit_external.RecordRefused) as ctx,
                ):
                    audit_external._required_inputs(doc, REPO_ROOT)
                self.assertIn(
                    "leanprover/lean4:v4.99.0: source.lean_patch has no path in "
                    "audits/tools.json",
                    str(ctx.exception),
                )
        tools = {
            **self._patch_tools(),
            "leanprover/lean4:v4.99.0": good,
            "builder": {"source": {"lean_patch": 7}},
        }

        def ok_json(repo: Path, rel: str) -> dict[str, Any]:
            return tools if rel == "audits/tools.json" else {}

        with mock.patch.object(audit_external, "_origin_json", ok_json):
            found = audit_external._required_inputs(doc, REPO_ROOT)
        self.assertIn("audits/patches/a.patch", found)

    def _patch_tools(self) -> dict[str, Any]:
        def src(path: str) -> dict[str, Any]:
            return {"source": {"lean_patch": {"path": path, "sha256": "0" * 64}}}

        return {
            "leanprover/lean4:v4.33.0": src("audits/patches/a.patch"),
            "leanprover/lean4:v4.34.1": {
                "lean4export": {"commit": "a" * 40},
                "lean4lean": {"commit": "b" * 40, "patch": "audits/patches/p.patch"},
            },
            "leanprover/lean4:v4.36.0": src("audits/patches/b.patch"),
        }

    def test_a_run_records_every_lean_patch_of_the_tools_json_it_read(self) -> None:
        cfg = types.SimpleNamespace(sanity=None, comparators=())
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "audits").mkdir()
            ctx = types.SimpleNamespace(cfg=cfg, pins=None, repo_root=root)
            base = audit_external._input_paths(ctx, "audits/f/audit.json")
            self.assertNotIn("audits/patches/a.patch", base)  # no tools.json at all
            (root / "audits" / "tools.json").write_text("{not json", "utf-8")
            self.assertEqual(
                audit_external._input_paths(ctx, "audits/f/audit.json"), base
            )
            (root / "audits" / "tools.json").write_text("[]", "utf-8")
            self.assertEqual(
                audit_external._input_paths(ctx, "audits/f/audit.json"), base
            )
            (root / "audits" / "tools.json").write_text(
                json.dumps(self._patch_tools()), "utf-8"
            )
            got = audit_external._input_paths(ctx, "audits/f/audit.json")
        self.assertEqual(got[: len(base)], base)
        self.assertEqual(
            got[len(base) :], ["audits/patches/a.patch", "audits/patches/b.patch"]
        )

    def test_record_requires_every_lean_patch_not_just_the_runs_toolchain(self) -> None:
        tools = self._patch_tools()
        config = {"sanity": None, "comparators": []}

        def origin_json(repo: Path, rel: str) -> dict[str, Any]:
            return tools if rel == "audits/tools.json" else config

        doc = {"family": "f", "toolchain": "leanprover/lean4:v4.34.1"}
        with mock.patch.object(audit_external, "_origin_json", origin_json):
            with_patch = audit_external._required_inputs(doc, REPO_ROOT)
            for key in ("leanprover/lean4:v4.33.0", "leanprover/lean4:v4.36.0"):
                del tools[key]
            without = audit_external._required_inputs(doc, REPO_ROOT)
        self.assertEqual(
            with_patch,
            [*without, "audits/patches/a.patch", "audits/patches/b.patch"],
        )
        self.assertIn("audits/patches/p.patch", without)

    def test_machine_and_tools_are_recorded_without_a_path(self) -> None:
        self.main()
        doc = self.results()
        self.assertGreaterEqual(doc["machine"]["usable_cpus"], 1)
        self.assertGreaterEqual(
            doc["machine"]["threads"], doc["machine"]["usable_cpus"]
        )
        self.assertIn("cpu_model", doc["machine"])
        self.assertGreater(doc["machine"]["mem_total_kb"], 0)
        names = [tool["name"] for tool in doc["tools"]]
        self.assertEqual(names, ["lean4export", "lean4lean"])
        for tool in doc["tools"]:
            self.assertEqual(
                set(tool), {"name", "commit", "patch_sha256", "binary_sha256"}
            )
        self.assertEqual(
            doc["tools"][0]["binary_sha256"],
            hashlib.sha256(b"lean4export").hexdigest(),
        )

    def test_no_absolute_host_path_anywhere(self) -> None:
        original = self.check("c4")

        def with_path(ctx: Any) -> Any:
            result = original(ctx)
            result.detail = f"{ctx.run_dir}/pristine failed under {Path.home()}/x"
            return result

        with mock.patch.object(audit_external, "check_c4", with_path):
            self.main()
        text = (next(self.cache.glob("audit/runs/*/*/results.json"))).read_text()
        self.assertNotIn(str(self.tmp), text)
        self.assertNotIn(str(Path.home()), text)
        self.assertIn("<run>/pristine failed", text)

        def strings(node: Any) -> Iterator[str]:
            if isinstance(node, str):
                yield node
            elif isinstance(node, dict):
                for key, value in node.items():
                    yield key
                    yield from strings(value)
            elif isinstance(node, list):
                for item in node:
                    yield from strings(item)

        for value in strings(json.loads(text)):
            self.assertFalse(value.startswith("/"), value)

    def test_the_file_is_replaced_atomically(self) -> None:
        replaced: list[tuple[str, str]] = []
        real = os.replace

        def spy(src: Any, dst: Any) -> None:
            replaced.append((Path(src).name, Path(dst).name))
            real(src, dst)

        with mock.patch.object(audit_external.os, "replace", spy):
            self.main()
        self.assertTrue(replaced)
        self.assertTrue(all(dst == "results.json" for _, dst in replaced))
        self.assertTrue(all(src != "results.json" for src, _ in replaced))
        run_dir = next(self.cache.glob("audit/runs/*/*"))
        self.assertEqual(sorted(p.name for p in run_dir.glob("*.tmp")), [])


class InterruptTests(RunnerCase):
    def test_keyboard_interrupt_writes_error_and_exits_3(self) -> None:
        def stop(ctx: Any) -> None:
            raise KeyboardInterrupt

        self.hooks["C3"] = stop
        with mock.patch.object(audit_external, "kill_live_groups") as kill:
            rc, err = self.main()
        self.assertEqual(rc, 3)
        kill.assert_called_once_with()
        doc = self.results()
        self.assertEqual(doc["verdict"], "error")
        self.assertEqual(doc["checks"][-1]["reason"], "interrupted")
        self.assertIn("interrupted", err)
        self.assertNotIn("C4", self.calls)

    def test_sigterm_is_an_interrupt_and_the_handler_is_restored(self) -> None:
        def term(ctx: Any) -> None:
            os.kill(os.getpid(), signal.SIGTERM)
            time.sleep(5)

        before = signal.getsignal(signal.SIGTERM)
        self.hooks["C3"] = term
        with mock.patch.object(audit_external, "kill_live_groups") as kill:
            rc, _ = self.main()
        self.assertEqual(rc, 3)
        kill.assert_called_once_with()
        self.assertEqual(self.results()["verdict"], "error")
        self.assertEqual(signal.getsignal(signal.SIGTERM), before)


# ---------------------------------------------------------------------------
# Task 10 review round: S0 overlay source, prerequisites, deadlines, stop path
# ---------------------------------------------------------------------------


class SandboxSourcesExistTests(WorkspaceCase):
    """bwrap refuses a missing bind or overlay source, so setup must create each one."""

    def sources(self, tree: str, writable: tuple[str, ...]) -> list[str]:
        sandbox = audit_external._tree_sandbox(self.ctx(), tree, writable)
        opts = audit_external.bwrap_options(sandbox)
        return [
            opts[i + 1]
            for i, opt in enumerate(opts)
            if opt in ("--overlay-src", "--bind")
        ]

    def test_s0_sandbox_sources_exist_after_write_pristine(self) -> None:
        audit_external.write_pristine(self.ctx())
        sources = self.sources("pristine", ())
        self.assertTrue(sources)
        for source in sources:
            self.assertTrue(Path(source).is_dir(), source)

    def test_every_check_sandbox_has_its_sources(self) -> None:
        ctx = self.ctx()
        audit_external.write_pristine(ctx)
        (self.run_dir / "sol").mkdir()
        audit_external._mount_points(self.run_dir, audit_external.SOL_MOUNTS)
        steps = [
            ("pristine", audit_external.C3_WRITABLE),
            ("pristine", audit_external.C3_EXPORT_WRITABLE),
            ("pristine", audit_external.C11_WRITABLE),
            ("sol", audit_external.PREP_WRITABLE),
            ("sol", audit_external.C5_WRITABLE),
            ("sol", ()),
        ]
        for tree, writable in steps:
            for source in self.sources(tree, writable):
                self.assertTrue(Path(source).is_dir(), f"{tree} {writable}: {source}")


class OutsideExitTests(unittest.TestCase):
    def test_a_non_zero_exit_is_no_judgment(self) -> None:
        with self.assertRaises(audit_external.ToolError):
            audit_external._outside(["false"])

    def test_a_judged_non_zero_exit_is_a_setup_error_not_a_tool_error(self) -> None:
        with self.assertRaises(audit_external.SetupError) as caught:
            audit_external._outside(["false"], judged=True)
        self.assertNotIsInstance(caught.exception, audit_external.ToolError)

    def test_which_judged_statuses_are_a_signal(self) -> None:
        for status in (129, 130, 139, 192, 193):
            signalled = status in (130, 139, 192)
            with self.subTest(status=status):
                with self.assertRaises(audit_external.SetupError) as caught:
                    audit_external._outside(["sh", "-c", f"exit {status}"], judged=True)
                self.assertEqual(
                    isinstance(caught.exception, audit_external.ToolError), signalled
                )


class StopFlagTests(unittest.TestCase):
    def setUp(self) -> None:
        self.addCleanup(audit_external.STOPPING.clear)
        audit_external.STOPPING.clear()

    def test_run_refuses_to_start_after_kill_live_groups(self) -> None:
        audit_external.kill_live_groups()
        with self.assertRaises(audit_external.ToolError):
            audit_external.run(["true"], timeout=5)

    def test_the_internal_worker_kill_does_not_stop_the_audit(self) -> None:
        audit_external._kill_groups()
        self.assertFalse(audit_external.STOPPING.is_set())
        self.assertEqual(audit_external.run(["true"], timeout=5).rc, 0)


class PrerequisiteTests(RunnerCase):
    def test_a_failed_c5_leaves_its_dependents_unrun_and_errored(self) -> None:
        self.statuses["C5"] = "error"
        rc, err = self.main()
        self.assertEqual(rc, 3)
        for cid in ("C7", "C9", "C10", "C11", "C12", "C13"):
            self.assertNotIn(cid, self.calls)
        by_id = {c["id"]: c for c in self.results()["checks"]}
        self.assertEqual(by_id["C7"]["status"], "error")
        self.assertEqual(by_id["C7"]["reason"], "prerequisite C5 did not pass")
        self.assertIn("C6", self.calls)
        self.assertIn("audit: beal-385: C7: prerequisite C5 did not pass", err)

    def test_c12_needs_c3_and_c11(self) -> None:
        self.statuses["C3"] = "fail"
        rc, _ = self.main()
        self.assertEqual(rc, 1)
        self.assertNotIn("C12", self.calls)
        self.assertNotIn("C13", self.calls)
        by_id = {c["id"]: c for c in self.results()["checks"]}
        self.assertEqual(by_id["C12"]["reason"], "prerequisite C3 did not pass")
        self.assertEqual(by_id["C13"]["reason"], "prerequisite C3 did not pass")

    def test_c17_needs_c16_and_c16_needs_c3_and_c11(self) -> None:
        self.statuses["C16"] = "fail"
        self.main()
        self.assertNotIn("C17", self.calls)
        by_id = {c["id"]: c for c in self.results()["checks"]}
        self.assertEqual(by_id["C17"]["reason"], "prerequisite C16 did not pass")
        self.statuses.clear()
        self.statuses["C11"] = "fail"
        self.calls.clear()
        shutil.rmtree(self.cache, ignore_errors=True)
        self.main()
        by_id = {c["id"]: c for c in self.results()["checks"]}
        for cid in ("C15", "C16", "C17"):
            self.assertIn(cid, by_id)
        self.assertNotIn("C16", self.calls)
        self.assertEqual(by_id["C16"]["reason"], "prerequisite C11 did not pass")

    def test_a_failed_attestation_gives_c15_c16_c17_the_same_r10_reason(self) -> None:
        reason = "source toolchain leanprover/lean4:v4.34.1: differs from its manifest"
        self.attest.return_value = reason
        rc, _ = self.main()
        for cid in ("C15", "C16", "C17"):
            self.assertNotIn(cid, self.calls)
        by_id = {c["id"]: c for c in self.results()["checks"]}
        for cid in ("C15", "C16", "C17"):
            with self.subTest(cid=cid):
                self.assertEqual(by_id[cid]["status"], "error")
                self.assertEqual(by_id[cid]["reason"], reason)
        self.assertEqual((rc, self.results()["verdict"]), (3, "error"))
        self.assertIn("C13", self.calls)

    def test_an_error_inside_attestation_is_the_reason_and_the_run_goes_on(
        self,
    ) -> None:
        self.attest.side_effect = REAL_ATTEST
        failure = audit_external.MeasurementError("systemd-run scope failed: x")
        with mock.patch.object(audit_external, "_attest_all", side_effect=failure):
            rc, _ = self.main()
        by_id = {c["id"]: c for c in self.results()["checks"]}
        for cid in ("C15", "C16", "C17"):
            with self.subTest(cid=cid):
                self.assertEqual(by_id[cid]["status"], "error")
                self.assertIn("systemd-run scope failed: x", by_id[cid]["reason"])
        self.assertIn("C13", self.calls)
        self.assertEqual((rc, self.results()["verdict"]), (3, "error"))

    def test_a_failed_c5_is_reported_for_c15_not_the_attestation_reason(self) -> None:
        reason = "source toolchain x: run make audit-toolchain"
        self.attest.return_value = reason
        self.statuses["C5"] = "error"
        self.main()
        by_id = {c["id"]: c for c in self.results()["checks"]}
        self.assertEqual(by_id["C15"]["reason"], "prerequisite C5 did not pass")
        # C11 needs C5, so C16 and C17 name C11, not attestation
        for cid in ("C16", "C17"):
            self.assertEqual(by_id[cid]["reason"], "prerequisite C11 did not pass")

    def test_a_failed_c3_is_reported_without_attesting_c16_or_c17(self) -> None:
        self.attest.return_value = "source toolchain x: run make audit-toolchain"
        self.statuses["C3"] = "fail"
        self.main()
        self.assertEqual(self.attest.call_count, 1)  # C15 only: it does not need C3
        by_id = {c["id"]: c for c in self.results()["checks"]}
        for cid in ("C16", "C17"):
            with self.subTest(cid=cid):
                self.assertEqual(by_id[cid]["reason"], "prerequisite C3 did not pass")

    def test_a_c16_failure_other_than_attestation_leaves_c17_a_prerequisite_error(
        self,
    ) -> None:
        self.statuses["C16"] = "error"
        self.main()
        by_id = {c["id"]: c for c in self.results()["checks"]}
        self.assertEqual(by_id["C17"]["reason"], "prerequisite C16 did not pass")

    def test_an_errored_source_check_makes_the_run_error_and_c13_still_runs(
        self,
    ) -> None:
        for cid in ("C15", "C17"):
            with self.subTest(cid=cid):
                self.calls.clear()
                self.statuses = {cid: "error"}
                shutil.rmtree(self.cache, ignore_errors=True)
                rc, _ = self.main()
                self.assertEqual((rc, self.results()["verdict"]), (3, "error"))
                self.assertIn("C13", self.calls)

    def test_c13_needs_c11(self) -> None:
        self.statuses["C11"] = "fail"
        self.main()
        self.assertNotIn("C13", self.calls)
        by_id = {c["id"]: c for c in self.results()["checks"]}
        self.assertEqual(by_id["C13"]["reason"], "prerequisite C11 did not pass")

    def test_a_subset_run_runs_each_pulled_in_prerequisite(self) -> None:
        rc, _ = self.main("--checks", "C13")
        self.assertEqual(self.checks_called(), [*ALWAYS_FIRST, "C5", "C11", "C13"])
        self.assertEqual(rc, 1)


class SubsetVerdictTests(RunnerCase):
    def test_a_subset_run_with_a_failure_is_still_partial_exit_1(self) -> None:
        self.statuses["C11"] = "error"
        rc, _ = self.main("--checks", "C12")
        self.assertEqual(rc, 1)
        doc = self.results()
        self.assertEqual(doc["verdict"], "partial")
        by_id = {c["id"]: c["status"] for c in doc["checks"]}
        self.assertEqual(by_id["C11"], "error")


class StopPathTests(RunnerCase):
    def test_an_earlier_fail_wins_over_the_interrupt(self) -> None:
        def stop(ctx: Any) -> None:
            raise KeyboardInterrupt

        self.statuses["C3"] = "fail"
        self.hooks["C4"] = stop
        with mock.patch.object(audit_external, "kill_live_groups"):
            rc, _ = self.main()
        self.assertEqual(rc, 1)
        self.assertEqual(self.results()["verdict"], "fail")

    def test_an_interrupted_subset_run_is_partial(self) -> None:
        def stop(ctx: Any) -> None:
            raise KeyboardInterrupt

        self.hooks["C4"] = stop
        with mock.patch.object(audit_external, "kill_live_groups"):
            rc, _ = self.main("--checks", "C7")
        self.assertEqual(rc, 1)
        self.assertEqual(self.results()["verdict"], "partial")

    def test_any_other_exception_is_recorded_then_propagates(self) -> None:
        def boom(ctx: Any) -> None:
            raise RuntimeError("boom")

        self.hooks["C4"] = boom
        with (
            mock.patch.object(audit_external, "kill_live_groups") as kill,
            self.assertRaises(RuntimeError),
        ):
            self.main()
        kill.assert_called_once_with()
        doc = self.results()
        self.assertEqual(doc["verdict"], "error")
        self.assertEqual(doc["checks"][-1]["id"], "run")
        self.assertEqual(doc["checks"][-1]["reason"], "RuntimeError: boom")
        self.assertNotIn("C5", self.calls)

    def test_an_exception_class_nobody_listed_propagates_with_a_verdict(self) -> None:
        class Boom(Exception):
            pass

        def boom(ctx: Any) -> None:
            raise Boom("odd")

        self.hooks["C4"] = boom
        with (
            mock.patch.object(audit_external, "kill_live_groups") as kill,
            self.assertRaises(Boom),
        ):
            self.main()
        kill.assert_called_once_with()
        doc = self.results()
        self.assertEqual(doc["verdict"], "error")
        self.assertTrue(doc["checks"][-1]["reason"].startswith("Boom:"))

    def test_system_exit_is_recorded_then_propagates(self) -> None:
        def leave(ctx: Any) -> None:
            raise SystemExit(7)

        self.hooks["C4"] = leave
        with (
            mock.patch.object(audit_external, "kill_live_groups") as kill,
            self.assertRaises(SystemExit) as caught,
        ):
            self.main()
        self.assertEqual(caught.exception.code, 7)
        kill.assert_called_once_with()
        doc = self.results()
        self.assertEqual(doc["verdict"], "error")
        self.assertTrue(doc["checks"][-1]["reason"].startswith("SystemExit"))

    def test_a_signal_during_cleanup_does_not_cut_it_short(self) -> None:
        def stop(ctx: Any) -> None:
            raise KeyboardInterrupt

        def noisy() -> None:
            os.kill(os.getpid(), signal.SIGTERM)
            os.kill(os.getpid(), signal.SIGINT)

        before = [signal.getsignal(s) for s in (signal.SIGINT, signal.SIGTERM)]
        self.hooks["C4"] = stop
        with mock.patch.object(audit_external, "kill_live_groups", noisy):
            rc, _ = self.main()
        self.assertEqual(rc, 3)
        self.assertEqual(self.results()["verdict"], "error")
        after = [signal.getsignal(s) for s in (signal.SIGINT, signal.SIGTERM)]
        self.assertEqual(before, after)

    def test_sighup_is_an_interrupt_like_sigterm(self) -> None:
        def hang_up(ctx: Any) -> None:
            os.kill(os.getpid(), signal.SIGHUP)
            time.sleep(5)

        before = signal.getsignal(signal.SIGHUP)
        self.hooks["C3"] = hang_up
        with mock.patch.object(audit_external, "kill_live_groups") as kill:
            rc, _ = self.main()
        self.assertEqual(rc, 3)
        kill.assert_called_once_with()
        self.assertEqual(signal.getsignal(signal.SIGHUP), before)


class CliMisuseTests(RunnerCase):
    def refused(self, *argv: str) -> None:
        with (
            contextlib.redirect_stderr(io.StringIO()),
            self.assertRaises(SystemExit) as caught,
        ):
            audit_external.main(["--config", str(AUDIT_JSON), *argv])
        self.assertEqual(caught.exception.code, 2)
        self.assertEqual(self.calls, [])

    def test_checks_without_ids_is_refused(self) -> None:
        self.refused("--checks", "", "--cache-root", str(self.cache))
        self.refused("--checks", ",", "--cache-root", str(self.cache))

    def test_partial_with_a_run_flag_is_refused(self) -> None:
        self.refused("--partial", "--checks", "C1")
        self.refused("--partial", "--jobs", "2")
        self.refused("--partial", "--cache-root", str(self.cache))

    def test_a_relative_cache_root_is_refused(self) -> None:
        self.refused("--cache-root", "relative/dir")

    def test_the_cache_root_is_resolved(self) -> None:
        self.cache.mkdir()
        link = self.tmp / "link"
        link.symlink_to(self.cache)
        with contextlib.redirect_stderr(io.StringIO()):
            rc = audit_external.main(
                ["--config", str(AUDIT_JSON), "--cache-root", str(link)]
            )
        self.assertEqual(rc, 0)
        self.assertEqual(self.seen["C1"].cache_root, self.cache.resolve())
        self.assertTrue(self.seen["C1"].run_dir.is_relative_to(self.cache.resolve()))


class ScrubTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.real = Path(tmp.name).resolve()
        (self.real / "cache" / "run").mkdir(parents=True)
        self.link = self.real / "link"
        self.link.symlink_to(self.real / "cache")
        self.ctx = audit_external.Ctx(
            cfg=audit_external.load_config(AUDIT_JSON),
            run_dir=self.link / "run",
            cache_root=self.link,
            tools={},
            closure={},
            results=[],
            jobs=None,
            timeout_scale=3.0,
            repo_root=self.real / "repo",
        )

    def scrub(self, text: str) -> str:
        pairs = audit_external._path_pairs(self.ctx)
        return str(audit_external._scrub(text, pairs))

    def test_the_cache_root_is_replaced_as_given_and_as_resolved(self) -> None:
        got = self.scrub(
            f"{self.link}/audit-tools/x and {self.real}/cache/audit-tools/y"
        )
        self.assertEqual(got, "<cache>/audit-tools/x and <cache>/audit-tools/y")

    def test_the_run_dir_wins_over_the_cache_root(self) -> None:
        self.assertEqual(self.scrub(f"{self.link}/run/pristine"), "<run>/pristine")
        self.assertEqual(self.scrub(f"{self.real}/cache/run"), "<run>")

    def test_a_longer_sibling_name_is_not_a_match(self) -> None:
        text = f"{self.link}2/x and {self.link}-b"
        self.assertEqual(self.scrub(text), text)

    def test_a_path_ends_at_a_space_quote_or_end_of_string(self) -> None:
        self.assertEqual(
            self.scrub(f"'{self.link}' at {self.link} then {self.link}"),
            "'<cache>' at <cache> then <cache>",
        )


class TreeCleanTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.repo = self.tmp / "fixture"
        self.repo.mkdir()
        (self.repo / "tracked.txt").write_text("one\n")
        self.git("init", "-q")
        self.git("add", "tracked.txt")
        self.git(
            "-c",
            "user.name=fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "commit",
            "-q",
            "-m",
            "fixture",
        )

    def git(self, *args: str) -> None:
        env = {
            k: v
            for k, v in os.environ.items()
            if k not in GIT_VARS and not k.startswith("GIT_CONFIG")
        }
        env["GIT_CONFIG_GLOBAL"] = "/dev/null"
        env["GIT_CONFIG_NOSYSTEM"] = "1"
        subprocess.run(
            ["git", "-C", str(self.repo), *args],
            check=True,
            env=env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
        )

    def test_a_clean_tree_is_clean(self) -> None:
        self.assertTrue(audit_external._tree_clean(self.repo))

    def test_a_modified_tracked_file_is_not_clean(self) -> None:
        (self.repo / "tracked.txt").write_text("two\n")
        self.assertFalse(audit_external._tree_clean(self.repo))

    def test_only_untracked_files_leave_it_clean(self) -> None:
        (self.repo / "new.txt").write_text("untracked\n")
        self.assertTrue(audit_external._tree_clean(self.repo))

    def test_an_exported_git_dir_elsewhere_does_not_redirect_the_judgment(self) -> None:
        other = self.tmp / "other"
        other.mkdir()
        (self.repo / "tracked.txt").write_text("two\n")
        self.git("init", "-q", str(other))
        env = {"GIT_DIR": str(other / ".git"), "GIT_WORK_TREE": str(other)}
        with mock.patch.dict(os.environ, env):
            self.assertFalse(audit_external._tree_clean(self.repo))

    def test_a_directory_that_is_not_a_repo_is_not_clean(self) -> None:
        plain = self.tmp / "plain"
        plain.mkdir()
        with mock.patch.dict(os.environ, {"GIT_CEILING_DIRECTORIES": str(self.tmp)}):
            self.assertFalse(audit_external._tree_clean(plain))


# --- Task 11: --pins and --record (R20, R22) ------------------------------------------

FAMILY_ID = "fam-1"
STAMP_ID = "20261217T120000Z"
HOSTNAME = "claudebox"
CLEAN_ENV = {
    k: v
    for k, v in os.environ.items()
    if k not in GIT_VARS and not k.startswith("GIT_CONFIG")
}
RECORD_INPUTS = (
    "scripts/audit_external.py",
    "scripts/audit_sources.py",
    "scripts/audit_toolchain.py",
    "scripts/audit_mathlib.py",
    "scripts/audit_jobs.py",
    "scripts/ExportCheck.lean",
    f"audits/{FAMILY_ID}/audit.json",
    f"audits/{FAMILY_ID}/Sanity.lean",
    f"audits/{FAMILY_ID}/Beal.targets.txt",
    "audits/tools.json",
    "audits/patches/p.patch",
)
RECORD_FILES = {
    f"audits/{FAMILY_ID}/audit.json": json.dumps(
        {
            "family": FAMILY_ID,
            "toolchain": "leanprover/lean4:v4.34.1",
            "sanity": f"audits/{FAMILY_ID}/Sanity.lean",
            "comparators": [
                {
                    "name": "Beal",
                    # the audited repo's files: no record lists them
                    "config": "ComparatorChallenges/Beal.json",
                    "challenge": "ComparatorChallenges/Beal.lean",
                    "theorem_names": ["A.thm"],
                    "targets": f"audits/{FAMILY_ID}/Beal.targets.txt",
                    "reference_challenge_export_sha256": "a" * 64,
                }
            ],
            "sanity_theorems": ["S.one"],
        }
    ),
    "audits/tools.json": json.dumps(
        {
            "leanprover/lean4:v4.34.1": {
                "lean4export": {"url": "https://x", "commit": "a" * 40},
                "lean4lean": {
                    "url": "https://x",
                    "commit": "b" * 40,
                    "patch": "audits/patches/p.patch",
                    "patch_sha256": "c" * 64,
                },
            },
            "leanprover/lean4:v4.36.0": {
                "lean4lean": {
                    "url": "https://x",
                    "commit": "b" * 40,
                    "patch": "audits/patches/p.patch",
                    "patch_sha256": "c" * 64,
                },
            },
        }
    ),
}
DUPSKIP_SHA = "c" * 64
DROPPED = ("C5", "C7", "C9", "C10", "C11")
CODED = ("C5", "C6", "C7", "C9", "C10", "C11")
ALL_CHECK_IDS = ("S0", "C1", "C2", "C3", "C4", *CODED, "C12", "C13")
C12_GOOD = [
    "Running Lean paranoid kernel on solution",
    "Lean paranoid kernel accepts the solution",
    "Running con-leche kernel on solution",
    "con-leche kernel accepts the solution",
    "con-leche: accepted 125664 declarations (--verified)",
    "con-ron: accepted 125664 declarations (--verified)",
    "Running nanoda kernel on solution",
    "nanoda kernel rejected the solution",
    "Error while interacting with Lean default kernel",
    "Your solution is okay!",
    "WARNING: Sandbox disabled, this run is not trustworthy.",
]


def run_git(repo: Path, *args: str) -> str:
    env = dict(CLEAN_ENV)
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    done = subprocess.run(
        [
            "git",
            "-c",
            "user.name=fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-C",
            str(repo),
            *args,
        ],
        check=True,
        env=env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
    )
    return done.stdout.strip()


def tree_files(root: Path) -> dict[str, bytes]:
    return {
        p.relative_to(root).as_posix(): p.read_bytes()
        for p in sorted(root.rglob("*"))
        if p.is_file() and ".git" not in p.relative_to(root).parts
    }


RECORD_MANIFEST = "aa  lib/lean/Secret.Audited.olean\nbb  lib/lean/Other.olean\n"
RECORD_MANIFEST_SHA = hashlib.sha256(RECORD_MANIFEST.encode()).hexdigest()


class RecordCase(unittest.TestCase):
    """A repo with a bare origin, a fake run directory and `record` over them."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        self.home = self.tmp / "home"
        self.home.mkdir()
        env = mock.patch.dict(os.environ, {"HOME": str(self.home)})
        env.start()
        self.addCleanup(env.stop)
        host = mock.patch.object(audit_external, "_hostname", return_value=HOSTNAME)
        host.start()
        self.addCleanup(host.stop)
        quiet = mock.patch("sys.stdout", new_callable=io.StringIO)
        quiet.start()
        self.addCleanup(quiet.stop)
        self.origin = self.tmp / "origin.git"
        self.repo = self.tmp / "repo"
        self.repo.mkdir()
        run_git(self.tmp, "init", "-q", "--bare", "-b", "master", str(self.origin))
        run_git(self.repo, "init", "-q", "-b", "master")
        for rel in RECORD_INPUTS:
            path = self.repo / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(RECORD_FILES.get(rel, f"content of {rel}\n"), "utf-8")
        run_git(self.repo, "add", "--", *RECORD_INPUTS)
        run_git(self.repo, "commit", "-q", "-m", "inputs")
        run_git(self.repo, "remote", "add", "origin", str(self.origin))
        run_git(self.repo, "push", "-q", "origin", "master")
        self.cache = self.home / ".cache" / "math-proofs"
        self.run_dir = self.cache / "audit" / "runs" / FAMILY_ID / STAMP_ID
        self.logs: dict[str, str] = {}
        self.doc = self.base_doc()

    def blob(self, rel: str) -> str:
        return run_git(self.repo, "rev-parse", f"origin/master:{rel}")

    def base_doc(self) -> dict[str, Any]:
        checks = []
        for cid in ALL_CHECK_IDS:
            checks.append(
                {
                    "id": cid,
                    "name": f"name {cid}",
                    "status": "pass",
                    "seconds": 1.0,
                    "peak_rss_kb": None,
                    "counts": {},
                    "log": f"logs/{cid}.log",
                    "detail": f"detail of {cid} from audited code",
                    "reason": "",
                }
            )
            if cid == "C5":
                checks[-1]["detail"] = f"manifest_sha256 {RECORD_MANIFEST_SHA}"
        for check in checks:
            if check["id"] == "C10":
                check["detail"] = f"dupskip_sha256 {DUPSKIP_SHA}"
                check["counts"] = {"dupskips": 3}
        return {
            "family": FAMILY_ID,
            "repo": "https://example.com/r.git",
            "sha": "d" * 40,
            "toolchain": "leanprover/lean4:v4.34.1",
            "mathlib_rev": "e" * 40,
            "inputs": {rel: self.blob(rel) for rel in RECORD_INPUTS},
            "tree_clean": True,
            "machine": {},
            "tools": [],
            "started": "2026-12-17T12:00:00Z",
            "finished": "2026-12-17T16:00:00Z",
            "checks": checks,
            "verdict": "pass",
            "comparators": [
                {
                    "name": "Beal",
                    "theorem_names": ["A.thm"],
                    "challenge_export": {
                        "sha256": "a" * 64,
                        "reference": "a" * 64,
                        "attestation": "match",
                    },
                    "solution_export": {
                        "sha256": None,
                        "reference": None,
                        "attestation": None,
                    },
                }
            ],
            "sanity_theorems": ["S.one"],
        }

    def stage(self) -> Path:
        """Write the run directory from `self.doc` and `self.logs`."""
        logs = self.run_dir / "logs"
        logs.mkdir(parents=True, exist_ok=True)
        for cid in ALL_CHECK_IDS:
            text = self.logs.get(cid, f"log of {cid}\n")
            (logs / f"{cid}.log").write_text(text, encoding="utf-8")
        (self.run_dir / "results.json").write_text(
            json.dumps(self.doc, indent=1), encoding="utf-8"
        )
        (self.run_dir / "manifest.txt").write_text(RECORD_MANIFEST)
        (self.run_dir / "exports.sha256").write_text(
            f"{'a' * 64}  exports/challenge/Beal.ndjson\n"
        )
        export = self.run_dir / "exports" / "solution"
        export.mkdir(parents=True, exist_ok=True)
        (export / "Beal.ndjson").write_text("{}\n")
        return self.run_dir

    @property
    def target(self) -> Path:
        return self.repo / "docs" / "audits" / FAMILY_ID / "runs" / STAMP_ID

    def record(self) -> tuple[int, str]:
        err = io.StringIO()
        with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
            rc = audit_external.record(self.stage(), self.repo, self.cache)
        return rc, err.getvalue()

    def recorded(self, name: str) -> str:
        return (self.target / name).read_text(encoding="utf-8")

    def recorded_doc(self) -> dict[str, Any]:
        doc = json.loads(self.recorded("results.json"))
        assert isinstance(doc, dict)
        return doc

    def recorded_check(self, cid: str) -> dict[str, Any]:
        found = [c for c in self.recorded_doc()["checks"] if c["id"] == cid]
        self.assertEqual(len(found), 1)
        return dict(found[0])

    def assert_refused(self, why: str) -> None:
        before = tree_files(self.repo)
        rc, err = self.record()
        self.assertEqual(rc, 1, err)
        self.assertIn(why, err)
        self.assertFalse(self.target.exists())
        self.assertEqual(tree_files(self.repo), before)
        leftovers = list((self.repo / "docs").rglob(".record-*"))
        self.assertEqual(leftovers, [])


def c10_record(**extra: Any) -> dict[str, Any]:
    """A passing C10's record, as `_c10_record` writes it."""
    empty: dict[str, list[str]] = {"observed": [], "missing": [], "extra": []}
    return {
        "limit_gib": 8,
        "peak_rss_kb": 100,
        "peak_module": "A.B",
        "longest_seconds": 1.5,
        "longest_module": "A.B",
        "not_passed": [],
        "away": [],
        "own_limits": [],
        "dupskips": copy.deepcopy(empty),
        "dupproofs": copy.deepcopy(empty),
        "empty_modules": copy.deepcopy(empty),
        **extra,
    }


class C10PublicRecordTests(RecordCase):
    """R15: what `record` requires and keeps of a version 3 run's `c10`."""

    def setUp(self) -> None:
        super().setUp()
        self.doc["results_version"] = 3
        for item in self.doc["checks"]:
            item["c10"] = None
        self.c10 = next(c for c in self.doc["checks"] if c["id"] == "C10")
        self.c10["c10"] = c10_record()
        self.c10["counts"] = {"dupskips": 0}

    def attest_lists(self, **lists: list[str]) -> None:
        """Push an `audit.json` with these `expected_*` lists, and attest it."""
        rel = f"audits/{FAMILY_ID}/audit.json"
        path = self.repo / rel
        config = {**json.loads(path.read_text(encoding="utf-8")), **lists}
        path.write_text(json.dumps(config), encoding="utf-8")
        run_git(self.repo, "add", "--", rel)
        run_git(self.repo, "commit", "-q", "-m", "lists")
        run_git(self.repo, "push", "-q", "origin", "master")
        self.doc["inputs"][rel] = self.blob(rel)

    def failing(self, **extra: Any) -> None:
        self.c10["status"] = self.doc["verdict"] = "fail"
        self.c10["c10"] = c10_record(**extra)

    def refuse(self, why: str, **extra: Any) -> None:
        self.c10["c10"] = c10_record(**extra)
        self.assert_refused(why)

    def test_the_record_is_kept_for_c10_and_nulled_elsewhere(self) -> None:
        next(c for c in self.doc["checks"] if c["id"] == "C9")["c10"] = c10_record()
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        self.assertEqual(self.recorded_check("C10")["c10"], c10_record())
        self.assertIsNone(self.recorded_check("C9")["c10"])

    def test_a_failing_c10_keeps_its_lists_and_names(self) -> None:
        name = f"{self.home}/<script>.M"
        lists = {"observed": [], "missing": ["<i>: x"], "extra": []}
        self.c10["status"] = self.doc["verdict"] = "fail"
        self.c10["c10"] = c10_record(not_passed=[name], dupproofs=lists)
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        kept = self.recorded_check("C10")["c10"]
        self.assertEqual(kept["not_passed"], ["~/<script>.M"])
        self.assertEqual(kept["dupproofs"], lists)
        self.assertNotIn(str(self.home), self.recorded("results.json"))

    def test_a_c10_that_measured_nothing_records_nulls(self) -> None:
        self.c10["c10"] = c10_record(
            peak_rss_kb=None,
            peak_module=None,
            longest_seconds=None,
            longest_module=None,
        )
        rc, err = self.record()
        self.assertEqual(rc, 0, err)

    def test_a_version_2_run_without_a_c10_entry_records(self) -> None:
        self.doc["checks"].remove(self.c10)
        self.doc["verdict"] = "error"
        rc, err = self.record()
        self.assertEqual(rc, 0, err)

    def test_a_passing_run_needs_one_passing_c10(self) -> None:
        self.doc["checks"].remove(self.c10)
        self.assert_refused("verdict is pass")
        self.doc["checks"].append(self.c10)
        self.c10["status"] = "fail"
        self.assert_refused("verdict is pass")
        self.never_started()
        self.doc["verdict"] = "pass"
        self.assert_refused("verdict is pass")

    def test_two_c10_entries_are_refused(self) -> None:
        self.doc["checks"].append(copy.deepcopy(self.c10))
        for verdict in ("pass", "fail"):
            with self.subTest(verdict=verdict):
                self.doc["verdict"] = verdict
                self.assert_refused("more than one C10")

    def test_a_status_the_tool_does_not_write_is_refused(self) -> None:
        self.doc["verdict"] = "fail"
        for bad in ("PASS", "skip", None):
            with self.subTest(status=bad):
                self.c10["status"] = bad
                self.assert_refused("C10: status")

    def test_a_c10_record_without_a_version_is_refused(self) -> None:
        del self.doc["results_version"]
        for record in (c10_record(), {}, None):
            with self.subTest(record=record):
                self.c10["c10"] = record
                self.assert_refused("results_version is absent")
        del self.c10["c10"]
        self.assert_refused("results_version is absent")  # the other checks' keys

    def test_a_measure_that_is_no_figure_is_refused(self) -> None:
        cases: dict[str, tuple[float, ...]] = {
            "limit_gib": (0, 7, 16, -8, 10**30),
            "peak_rss_kb": (-1, 10**30),
            "longest_seconds": (float("nan"), float("inf"), -1.0, 1e30),
        }
        for key, values in cases.items():
            for bad in values:
                with self.subTest(key=key, value=bad):
                    self.refuse(key, **{key: bad})

    def test_a_passing_c10_counts_its_observed_dupskips(self) -> None:
        one = {"observed": ["x"], "missing": [], "extra": []}
        for counts in ({"dupskips": 0}, {"dupskips": True}, {}, None):
            with self.subTest(counts=counts):
                self.c10["counts"] = counts
                self.refuse("dupskips count", dupskips=one)

    def test_the_recorded_lists_are_sorted_after_the_scrub(self) -> None:
        names = ["a.x", HOSTNAME]  # sorted as written; `<host>` sorts first
        lists = {"observed": [], "missing": [], "extra": list(names)}
        self.failing(not_passed=list(names), dupproofs=lists)
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        kept = self.recorded_check("C10")["c10"]
        self.assertEqual(kept["not_passed"], ["<host>", "a.x"])
        self.assertEqual(kept["dupproofs"]["extra"], ["<host>", "a.x"])

    def test_the_largest_and_longest_module_are_scrubbed_alike(self) -> None:
        listed, other = f"A.{HOSTNAME}", f"B.{HOSTNAME}"
        self.attest_lists(expected_empty_modules=[listed])
        for peak, longest in ((listed, other), (other, listed)):
            with self.subTest(peak=peak):
                self.failing(peak_module=peak, longest_module=longest)
                rc, err = self.record()
                self.assertEqual(rc, 0, err)
                kept = self.recorded_check("C10")["c10"]
                want = {listed: listed, other: "B.<host>"}
                self.assertEqual(kept["peak_module"], want[peak])
                self.assertEqual(kept["longest_module"], want[longest])
                shutil.rmtree(self.target)

    def test_listed_entries_are_stored_word_for_word(self) -> None:
        name = f"A.{HOSTNAME}"
        self.attest_lists(
            expected_dupskips=[f"{name}.t"],
            expected_dupproofs=[f"{name}: t"],
            expected_empty_modules=[name],
        )
        listed = {
            key: {"observed": [entry], "missing": [], "extra": []}
            for key, entry in (
                ("dupskips", f"{name}.t"),
                ("dupproofs", f"{name}: t"),
                ("empty_modules", name),
            )
        }
        other = f"B.{HOSTNAME}"
        self.failing(peak_module=name, not_passed=[name, other], **listed)
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        kept = self.recorded_check("C10")["c10"]
        for key, lists in listed.items():
            self.assertEqual(kept[key], lists)
        self.assertEqual(kept["peak_module"], name)
        self.assertEqual(kept["not_passed"], [name, "B.<host>"])

    def test_the_home_path_is_replaced_wherever_a_name_holds_it(self) -> None:
        home = str(self.home)
        encoded = urllib.parse.quote(home, safe="")
        forms = [f"{home}{tail}" for tail in (".M", "_M", "+M", "@M", "M")]
        forms += [f"{encoded}.P", f"{encoded.lower()}.Q"]
        unlisted = {"observed": [], "missing": [], "extra": sorted(forms)}
        self.failing(longest_module=f"{home}.M", dupproofs=unlisted)
        self.logs["S0"] = f"{home}.log-text\n"
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        kept = self.recorded_check("C10")["c10"]
        want = ["~+M", "~.M", "~.P", "~.Q", "~@M", "~M", "~_M"]
        self.assertEqual(kept["dupproofs"]["extra"], want)
        self.assertEqual(kept["longest_module"], "~.M")
        # the scrub of other text is as it was
        self.assertIn(f"{home}.log-text", self.recorded("logs/S0.log"))

    def test_an_absent_record_is_refused(self) -> None:
        del self.c10["c10"]
        self.assert_refused("c10 record is not an object")

    def test_a_null_record_is_refused(self) -> None:
        self.c10["c10"] = None
        self.assert_refused("c10 record is not an object")

    def test_a_missing_or_added_key_is_refused(self) -> None:
        del self.c10["c10"]["limit_gib"]
        self.assert_refused("keys")
        self.refuse("keys", note="x")

    def test_a_wrong_type_is_refused(self) -> None:
        for key, bad in (
            ("limit_gib", True),
            ("peak_rss_kb", 1.5),
            ("peak_module", 3),
            ("longest_seconds", "1"),
            ("longest_module", []),
        ):
            with self.subTest(key=key):
                self.refuse(key, **{key: bad})

    def test_an_unsorted_or_repeated_name_list_is_refused(self) -> None:
        self.c10["status"] = self.doc["verdict"] = "fail"
        for bad in (["b", "a"], ["a", "a"], [1], "a"):
            with self.subTest(bad=bad):
                self.refuse("not_passed", not_passed=bad)

    def test_a_malformed_list_entry_is_refused(self) -> None:
        for key in audit_external.C10_LISTS:
            for bad in (
                None,
                {"observed": [], "missing": []},
                {"observed": [], "missing": [], "extra": [2]},
                {"observed": ["b", "a"], "missing": [], "extra": []},
            ):
                with self.subTest(key=key, bad=bad):
                    self.refuse(key, **{key: bad})

    def test_a_passing_c10_with_an_unpassed_module_is_refused(self) -> None:
        self.refuse("passed but", not_passed=["A.B"])

    def test_a_passing_c10_with_a_missing_or_extra_entry_is_refused(self) -> None:
        for key in audit_external.C10_LISTS:
            for kind in ("missing", "extra"):
                with self.subTest(key=key, kind=kind):
                    lists = {"observed": [], "missing": [], "extra": [], kind: ["x"]}
                    self.refuse(f"passed but {key}", **{key: lists})

    def never_started(self) -> None:
        """C10's entry as `_not_run` writes it when a prerequisite did not pass."""
        entry = audit_external._not_run("C10", "prerequisite C5 did not pass")
        self.c10.update(dataclasses.asdict(entry))
        self.doc["verdict"] = "error"

    def test_a_c10_that_never_started_records_without_a_record(self) -> None:
        self.never_started()
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        self.assertIsNone(self.recorded_check("C10")["c10"])

    def test_a_pass_or_a_fail_with_a_null_record_is_refused(self) -> None:
        for status in ("pass", "fail"):
            with self.subTest(status=status):
                self.never_started()
                self.c10["status"] = self.doc["verdict"] = status
                self.assert_refused("c10 record is not an object")

    def test_an_error_from_a_c10_that_started_needs_its_record(self) -> None:
        self.c10.update(status="error", name="lean4lean replay", c10=None)
        self.doc["verdict"] = "error"
        self.assert_refused("c10 record is not an object")

    def test_a_c10_that_never_started_may_not_hold_a_bad_record(self) -> None:
        self.never_started()
        self.c10["c10"] = {}
        self.assert_refused("keys")

    def test_an_unknown_version_is_refused(self) -> None:
        for bad in (1, 2, "3", 3.0, True, None):
            with self.subTest(version=bad):
                self.doc["results_version"] = bad
                self.assert_refused("results_version")

    def test_a_run_without_a_version_is_not_judged_or_changed(self) -> None:
        del self.doc["results_version"]
        for item in self.doc["checks"]:
            del item["c10"]
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        for check in self.recorded_doc()["checks"]:
            self.assertNotIn("c10", check, check["id"])


class RecordRefusalTests(RecordCase):
    def test_a_clean_passing_run_records(self) -> None:
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        self.assertTrue((self.target / "results.json").is_file())

    def test_the_comparators_and_sanity_fields_are_recorded_as_they_are(self) -> None:
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        doc = self.recorded_doc()
        self.assertEqual(doc["comparators"], self.doc["comparators"])
        self.assertEqual(doc["sanity_theorems"], ["S.one"])

    def test_a_run_without_comparators_is_refused(self) -> None:
        del self.doc["comparators"]
        self.assert_refused("comparators")

    def refuse_comparators(self, bad: Any) -> None:
        self.doc["comparators"] = bad
        self.assert_refused("comparators")

    def test_a_non_list_comparators_is_refused(self) -> None:
        self.refuse_comparators("x")

    def test_a_non_object_comparator_is_refused(self) -> None:
        self.refuse_comparators([3])

    def test_a_comparator_without_exports_is_refused(self) -> None:
        self.refuse_comparators([{"name": "B", "theorem_names": []}])

    def test_a_comparator_with_a_non_string_name_is_refused(self) -> None:
        bad = copy.deepcopy(self.doc["comparators"])
        bad[0]["name"] = 1
        self.refuse_comparators(bad)

    def test_a_comparator_with_an_extra_export_key_is_refused(self) -> None:
        bad = copy.deepcopy(self.doc["comparators"])
        bad[0]["challenge_export"]["detail"] = "audited text"
        self.refuse_comparators(bad)

    def test_a_stored_attestation_that_is_not_derived_is_refused(self) -> None:
        bad = copy.deepcopy(self.doc["comparators"])
        bad[0]["challenge_export"]["reference"] = "b" * 64
        self.refuse_attestation(bad)

    def test_an_attestation_without_an_export_is_refused(self) -> None:
        bad = copy.deepcopy(self.doc["comparators"])
        bad[0]["solution_export"]["attestation"] = "match"
        self.refuse_attestation(bad)

    def test_a_missing_reference_must_be_unattested(self) -> None:
        bad = copy.deepcopy(self.doc["comparators"])
        bad[0]["challenge_export"]["reference"] = None
        self.refuse_attestation(bad)

    def refuse_attestation(self, bad: Any) -> None:
        self.doc["comparators"] = bad
        self.assert_refused("attestation")

    def refuse_config(self, field: str, value: Any) -> None:
        bad = copy.deepcopy(self.doc["comparators"])
        bad[0][field] = value
        self.doc["comparators"] = bad
        self.assert_refused("audit.json")

    def test_a_comparator_name_that_differs_from_master_is_refused(self) -> None:
        self.refuse_config("name", "Other")

    def test_theorem_names_that_differ_from_master_are_refused(self) -> None:
        self.refuse_config("theorem_names", ["A.thm", "B.thm"])

    def test_a_reference_that_differs_from_master_is_refused(self) -> None:
        bad = copy.deepcopy(self.doc["comparators"])
        bad[0]["challenge_export"].update(reference="b" * 64, attestation="mismatch")
        self.doc["comparators"] = bad
        self.assert_refused("audit.json")

    def test_a_solution_reference_that_master_lacks_is_refused(self) -> None:
        bad = copy.deepcopy(self.doc["comparators"])
        bad[0]["solution_export"]["reference"] = "c" * 64
        self.doc["comparators"] = bad
        self.assert_refused("audit.json")

    def test_a_dropped_comparator_is_refused(self) -> None:
        self.doc["comparators"] = []
        self.assert_refused("audit.json")

    def test_sanity_theorems_that_differ_from_master_are_refused(self) -> None:
        self.doc["sanity_theorems"] = ["S.two"]
        self.assert_refused("audit.json")

    def test_a_toolchain_that_differs_from_the_reviewed_config_is_refused(self) -> None:
        self.doc["toolchain"] = "leanprover/lean4:v4.36.0"
        self.assert_refused(
            "toolchain 'leanprover/lean4:v4.36.0' differs from "
            "'leanprover/lean4:v4.34.1' in audit.json"
        )

    def test_a_toolchain_off_the_grammar_is_refused(self) -> None:
        # the tools.json lookup refuses it first in `record`; the drift check holds alone
        for bad in ("leanprover/lean4:v4.34.1/../../x", 7, None):
            doc = {**self.doc, "toolchain": bad}
            with self.assertRaisesRegex(
                audit_external.RecordRefused, "is not a leanprover/lean4:vX.Y.Z"
            ):
                audit_external._refuse_config_drift(doc, self.repo)

    def test_malformed_sanity_theorems_are_refused(self) -> None:
        self.doc["sanity_theorems"] = "S.one"
        self.assert_refused("sanity_theorems")

    def test_a_running_run_is_refused(self) -> None:
        self.doc["verdict"] = "running"
        self.assert_refused("running")

    def test_a_partial_run_is_refused(self) -> None:
        self.doc["verdict"] = "partial"
        self.assert_refused("partial")

    def test_a_failed_run_still_records(self) -> None:
        self.doc["verdict"] = "fail"
        rc, err = self.record()
        self.assertEqual(rc, 0, err)

    def test_a_dirty_tree_is_refused(self) -> None:
        self.doc["tree_clean"] = False
        self.assert_refused("tree_clean")

    def test_a_missing_tree_clean_is_refused(self) -> None:
        del self.doc["tree_clean"]
        self.assert_refused("tree_clean")

    def test_each_changed_input_blob_is_refused(self) -> None:
        for rel in RECORD_INPUTS:
            with self.subTest(rel=rel):
                self.doc = self.base_doc()
                self.doc["inputs"][rel] = "0" * 40
                self.assert_refused(rel)
                shutil.rmtree(self.run_dir)

    def test_an_input_that_could_not_be_hashed_is_refused(self) -> None:
        self.doc["inputs"][RECORD_INPUTS[0]] = None
        self.assert_refused(RECORD_INPUTS[0])

    def test_an_input_absent_at_origin_master_is_refused(self) -> None:
        self.doc["inputs"]["audits/nowhere.json"] = "0" * 40
        self.assert_refused("audits/nowhere.json")

    def test_no_inputs_at_all_is_refused(self) -> None:
        self.doc["inputs"] = {}
        self.assert_refused("inputs")

    def test_an_input_that_differs_only_in_the_working_tree_is_judged_by_origin(
        self,
    ) -> None:
        (self.repo / RECORD_INPUTS[0]).write_text("edited locally\n")
        rc, err = self.record()
        self.assertEqual(rc, 0, err)

    def test_an_existing_recorded_run_is_never_overwritten(self) -> None:
        self.target.mkdir(parents=True)
        marker = self.target / "results.json"
        marker.write_text("old\n")
        rc, err = self.record()
        self.assertEqual(rc, 1)
        self.assertIn("exists", err)
        self.assertEqual(marker.read_text(), "old\n")
        self.assertEqual([p.name for p in self.target.iterdir()], ["results.json"])

    def test_a_symlinked_log_is_refused(self) -> None:
        self.stage()
        log = self.run_dir / "logs" / "C3.log"
        log.unlink()
        log.symlink_to(self.home)
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = audit_external.record(self.run_dir, self.repo, self.cache)
        self.assertEqual(rc, 1)
        self.assertIn("C3.log", err.getvalue())
        self.assertFalse(self.target.exists())
        self.assertEqual(list((self.repo / "docs").rglob(".record-*")), [])

    def test_a_run_without_results_json_is_refused(self) -> None:
        self.stage()
        (self.run_dir / "results.json").unlink()
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = audit_external.record(self.run_dir, self.repo, self.cache)
        self.assertEqual(rc, 1)
        self.assertIn("results.json", err.getvalue())

    def test_a_results_json_that_is_not_an_object_is_refused(self) -> None:
        self.stage()
        (self.run_dir / "results.json").write_text("[]")
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = audit_external.record(self.run_dir, self.repo, self.cache)
        self.assertEqual(rc, 1)
        self.assertFalse(self.target.exists())

    def test_a_family_that_is_not_a_family_name_is_refused(self) -> None:
        self.doc["family"] = "../x"
        self.assert_refused("family")

    def test_a_run_directory_that_is_not_a_stamp_is_refused(self) -> None:
        self.stage()
        odd = self.run_dir.parent / "not-a-stamp"
        shutil.copytree(self.run_dir, odd)
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = audit_external.record(odd, self.repo, self.cache)
        self.assertEqual(rc, 1)
        self.assertIn("stamp", err.getvalue())

    def test_a_stripped_git_environment_judges_the_given_repo(self) -> None:
        other = self.tmp / "other"
        other.mkdir()
        run_git(other, "init", "-q")
        env = {"GIT_DIR": str(other / ".git"), "GIT_WORK_TREE": str(other)}
        with mock.patch.dict(os.environ, env):
            rc, err = self.record()
        self.assertEqual(rc, 0, err)

    def test_a_failure_while_copying_leaves_nothing_behind(self) -> None:
        before = tree_files(self.repo)
        self.stage()
        with (
            mock.patch.object(audit_external, "_record_logs", side_effect=OSError("x")),
            self.assertRaises(OSError),
        ):
            audit_external.record(self.run_dir, self.repo, self.cache)
        self.assertEqual(tree_files(self.repo), before)
        self.assertEqual(list((self.repo / "docs").rglob(".record-*")), [])
        self.assertFalse(self.target.exists())

    def test_nothing_outside_the_target_is_written(self) -> None:
        before = tree_files(self.repo)
        run_before = None
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        run_before = tree_files(self.run_dir)
        after = tree_files(self.repo)
        added = sorted(set(after) - set(before))
        prefix = f"docs/audits/{FAMILY_ID}/runs/{STAMP_ID}/"
        self.assertTrue(added)
        self.assertTrue(all(name.startswith(prefix) for name in added), added)
        self.assertEqual({k: v for k, v in after.items() if k in before}, before)
        self.assertIn("results.json", run_before)


class RecordContentTests(RecordCase):
    def test_the_run_is_copied_without_exports_or_dropped_logs(self) -> None:
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        names = sorted(tree_files(self.target))
        self.assertEqual(
            names,
            sorted(
                [
                    "results.json",
                    "exports.sha256",
                    *(
                        f"logs/{c}.log"
                        for c in ("S0", "C1", "C2", "C3", "C4", "C6", "C12", "C13")
                    ),
                ]
            ),
        )
        self.assertFalse([n for n in names if ".ndjson" in n])

    def test_the_dropped_logs_have_a_null_log_field(self) -> None:
        self.record()
        for cid in DROPPED:
            with self.subTest(cid=cid):
                self.assertIsNone(self.recorded_check(cid)["log"])
        for cid in ("S0", "C1", "C3", "C6", "C12", "C13"):
            with self.subTest(cid=cid):
                self.assertEqual(self.recorded_check(cid)["log"], f"logs/{cid}.log")

    def test_c5_to_c11_detail_is_a_fixed_reason_code(self) -> None:
        self.doc["checks"][[c["id"] for c in self.doc["checks"]].index("C10")][
            "status"
        ] = "fail"
        self.record()
        for cid in CODED:
            with self.subTest(cid=cid):
                check = self.recorded_check(cid)
                want = "fail" if cid == "C10" else "pass"
                self.assertEqual(check["detail"], f"{cid}: {want}")
                self.assertNotIn("audited", json.dumps(check))
        self.assertEqual(self.recorded_check("C10")["detail"], "C10: fail")

    def test_error_status_is_coded_as_error(self) -> None:
        for check in self.doc["checks"]:
            if check["id"] == "C7":
                check["status"] = "error"
                check["reason"] = "text the audited code chose"
        self.record()
        self.assertEqual(self.recorded_check("C7")["detail"], "C7: error")
        self.assertEqual(self.recorded_check("C7")["reason"], "C7: error")

    def test_only_s0_and_c1_to_c4_keep_their_detail_and_reason(self) -> None:
        for check in self.doc["checks"]:
            check["reason"] = f"reason of {check['id']}"
        self.record()
        for cid in ("S0", "C1", "C2", "C3", "C4"):
            with self.subTest(cid=cid):
                check = self.recorded_check(cid)
                self.assertEqual(check["detail"], f"detail of {cid} from audited code")
                self.assertEqual(check["reason"], f"reason of {cid}")

    def test_every_other_check_publishes_a_coded_detail_and_reason(self) -> None:
        for cid in ("setup", "prep", "run"):
            self.doc["checks"].append(
                {
                    "id": cid,
                    "name": cid,
                    "status": "error",
                    "seconds": 0.0,
                    "peak_rss_kb": None,
                    "counts": {},
                    "log": "",
                    "detail": f"{self.home}/secret from audited code",
                    "reason": "audited text",
                }
            )
        for check in self.doc["checks"]:
            check["reason"] = check["reason"] or "audited reason"
        self.record()
        for cid in ("setup", "prep", "run", *CODED, "C12", "C13"):
            with self.subTest(cid=cid):
                check = self.recorded_check(cid)
                status = "error" if cid in ("setup", "prep", "run") else "pass"
                self.assertEqual(check["detail"], f"{cid}: {status}")
                self.assertEqual(check["reason"], f"{cid}: {status}")
        self.assertNotIn("secret", self.recorded("results.json"))

    def test_public_detail_is_scrubbed(self) -> None:
        for check in self.doc["checks"]:
            if check["id"] == "C1":
                check["detail"] = f"{self.home}/x"
        self.record()
        self.assertEqual(self.recorded_check("C1")["detail"], "~/x")

    def test_only_a_log_field_naming_its_own_file_is_published(self) -> None:
        for check in self.doc["checks"]:
            if check["id"] == "S0":
                check["log"] = "inline text of the probes"
            if check["id"] == "C1":
                check["log"] = ""
            if check["id"] == "C2":
                check["log"] = "logs/Evil.log"
            if check["id"] == "C4":
                check["log"] = "logs/C3.log"
        self.logs["Evil"] = "stray\n"
        self.stage()
        (self.run_dir / "logs" / "Evil.log").write_text("stray\n")
        shutil.rmtree(self.run_dir / "exports")
        rc = audit_external.record(self.run_dir, self.repo, self.cache)
        self.assertEqual(rc, 0)
        for cid in ("S0", "C1", "C2", "C4"):
            with self.subTest(cid=cid):
                self.assertIsNone(self.recorded_check(cid)["log"])
                self.assertFalse((self.target / "logs" / f"{cid}.log").exists())
        self.assertFalse((self.target / "logs" / "Evil.log").exists())
        self.assertTrue((self.target / "logs" / "C3.log").is_file())
        self.assertTrue((self.target / "logs" / "C12.log").is_file())

    def test_dupskips_come_from_the_c10_counts_and_detail(self) -> None:
        self.logs["C10"] = "dupskip: skipped identical duplicate Zeta.thm\n"
        self.record()
        self.assertEqual(
            self.recorded_doc()["dupskips"], {"count": 3, "sha256": DUPSKIP_SHA}
        )
        for text in tree_files(self.target).values():
            self.assertNotIn(b"Zeta.thm", text)

    def test_the_c10_log_is_not_parsed(self) -> None:
        self.logs["C10"] = "dupskip: skipped identical duplicate A\n" * 9
        self.record()
        self.assertEqual(self.recorded_doc()["dupskips"]["count"], 3)

    def test_a_malformed_c10_detail_or_count_is_refused(self) -> None:
        bad = (
            ("detail", "dupskip_sha256 " + "G" * 64),
            ("detail", "dupskip_sha256 " + "c" * 63),
            ("detail", "dupskip_sha256 " + "c" * 64 + " x"),
            ("detail", ""),
            ("counts", {}),
            ("counts", {"dupskips": -1}),
            ("counts", {"dupskips": True}),
            ("counts", {"dupskips": "3"}),
        )
        for key, value in bad:
            with self.subTest(key=key, value=value):
                self.doc = self.base_doc()
                for check in self.doc["checks"]:
                    if check["id"] == "C10":
                        check[key] = value
                self.assert_refused("C10")
                shutil.rmtree(self.run_dir)

    def test_a_c10_that_did_not_pass_records_no_dupskips(self) -> None:
        for check in self.doc["checks"]:
            if check["id"] == "C10":
                check["status"] = "fail"
                check["detail"] = "audited text"
                check["counts"] = {}
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        self.assertIsNone(self.recorded_doc()["dupskips"])

    def test_a_run_without_a_c10_records_no_dupskips(self) -> None:
        self.doc["checks"] = [c for c in self.doc["checks"] if c["id"] != "C10"]
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        self.assertIsNone(self.recorded_doc()["dupskips"])

    def test_manifest_becomes_a_hash_and_a_line_count(self) -> None:
        self.record()
        data = (self.run_dir / "manifest.txt").read_bytes()
        self.assertEqual(
            self.recorded_doc()["manifest"],
            {"sha256": hashlib.sha256(data).hexdigest(), "lines": 2},
        )
        self.assertFalse((self.target / "manifest.txt").exists())
        for text in tree_files(self.target).values():
            self.assertNotIn(b"Secret.Audited", text)

    def test_a_run_without_a_manifest_records_none(self) -> None:
        # C5 did not pass, so it wrote none
        next(c for c in self.doc["checks"] if c["id"] == "C5")["status"] = "fail"
        self.doc["verdict"] = "fail"
        self.stage()
        (self.run_dir / "manifest.txt").unlink()
        shutil.rmtree(self.run_dir / "exports")
        audit_external.record(self.run_dir, self.repo, self.cache)
        self.assertIsNone(self.recorded_doc()["manifest"])

    def test_export_hashes_are_kept_as_hashes(self) -> None:
        self.record()
        self.assertIn("a" * 64, self.recorded("exports.sha256"))

    def test_the_recording_is_not_the_original(self) -> None:
        self.record()
        raw = json.loads((self.run_dir / "results.json").read_text())
        details = {c["id"]: c["detail"] for c in raw["checks"]}
        self.assertEqual(details["C10"], f"dupskip_sha256 {DUPSKIP_SHA}")


SOURCE_BYTES = b"theorem t : True := trivial\n"
C14_FIELDS = {
    "repo": "https://github.com/o/n",
    "commit": "f" * 40,
    "path": "a/B.lean",
    "committer": "Someone",
    "committed": "2025-08-29",
    "audited_committed": "2026-01-01",
}


class RecordSourcesTests(RecordCase):
    """C14: published unredacted, its sources re-hashed and archived as `.lean.txt` (R10)."""

    def setUp(self) -> None:
        super().setUp()
        config_rel = f"audits/{FAMILY_ID}/audit.json"
        config = json.loads(RECORD_FILES[config_rel])
        config["statement_sources"] = [
            {
                "repo": C14_FIELDS["repo"],
                "commit": C14_FIELDS["commit"],
                "path": C14_FIELDS["path"],
                "sha256": hashlib.sha256(SOURCE_BYTES).hexdigest(),
                "definitions": ["theorem t"],
                "comparator": "Beal",
            }
        ]
        (self.repo / config_rel).write_text(json.dumps(config), "utf-8")
        run_git(self.repo, "add", "--", config_rel)
        run_git(self.repo, "commit", "-q", "-m", "sources")
        run_git(self.repo, "push", "-q", "origin", "master")
        self.doc["inputs"][config_rel] = self.blob(config_rel)
        self.source_bytes = SOURCE_BYTES
        self.write_sources = True
        self.doc["checks"].append(
            {
                "id": "C14",
                "name": "independent statement source",
                "status": "pass",
                "seconds": 1.0,
                "peak_rss_kb": None,
                "counts": {},
                "log": "",
                "detail": "statement text identical to o/n @ ffffffff",
                "reason": "",
                "sources": [dict(C14_FIELDS)],
            }
        )
        for check in self.doc["checks"]:
            check.setdefault("sources", None)
        self.doc["checks"][0]["sources"] = [dict(C14_FIELDS)]

    def stage(self) -> Path:
        run = super().stage()
        if self.write_sources:
            (run / "sources").mkdir(exist_ok=True)
            (run / "sources" / "0.lean").write_bytes(self.source_bytes)
        return run

    def test_the_source_is_archived_as_a_lean_txt_copy(self) -> None:
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        copy_ = self.target / "sources" / "0.lean.txt"
        self.assertEqual(copy_.read_bytes(), SOURCE_BYTES)
        self.assertEqual(sorted(self.target.glob("sources/*")), [copy_])

    def test_c14_detail_and_sources_are_published(self) -> None:
        self.record()
        c14 = self.recorded_check("C14")
        self.assertEqual(c14["detail"], "statement text identical to o/n @ ffffffff")
        self.assertEqual(c14["sources"], [C14_FIELDS])
        self.assertIsNone(c14["log"])

    def test_sources_are_dropped_from_every_other_check(self) -> None:
        self.record()
        for check in self.recorded_doc()["checks"]:
            if check["id"] != "C14":
                with self.subTest(cid=check["id"]):
                    self.assertIsNone(check["sources"])

    def test_a_tampered_source_is_skipped_not_archived(self) -> None:
        # a C14 that failed on R4 (hash mismatch) must still be recordable
        self.source_bytes = b"theorem t : False := sorry\n"
        self.doc["checks"][-1]["status"] = "fail"
        self.doc["checks"][-1]["reason"] = "A/B.lean: sha256 mismatch"
        self.doc["verdict"] = "fail"
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        self.assertFalse((self.target / "sources" / "0.lean.txt").exists())
        self.assertEqual(self.recorded_check("C14")["status"], "fail")

    def test_a_missing_source_refuses_the_record_naming_it(self) -> None:
        before = tree_files(self.repo)
        stage = self.stage()
        (stage / "sources" / "0.lean").unlink()
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = audit_external.record(stage, self.repo, self.cache)
        self.assertEqual(rc, 1)
        self.assertIn("sources/0.lean is not a regular file", err.getvalue())
        self.assertEqual(tree_files(self.repo), before)

    def test_a_failed_run_without_c14_records_without_sources(self) -> None:
        # stopped at S0: no C14 entry and no sources/ directory in the run
        self.write_sources = False
        self.doc["checks"] = [c for c in self.doc["checks"] if c["id"] != "C14"]
        self.doc["verdict"] = "fail"
        self.doc["checks"][0]["status"] = "fail"
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        self.assertFalse((self.target / "sources").exists())

    def test_sources_present_but_no_c14_entry_are_not_archived(self) -> None:
        self.doc["checks"] = [c for c in self.doc["checks"] if c["id"] != "C14"]
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        self.assertFalse((self.target / "sources").exists())

    def test_a_run_without_sources_records_without_a_sources_directory(self) -> None:
        # the run's own config has no statement_sources: C14 passes with none
        self.doc["checks"][-1]["sources"] = []
        config_rel = f"audits/{FAMILY_ID}/audit.json"
        (self.repo / config_rel).write_text(RECORD_FILES[config_rel], "utf-8")
        run_git(self.repo, "add", "--", config_rel)
        run_git(self.repo, "commit", "-q", "-m", "none")
        run_git(self.repo, "push", "-q", "origin", "master")
        self.doc["inputs"][config_rel] = self.blob(config_rel)
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        self.assertFalse((self.target / "sources").exists())


class RecordCapTests(RecordCase):
    CAP = 1 << 20

    def log_after(self, text: str) -> str:
        self.logs["C3"] = text
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        return self.recorded("logs/C3.log")

    def test_a_log_of_exactly_the_cap_is_kept_whole(self) -> None:
        text = "x" * (self.CAP - 1) + "\n"
        self.assertEqual(self.log_after(text), text)

    def test_a_log_one_byte_over_is_cut_by_one_byte(self) -> None:
        text = "a" * (self.CAP + 1)
        out = self.log_after(text)
        self.assertIn("[... 1 bytes cut ...]", out)

    def test_a_large_log_keeps_the_first_and_last_half_mebibyte(self) -> None:
        half = self.CAP // 2
        text = "H" * half + "M" * (3 * self.CAP) + "T" * half
        out = self.log_after(text)
        marker = f"[... {3 * self.CAP} bytes cut ...]"
        self.assertEqual(out, "H" * half + "\n" + marker + "\n" + "T" * half)
        self.assertLess(len(out.encode()), self.CAP + 100)

    def test_an_invalid_utf8_log_is_recorded_as_text(self) -> None:
        self.stage()
        (self.run_dir / "logs" / "C3.log").write_bytes(b"ok \xff\xfe bad\n")
        shutil.rmtree(self.run_dir / "exports")
        rc = audit_external.record(self.run_dir, self.repo, self.cache)
        self.assertEqual(rc, 0)
        self.assertIn("ok", self.recorded("logs/C3.log"))


class RecordScrubTests(RecordCase):
    def test_home_run_dir_and_host_are_replaced_in_logs(self) -> None:
        self.logs["C3"] = (
            f"home {self.home}/x run {self.run_dir}/pristine host {HOSTNAME}\n"
        )
        self.record()
        self.assertEqual(
            self.recorded("logs/C3.log"), "home ~/x run <run>/pristine host <host>\n"
        )

    def test_the_run_dir_wins_over_home_where_it_is_inside_it(self) -> None:
        self.logs["C3"] = f"{self.run_dir}\n"
        self.record()
        self.assertEqual(self.recorded("logs/C3.log"), "<run>\n")

    def test_hostname_only_where_it_stands_alone(self) -> None:
        host = HOSTNAME
        cases = {
            f"at {host}": "at <host>",
            f"({host})": "(<host>)",
            f"{host}.local": "<host>.local",
            f"/tmp/{host}-1000": f"/tmp/{host}-1000",
            f"x{host}": f"x{host}",
            f"{host}x": f"{host}x",
            f"-{host}": f"-{host}",
            f"{host}-1": f"{host}-1",
            f"/{host}": f"/{host}",
            f"_{host}": f"_{host}",
        }
        self.logs["C3"] = "\n".join(cases) + "\n"
        self.record()
        self.assertEqual(
            self.recorded("logs/C3.log").splitlines(), list(cases.values())
        )

    def test_tmp_claude_1000_survives_a_host_named_claude(self) -> None:
        self.logs["C3"] = "/tmp/claude-1000/s/x and claude here\n"
        with mock.patch.object(audit_external, "_hostname", return_value="claude"):
            self.record()
        self.assertEqual(
            self.recorded("logs/C3.log"), "/tmp/claude-1000/s/x and <host> here\n"
        )

    def test_results_json_strings_are_scrubbed_too(self) -> None:
        for check in self.doc["checks"]:
            if check["id"] == "C3":
                check["detail"] = f"{self.home}/a on {HOSTNAME} in {self.run_dir}"
        self.record()
        self.assertEqual(self.recorded_check("C3")["detail"], "~/a on <host> in <run>")

    def test_an_empty_hostname_replaces_nothing(self) -> None:
        self.logs["C3"] = "plain text\n"
        with mock.patch.object(audit_external, "_hostname", return_value=""):
            self.record()
        self.assertEqual(self.recorded("logs/C3.log"), "plain text\n")

    def test_nothing_recorded_names_the_home_or_the_host(self) -> None:
        self.logs["C3"] = f"{self.home} {HOSTNAME}\n"
        self.logs["C12"] = "\n".join(C12_GOOD) + f"\n{self.home} {HOSTNAME}\n"
        self.logs["C10"] = f"{self.home} {HOSTNAME}\n"
        self.record()
        for name, data in tree_files(self.target).items():
            with self.subTest(name=name):
                self.assertNotIn(str(self.home).encode(), data)
                self.assertNotIn(HOSTNAME.encode(), data)
                self.assertNotIn(b".ndjson\n{", data)
        self.assertFalse([n for n in tree_files(self.target) if n.endswith(".ndjson")])
        for cid in DROPPED:
            self.assertFalse((self.target / "logs" / f"{cid}.log").exists())


class RecordC12Tests(RecordCase):
    def test_the_vocabulary_is_kept_and_other_lines_are_counted(self) -> None:
        extra = [
            "Running other kernel on solution",
            "evil kernel accepts the solution",
            "nanoda kernel accepts the solution and then some text",
            " Your solution is okay!",
            "Your solution is okay! ",
            "con-leche: accepted 12x declarations (--verified)",
            "con-ron: accepted -1 declarations (--verified)",
            "Error while interacting with  kernel",
            "== c12cmp0: exit 0 ==",
            "",
        ]
        self.logs["C12"] = "\n".join([*C12_GOOD, *extra]) + "\n"
        self.record()
        out = self.recorded("logs/C12.log").splitlines()
        self.assertEqual(out[: len(C12_GOOD)], C12_GOOD)
        self.assertEqual(out[len(C12_GOOD) :], [f"[{len(extra)} lines withheld]"])

    def test_every_kernel_name_is_accepted_for_each_line_kind(self) -> None:
        kernels = ("Lean paranoid", "con-leche", "con-ron", "nanoda", "Lean default")
        lines = []
        for k in kernels:
            lines += [
                f"Running {k} kernel on solution",
                f"{k} kernel accepts the solution",
                f"{k}: accepted 7 declarations (--verified)",
                f"{k} kernel rejected the solution",
                f"Error while interacting with {k} kernel",
            ]
        self.logs["C12"] = "\n".join(lines) + "\n"
        self.record()
        self.assertEqual(self.recorded("logs/C12.log").splitlines(), lines)

    def test_a_forged_line_with_trailing_text_is_dropped(self) -> None:
        self.logs["C12"] = (
            "nanoda kernel accepts the solution\n"
            "nanoda kernel accepts the solution; secret audited text\n"
            "Your solution is okay!SECRET\n"
        )
        self.record()
        out = self.recorded("logs/C12.log")
        self.assertNotIn("SECRET", out)
        self.assertNotIn("secret", out)
        self.assertEqual(
            out.splitlines(),
            ["nanoda kernel accepts the solution", "[2 lines withheld]"],
        )

    def test_a_log_with_only_vocabulary_has_no_withheld_line(self) -> None:
        self.logs["C12"] = "\n".join(C12_GOOD) + "\n"
        self.record()
        self.assertNotIn("withheld", self.recorded("logs/C12.log"))

    def test_other_logs_are_not_filtered(self) -> None:
        self.logs["C13"] = "anything at all\n"
        self.record()
        self.assertEqual(self.recorded("logs/C13.log"), "anything at all\n")

    def test_unicode_line_separators_cannot_smuggle_text(self) -> None:
        self.logs["C12"] = "Your solution is okay! SECRET\n"
        self.record()
        self.assertNotIn("SECRET", self.recorded("logs/C12.log"))

    def test_the_kernels_entries_of_c12_are_kept(self) -> None:
        for check in self.doc["checks"]:
            if check["id"] == "C12":
                check["kernels"] = [
                    {"comparator": "Beal", "name": "nanoda", "verdict": "accepts"}
                ]
        self.record()
        self.assertEqual(
            self.recorded_check("C12")["kernels"],
            [{"comparator": "Beal", "name": "nanoda", "verdict": "accepts"}],
        )


class RecordRequiredInputTests(RecordCase):
    REQUIRED = (
        "scripts/audit_external.py",
        "scripts/audit_sources.py",
        "scripts/audit_toolchain.py",
        "scripts/audit_mathlib.py",
        "scripts/audit_jobs.py",
        "scripts/ExportCheck.lean",
        f"audits/{FAMILY_ID}/audit.json",
        f"audits/{FAMILY_ID}/Sanity.lean",
        f"audits/{FAMILY_ID}/Beal.targets.txt",
        "audits/tools.json",
        "audits/patches/p.patch",
    )

    def test_dropping_each_required_input_is_refused(self) -> None:
        for rel in self.REQUIRED:
            with self.subTest(rel=rel):
                self.doc = self.base_doc()
                del self.doc["inputs"][rel]
                self.assert_refused(rel)
                shutil.rmtree(self.run_dir)

    def test_an_ordinary_comparators_files_are_not_required(self) -> None:
        config = json.loads(RECORD_FILES[f"audits/{FAMILY_ID}/audit.json"])
        for key in ("config", "challenge"):
            self.assertNotIn(config["comparators"][0][key], self.doc["inputs"])
        rc, err = self.record()
        self.assertEqual(rc, 0, err)

    def test_extra_inputs_beyond_the_required_still_have_to_match(self) -> None:
        self.doc["inputs"]["README.md"] = "0" * 40
        self.assert_refused("README.md")

    def test_a_config_without_sanity_does_not_require_one(self) -> None:
        path = self.repo / f"audits/{FAMILY_ID}/audit.json"
        path.write_text(
            json.dumps(
                {
                    "toolchain": "leanprover/lean4:v4.34.1",
                    "comparators": [
                        {
                            "name": "Beal",
                            "theorem_names": ["A.thm"],
                            "targets": f"audits/{FAMILY_ID}/Beal.targets.txt",
                            "reference_challenge_export_sha256": "a" * 64,
                        }
                    ],
                    "sanity_theorems": ["S.one"],
                }
            )
        )
        run_git(self.repo, "commit", "-qam", "no sanity")
        run_git(self.repo, "push", "-q", "origin", "master")
        self.doc = self.base_doc()
        del self.doc["inputs"][f"audits/{FAMILY_ID}/Sanity.lean"]
        rc, err = self.record()
        self.assertEqual(rc, 0, err)

    def test_a_toolchain_without_pins_is_refused(self) -> None:
        self.doc["toolchain"] = "leanprover/lean4:v9.9.9"
        self.assert_refused("toolchain")

    def test_an_unreadable_origin_config_is_refused(self) -> None:
        path = self.repo / f"audits/{FAMILY_ID}/audit.json"
        path.write_text("{not json")
        run_git(self.repo, "commit", "-qam", "broken")
        run_git(self.repo, "push", "-q", "origin", "master")
        self.doc = self.base_doc()
        self.assert_refused("audit.json")


BEAL_DIR = AUDIT_JSON.parent.name
AUDITS_CONFIG = f"audits/{BEAL_DIR}/T.json"
AUDITS_CHALLENGE = f"audits/{BEAL_DIR}/T.lean"


def audits_comparator(**extra: Any) -> dict[str, Any]:
    """An `audit.json` comparator whose config and challenge this repo holds."""
    doc = json.loads(AUDIT_JSON.read_text(encoding="utf-8"))["comparators"][0]
    doc.update(
        name="T",
        config=AUDITS_CONFIG,
        challenge=AUDITS_CHALLENGE,
        challenge_module="ComparatorChallenges.T",
        challenge_source="audits",
    )
    doc.update(extra)
    return dict(doc)


class ChallengeSourceLoadTests(unittest.TestCase):
    def load(self, *comparators: dict[str, Any], partial: bool = False) -> Any:
        doc = json.loads(AUDIT_JSON.read_text(encoding="utf-8"))
        doc["comparators"] = list(comparators)
        doc.pop("statement_sources", None)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / BEAL_DIR / "audit.json"
            path.parent.mkdir()
            path.write_text(json.dumps(doc), encoding="utf-8")
            return audit_external.load_config(path, partial=partial)

    def test_audits_loads_and_absent_means_repo(self) -> None:
        other = audits_comparator(
            name="U", config="C/U.json", challenge="C/U.lean", challenge_module="C.U"
        )
        del other["challenge_source"]
        cfg = self.load(audits_comparator(), other)
        self.assertEqual(
            [c.challenge_source for c in cfg.comparators], ["audits", "repo"]
        )

    def test_any_other_value_is_refused(self) -> None:
        for value in ("repo", "Audits", "", None, 1, True, ["audits"]):
            for partial in (False, True):
                with (
                    self.subTest(value=value, partial=partial),
                    self.assertRaisesRegex(
                        audit_external.ConfigError, "challenge_source"
                    ),
                ):
                    self.load(
                        audits_comparator(challenge_source=value), partial=partial
                    )

    def test_each_path_must_be_one_file_of_this_family(self) -> None:
        bad = (
            "C/T.json",
            "audits/T.json",
            "audits/other-1/T.json",
            f"audits/{BEAL_DIR}/sub/T.json",
            f"other/{BEAL_DIR}/T.json",
        )
        for key in ("config", "challenge"):
            for rel in bad:
                for partial in (False, True):
                    with (
                        self.subTest(key=key, rel=rel, partial=partial),
                        self.assertRaisesRegex(
                            audit_external.ConfigError, f"{key} .*audits/"
                        ),
                    ):
                        self.load(audits_comparator(**{key: rel}), partial=partial)

    def test_a_bad_path_after_a_repo_comparator_is_refused(self) -> None:
        first = audits_comparator(
            name="U", config="C/U.json", challenge="C/U.lean", challenge_module="C.U"
        )
        del first["challenge_source"]
        with self.assertRaisesRegex(
            audit_external.ConfigError,
            r"comparators\[1\]: config must be one file",
        ):
            self.load(first, audits_comparator(config="C/T.json"))

    def test_without_the_key_a_path_under_audits_loads_as_before(self) -> None:
        doc = audits_comparator(config="audits/other-1/T.json")
        del doc["challenge_source"]
        self.assertEqual(self.load(doc).comparators[0].challenge_source, "repo")


class AuditsChallengeTests(WorkspaceCase):
    def setUp(self) -> None:
        super().setUp()
        self.repo = self.tmp / "repo"
        self.set_repo(AUDITS_CONFIG, json.dumps(good_config()))
        self.set_repo(AUDITS_CHALLENGE, GOOD_CHALLENGE)
        self.src = self.run_dir / "src" / self.cfg.subdir
        self.src.mkdir(parents=True)

    def set_repo(self, rel: str, text: str) -> None:
        path = self.repo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def comparator(self, **extra: Any) -> Any:
        kw: dict[str, Any] = {
            "name": "T",
            "config": AUDITS_CONFIG,
            "challenge": AUDITS_CHALLENGE,
            "challenge_module": "ComparatorChallenges.T",
            "solution_module": "OAI.A",
            "theorem_names": ("A.thm",),
            "challenge_source": "audits",
        }
        for key, rel in (("config", AUDITS_CONFIG), ("challenge", AUDITS_CHALLENGE)):
            digest = hashlib.sha256((self.repo / rel).read_bytes()).hexdigest()
            kw[f"{key}_sha256"] = digest
        kw.update(extra)
        return audit_external.Comparator(**kw)

    def frozen(self, *cmps: Any) -> Any:
        cfg = dataclasses.replace(self.cfg, comparators=cmps)
        return self.ctx(cfg=cfg, repo_root=self.repo)

    def pristine(self, rel: str) -> bytes:
        return (self.run_dir / "pristine" / rel).read_bytes()

    def c1(self, cmp: Any) -> Any:
        ctx = self.frozen(cmp)
        audit_external.copy_challenges(ctx)
        return audit_external.check_c1(ctx)

    def test_copy_writes_the_frozen_bytes_not_the_trees_current_ones(self) -> None:
        ctx = self.frozen(self.comparator())
        self.set_repo(AUDITS_CONFIG, "changed")
        self.set_repo(AUDITS_CHALLENGE, "changed")
        audit_external.copy_challenges(ctx)
        self.assertEqual(
            self.pristine(AUDITS_CONFIG), json.dumps(good_config()).encode()
        )
        self.assertEqual(
            self.pristine("ComparatorChallenges/T.lean"), GOOD_CHALLENGE.encode()
        )
        self.assertEqual(
            ctx.frozen_blobs[AUDITS_CHALLENGE],
            audit_external._git_blob_sha(GOOD_CHALLENGE.encode()),
        )
        self.assertIn(AUDITS_CONFIG, ctx.frozen_blobs)

    def test_a_missing_file_is_a_setup_error_at_freezing(self) -> None:
        ctx = self.frozen(self.comparator())
        (self.repo / AUDITS_CHALLENGE).unlink()
        with self.assertRaises(audit_external.SetupError):
            audit_external.freeze_inputs(ctx)

    def test_copy_without_frozen_bytes_is_refused(self) -> None:
        ctx = self.frozen(self.comparator())
        ctx.challenge_bytes.clear()
        with self.assertRaisesRegex(audit_external.SetupError, "not frozen"):
            audit_external.copy_challenges(ctx)

    def test_one_comparator_of_each_source(self) -> None:
        (self.src / "C").mkdir()
        (self.src / "C" / "U.json").write_bytes(b"audited config")
        (self.src / "C" / "U.lean").write_bytes(b"audited challenge")
        other = audit_external.Comparator(
            name="U", config="C/U.json", challenge="C/U.lean", challenge_module="C.V"
        )
        ctx = self.frozen(self.comparator(), other)
        # `ctx()` suppresses a SetupError: freeze again, where one would show
        audit_external.freeze_inputs(ctx)
        audit_external.copy_challenges(ctx)
        self.assertEqual(self.pristine("C/U.json"), b"audited config")
        self.assertEqual(self.pristine("C/V.lean"), b"audited challenge")
        self.assertEqual(
            self.pristine("ComparatorChallenges/T.lean"), GOOD_CHALLENGE.encode()
        )
        self.assertNotIn("C/U.lean", ctx.frozen_blobs)
        paths = audit_external._input_paths(ctx, "audits/beal-385/audit.json")
        self.assertIn(AUDITS_CONFIG, paths)
        self.assertIn(AUDITS_CHALLENGE, paths)
        self.assertNotIn("C/U.json", paths)
        self.assertNotIn("C/U.lean", paths)

    def test_c1_passes_the_pinned_files(self) -> None:
        result = self.c1(self.comparator())
        self.assertEqual((result.status, result.reason), ("pass", ""))

    def test_c1_refuses_a_wrong_hash(self) -> None:
        for key in ("config", "challenge"):
            with self.subTest(key=key):
                result = self.c1(self.comparator(**{f"{key}_sha256": "0" * 64}))
                self.assertEqual(result.status, "fail")
                self.assertRegex(result.reason, f"T: {key} .*SHA-256")

    def test_c1_refuses_another_solution_module(self) -> None:
        self.set_repo(
            AUDITS_CONFIG, json.dumps({**good_config(), "solution_module": "OAI.B"})
        )
        result = self.c1(self.comparator())
        self.assertEqual(result.status, "fail")
        self.assertIn("solution_module", result.reason)

    def test_c1_refuses_an_import_outside_mathlib(self) -> None:
        self.set_repo(AUDITS_CHALLENGE, "import OAI.A\n" + GOOD_CHALLENGE)
        result = self.c1(self.comparator())
        self.assertEqual(result.status, "fail")
        self.assertIn("imports OAI.A", result.reason)


class RecordAuditsChallengeTests(RecordCase):
    PATHS = (f"audits/{FAMILY_ID}/T.json", f"audits/{FAMILY_ID}/T.lean")

    def setUp(self) -> None:
        super().setUp()
        path = self.repo / f"audits/{FAMILY_ID}/audit.json"
        config = json.loads(path.read_text(encoding="utf-8"))
        config["comparators"][0].update(
            config=self.PATHS[0], challenge=self.PATHS[1], challenge_source="audits"
        )
        path.write_text(json.dumps(config), encoding="utf-8")
        for rel in self.PATHS:
            (self.repo / rel).write_text(f"content of {rel}\n", encoding="utf-8")
        run_git(self.repo, "add", "--", *self.PATHS)
        run_git(self.repo, "commit", "-qam", "audits challenge")
        run_git(self.repo, "push", "-q", "origin", "master")
        self.doc = self.attested()

    def attested(self) -> dict[str, Any]:
        doc = self.base_doc()
        doc["inputs"].update({rel: self.blob(rel) for rel in self.PATHS})
        return doc

    def test_a_record_with_both_paths_is_accepted(self) -> None:
        rc, err = self.record()
        self.assertEqual(rc, 0, err)

    def test_a_record_without_a_path_is_refused(self) -> None:
        for rel in self.PATHS:
            with self.subTest(rel=rel):
                self.doc = self.attested()
                del self.doc["inputs"][rel]
                self.assert_refused(f"required input {rel} is not attested")
                shutil.rmtree(self.run_dir)

    def test_other_bytes_than_origin_master_are_refused(self) -> None:
        for rel in self.PATHS:
            with self.subTest(rel=rel):
                self.doc = self.attested()
                self.doc["inputs"][rel] = "0" * 40
                self.assert_refused(f"input {rel} differs from origin/master")
                shutil.rmtree(self.run_dir)


class C19InputTests(RecordCase):
    """`--record` and the checker: attested, reviewed, its text redacted (R11, R12)."""

    CHECKER = "scripts/ExportCheck.lean"

    def test_a_run_without_the_checker_is_refused(self) -> None:
        del self.doc["inputs"][self.CHECKER]
        self.assert_refused(f"required input {self.CHECKER} is not attested")

    def test_a_checker_other_than_the_reviewed_one_is_refused(self) -> None:
        self.doc["inputs"][self.CHECKER] = "0" * 40
        self.assert_refused(f"input {self.CHECKER} differs")

    def test_a_checker_that_could_not_be_hashed_is_refused(self) -> None:
        self.doc["inputs"][self.CHECKER] = None
        self.assert_refused(f"input {self.CHECKER} differs")

    def test_the_record_publishes_c19_counts_and_not_its_text(self) -> None:
        self.doc["checks"].append(
            {
                "id": "C19",
                "name": "export faithfulness",
                "status": "pass",
                "seconds": 1.0,
                "peak_rss_kb": None,
                "counts": {"Beal_challenge_n": 7, "Beal_challenge_u": 0},
                "log": "logs/C19.log",
                "detail": "Audited.name in the detail",
                "reason": "Audited.name in the reason",
            }
        )
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        found = json.loads(self.recorded("results.json"))["checks"][-1]
        self.assertEqual(
            found["counts"], {"Beal_challenge_n": 7, "Beal_challenge_u": 0}
        )
        self.assertEqual(
            (found["detail"], found["reason"], found["log"]),
            ("C19: pass", "C19: pass", None),
        )
        self.assertFalse((self.target / "logs" / "C19.log").exists())


class RecordFetchTests(RecordCase):
    def advance_origin(self) -> None:
        other = self.tmp / "other"
        run_git(self.tmp, "clone", "-q", str(self.origin), str(other))
        (other / "scripts" / "audit_external.py").write_text("newer script\n")
        run_git(other, "commit", "-qam", "newer")
        run_git(other, "push", "-q", "origin", "master")

    def test_the_run_is_judged_against_a_fresh_origin_master(self) -> None:
        self.advance_origin()
        self.assert_refused("scripts/audit_external.py")

    def test_a_run_of_the_new_blob_records_after_the_fetch(self) -> None:
        self.advance_origin()
        run_git(self.repo, "fetch", "-q", "origin")
        self.doc = self.base_doc()
        run_git(self.repo, "reset", "-q", "--hard", "HEAD~0")
        run_git(self.repo, "update-ref", "refs/remotes/origin/master", "HEAD~0")
        self.doc["inputs"]["scripts/audit_external.py"] = run_git(
            self.tmp / "other", "rev-parse", "HEAD:scripts/audit_external.py"
        )
        rc, err = self.record()
        self.assertEqual(rc, 0, err)

    def test_a_failing_fetch_is_a_refusal(self) -> None:
        shutil.rmtree(self.origin)
        self.assert_refused("fetch")

    def test_the_fetch_asks_for_master_without_tags(self) -> None:
        seen: list[list[str]] = []
        real = audit_external.run

        def spy(argv: list[str], **kw: Any) -> Any:
            seen.append(list(argv))
            return real(argv, **kw)

        with mock.patch.object(audit_external, "run", spy):
            self.record()
        fetches = [a for a in seen if "fetch" in a]
        self.assertEqual(len(fetches), 1)
        self.assertEqual(fetches[0][-4:], ["fetch", "--no-tags", "origin", "master"])


class RecordOwnRunTests(RecordCase):
    def test_a_run_dir_outside_the_cache_is_refused(self) -> None:
        self.stage()
        elsewhere = self.tmp / "elsewhere" / "audit" / "runs" / FAMILY_ID / STAMP_ID
        shutil.copytree(self.run_dir, elsewhere)
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = audit_external.record(elsewhere, self.repo, self.cache)
        self.assertEqual(rc, 1)
        self.assertIn("cache", err.getvalue())
        self.assertFalse(self.target.exists())

    def test_a_family_that_differs_from_the_parent_directory_is_refused(self) -> None:
        self.doc["family"] = "other-fam"
        self.assert_refused("family")

    def test_another_cache_root_can_be_named(self) -> None:
        elsewhere = self.tmp / "cache2"
        self.stage()
        moved = elsewhere / "audit" / "runs" / FAMILY_ID / STAMP_ID
        moved.parent.mkdir(parents=True)
        shutil.copytree(self.run_dir, moved)
        with contextlib.redirect_stdout(io.StringIO()):
            rc = audit_external.record(moved, self.repo, elsewhere)
        self.assertEqual(rc, 0)

    def test_a_symlinked_run_dir_resolves_to_its_real_place(self) -> None:
        self.stage()
        link = self.tmp / "link"
        link.symlink_to(self.run_dir.parent)
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = audit_external.record(link / STAMP_ID, self.repo, self.cache)
        self.assertEqual(rc, 0, err.getvalue())

    def test_cache_root_is_accepted_with_record_on_the_command_line(self) -> None:
        self.stage()
        err = io.StringIO()
        with (
            contextlib.redirect_stderr(err),
            mock.patch.object(audit_external, "REPO_ROOT", self.repo),
        ):
            rc = audit_external.main(
                ["--record", str(self.run_dir), "--cache-root", str(self.cache)]
            )
        self.assertEqual(rc, 0, err.getvalue())

    def test_a_cache_root_that_does_not_hold_the_run_is_refused_on_the_cli(
        self,
    ) -> None:
        self.stage()
        err = io.StringIO()
        with (
            contextlib.redirect_stderr(err),
            mock.patch.object(audit_external, "REPO_ROOT", self.repo),
        ):
            rc = audit_external.main(
                ["--record", str(self.run_dir), "--cache-root", str(self.tmp)]
            )
        self.assertEqual(rc, 1)


class RecordClaimTests(RecordCase):
    def test_modes_are_644_for_files_and_755_for_directories(self) -> None:
        old = os.umask(0o077)
        self.addCleanup(os.umask, old)
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        found = [self.target, *self.target.rglob("*")]
        self.assertGreater(len(found), 3)
        for path in found:
            mode = stat.S_IMODE(path.stat().st_mode)
            with self.subTest(path=path.name):
                self.assertEqual(mode, 0o755 if path.is_dir() else 0o644)

    def test_a_target_that_appears_before_the_claim_is_not_touched(self) -> None:
        self.target.mkdir(parents=True)
        (self.target / "keep").write_text("mine\n")
        with mock.patch.object(
            audit_external, "_record_target", return_value=self.target
        ):
            rc, err = self.record()
        self.assertEqual(rc, 1)
        self.assertIn("exists", err)
        self.assertEqual((self.target / "keep").read_text(), "mine\n")
        self.assertEqual([p.name for p in self.target.iterdir()], ["keep"])

    def test_a_failure_removes_the_claimed_directory(self) -> None:
        with (
            mock.patch.object(audit_external, "_record_logs", side_effect=OSError("x")),
            self.assertRaises(OSError),
        ):
            audit_external.record(self.stage(), self.repo, self.cache)
        self.assertFalse(self.target.exists())

    def test_scrubbing_happens_before_the_cap(self) -> None:
        half = audit_external.RECORD_HALF
        self.logs["C3"] = "x" * (half - 1) + str(self.home) + "/" + "y" * (3 * half)
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        out = self.recorded("logs/C3.log")
        self.assertTrue(out.startswith("x" * (half - 1) + "~\n[... "))
        self.assertNotIn(self.tmp.name, out)


class RecordCliTests(RecordCase):
    def main(self, *argv: str) -> tuple[int, str]:
        err = io.StringIO()
        with (
            contextlib.redirect_stderr(err),
            mock.patch.object(audit_external, "REPO_ROOT", self.repo),
        ):
            rc = audit_external.main(list(argv))
        return rc, err.getvalue()

    def test_record_flag_records_and_exits_zero(self) -> None:
        rc, err = self.main("--record", str(self.stage()))
        self.assertEqual(rc, 0, err)
        self.assertTrue((self.target / "results.json").is_file())

    def test_record_flag_exits_one_on_a_refusal(self) -> None:
        self.doc["verdict"] = "running"
        rc, err = self.main("--record", str(self.stage()))
        self.assertEqual(rc, 1)
        self.assertIn("running", err)

    def test_record_takes_no_other_mode(self) -> None:
        run = str(self.stage())
        for extra in (
            ["--pins"],
            ["--partial"],
            ["--checks", "C1"],
            ["--jobs", "2"],
        ):
            with self.subTest(extra=extra), self.assertRaises(SystemExit) as caught:
                self.main("--record", run, "--family", FAMILY_ID, *extra)
            self.assertEqual(caught.exception.code, 2)

    def test_a_cli_without_any_source_is_still_a_usage_error(self) -> None:
        with (
            contextlib.redirect_stderr(io.StringIO()),
            self.assertRaises(SystemExit) as caught,
        ):
            audit_external.main([])
        self.assertEqual(caught.exception.code, 2)

    def test_an_oserror_while_recording_is_exit_three(self) -> None:
        with mock.patch.object(
            audit_external, "_record_logs", side_effect=OSError("x")
        ):
            rc, _err = self.main("--record", str(self.stage()))
        self.assertEqual(rc, 3)


CHECK_LEAN = """\
def primitiveTargets : M (Array Lean.Name) := do
  -- List from `git grep new_persistent_expr_const src/kernel/`
  return #[
    -- ``Nat.zero,
    ``Nat.add,
    ``Nat.sub,
    ``String.ofList, -- ``Not.Included,
    ``outParam
  ]

def builtinTargets : M (Array Lean.Name) := do
  let mut additional := #[]
  if (← getLegalAxioms).contains ``Quot.sound then
    additional := additional ++ #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
  return additional

def other : M Unit := do
  let x := ``NotATarget
"""


class PinsCase(unittest.TestCase):
    """`pins` over a partial config with `<64 hex>` placeholders and fakes."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        self.repo = self.tmp / "repo"
        (self.repo / "audits" / "fam-1").mkdir(parents=True)
        self.elan = self.tmp / ".elan"
        lake = self.elan / "toolchains" / "leanprover--lean4---v4.36.0" / "src" / "lean"
        check = lake / "lake" / "Lake" / "CLI" / "Check.lean"
        check.parent.mkdir(parents=True)
        check.write_text(CHECK_LEAN, encoding="utf-8")
        self.check_lean = check
        self.calls: list[str] = []
        self.s0_status = "pass"
        self.config = self.partial_config()
        for target, name in (
            (audit_external, "check_s0"),
            (audit_external, "fetch_src"),
        ):
            patch = mock.patch.object(target, name, getattr(self, f"fake_{name}"))
            patch.start()
            self.addCleanup(patch.stop)

    def partial_config(self) -> dict[str, Any]:
        return {
            "family": "fam-1",
            "repo": "https://example.com/r.git",
            "sha": "d" * 40,
            "subdir": "lean",
            "module_prefix": "OAI",
            "closure_roots": ["OAI.A", "OAI.B"],
            "comparators": [
                {
                    "name": "Beal",
                    "config": "C/Beal.json",
                    "config_sha256": PLACEHOLDER,
                    "challenge": "C/Beal.lean",
                    "challenge_sha256": PLACEHOLDER,
                    "theorem_names": ["Beal.main"],
                }
            ],
        }

    def fake_check_s0(self, _ctx: Any) -> Any:
        self.calls.append("s0")
        return check_result("S0", self.s0_status, reason="the sandbox leaks")

    def fake_fetch_src(self, ctx: Any) -> None:
        self.calls.append("fetch")
        root = ctx.run_dir / "src" / "lean"
        (root / "C").mkdir(parents=True)
        (root / "C" / "Beal.json").write_bytes(b'{"a": 1}\n')
        (root / "C" / "Beal.lean").write_bytes(b"theorem x : True := trivial\n")
        (root / "OAI").mkdir()
        (root / "OAI" / "A.lean").write_text("import OAI.B\n")
        (root / "OAI" / "B.lean").write_text("import Mathlib\n")

    def config_path(self) -> Path:
        path = self.tmp / "fam-1" / "audit.json"
        path.parent.mkdir(exist_ok=True)
        path.write_text(json.dumps(self.config), encoding="utf-8")
        return path

    def ctx(self) -> Any:
        path = self.config_path()
        cfg = audit_external.load_config(path, partial=True)
        return audit_external.Ctx(
            cfg=cfg,
            run_dir=self.tmp / "run",
            cache_root=self.tmp / "cache",
            tools={},
            closure={},
            results=[],
            jobs=None,
            timeout_scale=1.0,
            pins=None,
            repo_root=self.repo,
            elan_dir=self.elan,
            scope=False,
        )

    def pins(self) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        ctx = self.ctx()
        ctx.run_dir.mkdir()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = audit_external.pins(ctx)
        return rc, out.getvalue(), err.getvalue()

    def draft(self) -> Path:
        return self.repo / "audits" / "fam-1" / "Beal.targets.txt.draft"


class PinsTests(PinsCase):
    def test_prints_the_closure_size_and_each_hash_of_the_fetched_files(self) -> None:
        rc, out, err = self.pins()
        self.assertEqual(rc, 0, err)
        lines = out.splitlines()
        self.assertEqual(lines[0], "closure: 2")
        cfg = hashlib.sha256(b'{"a": 1}\n').hexdigest()
        challenge = hashlib.sha256(b"theorem x : True := trivial\n").hexdigest()
        self.assertEqual(lines[1], f"Beal config_sha256 {cfg}")
        self.assertEqual(lines[2], f"Beal challenge_sha256 {challenge}")
        self.assertEqual(len(lines), 3)

    def test_runs_s0_first_then_the_fetch_and_nothing_else(self) -> None:
        with (
            mock.patch.object(audit_external, "build_tool") as build,
            mock.patch.object(audit_external, "update_pristine") as update,
            mock.patch.object(audit_external, "make_sol") as sol,
        ):
            rc, _out, err = self.pins()
        self.assertEqual(rc, 0, err)
        self.assertEqual(self.calls, ["s0", "fetch"])
        for mocked in (build, update, sol):
            mocked.assert_not_called()

    def test_a_failing_s0_stops_before_the_fetch_with_exit_three(self) -> None:
        self.s0_status = "fail"
        rc, out, err = self.pins()
        self.assertEqual(rc, 3)
        self.assertEqual(self.calls, ["s0"])
        self.assertEqual(out, "")
        self.assertIn("S0", err)

    def test_an_s0_error_is_exit_three_too(self) -> None:
        self.s0_status = "error"
        self.assertEqual(self.pins()[0], 3)

    def test_a_missing_challenge_file_is_exit_three(self) -> None:
        self.config["comparators"][0]["challenge"] = "C/Missing.lean"
        rc, _out, err = self.pins()
        self.assertEqual(rc, 3)
        self.assertIn("Missing.lean", err)

    def test_a_failing_fetch_is_exit_three(self) -> None:
        def fail(_ctx: Any) -> None:
            raise audit_external.ToolError("git: exited 128")

        with mock.patch.object(audit_external, "fetch_src", fail):
            rc, _out, err = self.pins()
        self.assertEqual(rc, 3)
        self.assertIn("exited 128", err)

    def test_a_closure_that_cannot_be_computed_is_exit_three(self) -> None:
        self.config["closure_roots"] = ["OAI.Missing"]
        rc, _out, _err = self.pins()
        self.assertEqual(rc, 3)

    def seen_toolchain(self) -> str:
        seen: list[str] = []

        def spy(ctx: Any) -> Any:
            path = ctx.sandbox.run_dir / "pristine" / "lean-toolchain"
            seen.append(path.read_text(encoding="utf-8") if path.exists() else "")
            return self.fake_check_s0(ctx)

        with mock.patch.object(audit_external, "check_s0", spy):
            self.assertEqual(self.pins()[0], 0)
        return seen[0]

    def test_a_toolchain_file_exists_before_s0_runs(self) -> None:
        self.assertEqual(self.seen_toolchain(), "leanprover/lean4:v4.36.0\n")

    def test_the_configured_toolchain_is_used_when_there_is_one(self) -> None:
        self.config["toolchain"] = "leanprover/lean4:v4.34.1"
        self.config["mathlib_rev"] = "e" * 40
        self.assertEqual(self.seen_toolchain(), "leanprover/lean4:v4.34.1\n")

    def test_the_run_writes_no_results_json(self) -> None:
        self.pins()
        self.assertFalse((self.tmp / "run" / "results.json").exists())


class PinsAuditsChallengeTests(PinsCase):
    def test_hashes_come_from_this_repo(self) -> None:
        self.config["comparators"][0].update(
            config="audits/fam-1/T.json",
            challenge="audits/fam-1/T.lean",
            challenge_source="audits",
        )
        (self.repo / "audits" / "fam-1" / "T.json").write_bytes(b"ours config")
        (self.repo / "audits" / "fam-1" / "T.lean").write_bytes(b"ours challenge")
        rc, out, err = self.pins()
        self.assertEqual(rc, 0, err)
        config = hashlib.sha256(b"ours config").hexdigest()
        challenge = hashlib.sha256(b"ours challenge").hexdigest()
        self.assertIn(f"Beal config_sha256 {config}", out)
        self.assertIn(f"Beal challenge_sha256 {challenge}", out)


class PinsSourcesTests(PinsCase):
    def with_sources(self) -> None:
        self.config["statement_sources"] = [
            source_entry(repo="https://github.com/o/n", sha256=PLACEHOLDER)
        ]

    def fake_fetch_sources(self, ctx: Any) -> None:
        self.calls.append("fetch_sources")
        (ctx.run_dir / "sources").mkdir()
        (ctx.run_dir / "sources" / "0.lean").write_bytes(b"def x\r\n")

    def test_prints_a_digest_line_per_source_after_the_challenge_lines(self) -> None:
        self.with_sources()
        with mock.patch.object(
            audit_external, "fetch_sources", self.fake_fetch_sources
        ):
            rc, out, err = self.pins()
        self.assertEqual(rc, 0, err)
        lines = out.splitlines()
        digest = hashlib.sha256(b"def x\r\n").hexdigest()
        self.assertEqual(lines[-1], f"source 0 sha256 {digest}")
        self.assertEqual(len(lines), 4)

    def test_fetch_sources_runs_after_fetch_src_and_no_check_runs(self) -> None:
        self.with_sources()
        with (
            mock.patch.object(audit_external, "fetch_sources", self.fake_fetch_sources),
            mock.patch.object(audit_external, "check_c1") as c1,
        ):
            self.pins()
        c1.assert_not_called()
        self.assertEqual(self.calls, ["s0", "fetch", "fetch_sources"])

    def test_a_failing_source_fetch_exits_3(self) -> None:
        self.with_sources()
        fail = mock.Mock(side_effect=audit_external.SetupError("source 0: boom"))
        with mock.patch.object(audit_external, "fetch_sources", fail):
            rc, _out, err = self.pins()
        self.assertEqual(rc, 3)
        self.assertIn("source 0: boom", err)

    def test_no_sources_prints_no_source_line(self) -> None:
        rc, out, _err = self.pins()
        self.assertEqual(rc, 0)
        self.assertNotIn("source ", out)


class PinsDraftTests(PinsCase):
    def names(self) -> list[str]:
        return self.draft().read_text(encoding="utf-8").split()

    def test_a_comparator_without_targets_gets_a_draft(self) -> None:
        rc, _out, err = self.pins()
        self.assertEqual(rc, 0, err)
        names = self.names()
        self.assertEqual(
            names,
            [
                "Quot",
                "Quot.mk",
                "Quot.lift",
                "Quot.ind",
                "Beal.main",
                "propext",
                "Quot.sound",
                "Classical.choice",
                "Nat.add",
                "Nat.sub",
                "String.ofList",
                "outParam",
            ],
        )

    def test_a_name_in_an_if_condition_is_not_a_target(self) -> None:
        self.check_lean.write_text(
            CHECK_LEAN.replace("#[``Quot, ``Quot.mk", "#[``Quot.mk"), encoding="utf-8"
        )
        self.pins()
        self.assertEqual(self.names()[0], "Quot.mk")
        self.assertEqual(self.names().count("Quot.sound"), 1)

    def test_the_draft_for_beal_equals_the_reviewed_targets_on_the_real_lake(
        self,
    ) -> None:
        real = Path.home() / ".elan"
        check = real.joinpath(
            "toolchains",
            "leanprover--lean4---v4.36.0",
            "src",
            "lean",
            "lake",
            "Lake",
            "CLI",
            "Check.lean",
        )
        if not check.is_file():
            self.skipTest("v4.36.0 toolchain source is not installed")
        self.check_lean.write_text(check.read_text(encoding="utf-8"), encoding="utf-8")
        self.config["comparators"][0]["theorem_names"] = [
            "BealConjecture.beal_conjecture"
        ]
        self.assertEqual(self.pins()[0], 0)
        want = (REPO_ROOT / "audits" / "beal-385" / "Beal.targets.txt").read_text()
        self.assertEqual(self.names(), want.split())

    def test_commented_names_and_other_defs_are_not_targets(self) -> None:
        self.pins()
        names = self.names()
        for name in ("Nat.zero", "Not.Included", "NotATarget"):
            self.assertNotIn(name, names)

    def test_the_draft_has_no_duplicates(self) -> None:
        self.pins()
        names = self.names()
        self.assertEqual(len(names), len(set(names)))

    def test_a_comparator_with_targets_gets_no_draft(self) -> None:
        self.config["comparators"][0]["targets"] = "audits/fam-1/Beal.targets.txt"
        self.assertEqual(self.pins()[0], 0)
        self.assertFalse(self.draft().exists())

    def test_check_lean_without_any_name_is_refused(self) -> None:
        self.check_lean.write_text("def primitiveTargets := #[]\n", encoding="utf-8")
        rc, _out, err = self.pins()
        self.assertEqual(rc, 3)
        self.assertIn("Check.lean", err)
        self.assertFalse(self.draft().exists())

    def test_a_missing_check_lean_is_exit_three(self) -> None:
        self.check_lean.unlink()
        self.assertEqual(self.pins()[0], 3)
        self.assertFalse(self.draft().exists())

    def test_the_draft_is_whitespace_separated_names_only(self) -> None:
        self.pins()
        text = self.draft().read_text(encoding="utf-8")
        self.assertTrue(text.endswith("\n"))
        self.assertNotIn("``", text)
        self.assertNotIn(",", text)


class PinsCliTests(PinsCase):
    def main(self, *argv: str) -> tuple[int, str, str]:
        path = self.config_path()
        out, err = io.StringIO(), io.StringIO()
        with (
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(err),
            mock.patch.dict(os.environ, {"HOME": str(self.tmp)}),
            mock.patch.object(audit_external, "REPO_ROOT", self.repo),
        ):
            rc = audit_external.main(
                ["--config", str(path), "--cache-root", str(self.tmp / "cache"), *argv]
            )
        return rc, out.getvalue(), err.getvalue()

    def test_pins_prints_and_exits_zero(self) -> None:
        rc, out, err = self.main("--pins")
        self.assertEqual(rc, 0, err)
        self.assertEqual(out.splitlines()[0], "closure: 2")
        self.assertEqual(self.calls, ["s0", "fetch"])
        self.assertTrue(self.draft().is_file())

    def test_a_bad_config_is_exit_two(self) -> None:
        del self.config["closure_roots"]
        rc, _out, err = self.main("--pins")
        self.assertEqual(rc, 2)
        self.assertEqual(self.calls, [])
        self.assertIn("closure_roots", err)

    def test_a_failing_s0_is_exit_three(self) -> None:
        self.s0_status = "fail"
        self.assertEqual(self.main("--pins")[0], 3)

    def test_pins_takes_no_checks_jobs_or_partial(self) -> None:
        for extra in (["--checks", "C1"], ["--jobs", "2"], ["--partial"]):
            with self.subTest(extra=extra), self.assertRaises(SystemExit) as caught:
                self.main("--pins", *extra)
            self.assertEqual(caught.exception.code, 2)
        self.assertEqual(self.calls, [])

    def test_a_full_config_is_not_needed_for_the_tools_pins(self) -> None:
        self.assertIsNone(self.config.get("toolchain"))
        self.assertEqual(self.main("--pins")[0], 0)


class MakeTargetTests(unittest.TestCase):
    """The audit make targets exist, pass the right flags and refuse missing input."""

    def make(
        self, *args: str, env: dict[str, str] | None = None
    ) -> tuple[int, str, str]:
        done = subprocess.run(
            ["make", "-s", *args],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
            env={**os.environ, **(env or {})},
        )
        return done.returncode, done.stdout, done.stderr

    def test_all_targets_are_phony(self) -> None:
        text = (REPO_ROOT / "Makefile").read_text(encoding="utf-8")
        phony = next(line for line in text.splitlines() if line.startswith(".PHONY"))
        for target in (
            "audit",
            "audit-pins",
            "audit-record",
            "audit-site",
            "audit-prune",
            "audit-toolchain",
        ):
            self.assertIn(f" {target}", phony + " ")

    def test_audit_toolchain_requires_a_well_formed_toolchain(self) -> None:
        for args in (
            (),
            ("TOOLCHAIN=",),
            ("TOOLCHAIN=leanprover/lean4:4.34.1",),
            ("TOOLCHAIN=leanprover/lean4:v4.34",),
            ("TOOLCHAIN=leanprover/lean4:v4.34.1; echo INJECTED",),
            ("TOOLCHAIN=other/lean4:v4.34.1",),
        ):
            with self.subTest(args=args):
                rc, out, err, argv = self.stubbed("audit-toolchain", *args)
                self.assertEqual(rc, 2)
                self.assertIn("TOOLCHAIN", err)
                self.assertNotIn("INJECTED", out)
                self.assertEqual(argv, [])

    def test_audit_toolchain_runs_the_cli_with_the_toolchain_in_an_env_variable(
        self,
    ) -> None:
        toolchain_name = "leanprover/lean4:v4.34.1"
        rc, _, _, argv = self.stubbed("audit-toolchain", f"TOOLCHAIN={toolchain_name}")
        self.assertEqual(rc, 0)
        self.assertEqual(
            argv,
            ["scripts/audit_toolchain_cli.py", "build", "--toolchain", toolchain_name],
        )
        rc, out, _ = self.make("-n", "audit-toolchain", f"TOOLCHAIN={toolchain_name}")
        self.assertEqual(rc, 0)
        self.assertIn("scripts/audit_toolchain_cli.py", out)
        self.assertNotIn(toolchain_name, out)

    TC = "leanprover/lean4:v4.34.1"
    CLI_ARGV = ("scripts/audit_toolchain_cli.py", "build", "--toolchain", TC)

    def test_audit_toolchain_passes_build_jobs_as_jobs(self) -> None:
        rc, _, _, argv = self.stubbed(
            "audit-toolchain", f"TOOLCHAIN={self.TC}", "BUILD_JOBS=3"
        )
        self.assertEqual(rc, 0)
        self.assertEqual(argv, [*self.CLI_ARGV, "--jobs", "3"])

    def test_audit_toolchain_without_build_jobs_passes_no_jobs(self) -> None:
        rc, _, _, argv = self.stubbed("audit-toolchain", f"TOOLCHAIN={self.TC}")
        self.assertEqual(rc, 0)
        self.assertEqual(argv, list(self.CLI_ARGV))

    def test_audit_toolchain_with_an_empty_build_jobs_passes_no_jobs(self) -> None:
        rc, _, _, argv = self.stubbed(
            "audit-toolchain", f"TOOLCHAIN={self.TC}", "BUILD_JOBS="
        )
        self.assertEqual(rc, 0)
        self.assertEqual(argv, list(self.CLI_ARGV))

    def test_audit_toolchain_ignores_jobs(self) -> None:
        rc, _, _, argv = self.stubbed(
            "audit-toolchain", f"TOOLCHAIN={self.TC}", "JOBS=9"
        )
        self.assertEqual(rc, 0)
        self.assertEqual(argv, list(self.CLI_ARGV))

    def test_audit_toolchain_refuses_a_bad_build_jobs(self) -> None:
        for bad in ("0", "abc", "01", "-1"):
            with self.subTest(bad=bad):
                rc, _, err, argv = self.stubbed(
                    "audit-toolchain", f"TOOLCHAIN={self.TC}", f"BUILD_JOBS={bad}"
                )
                self.assertEqual(rc, 2)
                self.assertIn(
                    "make audit-toolchain: BUILD_JOBS must be a positive integer", err
                )
                self.assertEqual(argv, [])

    def test_audit_external_reaches_only_the_allowed_toolchain_names(self) -> None:
        """R9: the audit run uses the pins' constants and helpers, never the build."""
        tree = ast.parse(SCRIPT.read_text(encoding="utf-8"))
        used: set[str] = set()
        qualified: set[int] = set()
        for node in ast.walk(tree):
            if (
                isinstance(node, ast.Attribute)
                and isinstance(node.value, ast.Name)
                and node.value.id == "audit_toolchain"
            ):
                used.add(node.attr)
                qualified.add(id(node.value))
            elif isinstance(node, ast.ImportFrom) and node.module == "audit_toolchain":
                used.update(alias.name for alias in node.names)
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name == "audit_toolchain":
                        self.assertIsNone(alias.asname, "no aliased import")
        # getattr(audit_toolchain, ...), `x = audit_toolchain` and passing the module
        # on would all hide a use from the attribute scan above.
        bare = [
            node.lineno
            for node in ast.walk(tree)
            if isinstance(node, ast.Name)
            and node.id == "audit_toolchain"
            and id(node) not in qualified
        ]
        self.assertEqual(bare, [])
        # R10's attestation reads the pins, re-hashes the installed trees and compares their provenance (R7); it never
        # reaches the build (preflight, clone_all, the docker argv builders, install).
        allowed = {
            "GLIBC",
            "HEX40",
            "HEX64",
            "HTTPS_URL",
            "ToolchainError",
            "elan_name",
            "expected_commits",
            "file_sha256",
            "load_source_pins",
            "provenance_problem",
            "read_json_object",
            "tree_dir",
            "verify",
        }
        self.assertLessEqual(used, allowed)
        self.assertTrue({"elan_name", "file_sha256"} <= used)

    def test_docker_is_never_part_of_make_audit(self) -> None:
        """R9: neither the audit tool nor its make recipes reach the source build."""
        # The sandbox probes name `/run/docker.sock`; what R9 bars is a docker command.
        commands = [
            node.value
            for node in ast.walk(ast.parse(SCRIPT.read_text(encoding="utf-8")))
            if isinstance(node, ast.Constant)
            and isinstance(node.value, str)
            and re.match(r"docker(\s|$)", node.value)
        ]
        self.assertEqual(commands, [])
        text = (REPO_ROOT / "Makefile").read_text(encoding="utf-8")
        for target in ("audit", "audit-pins"):
            recipe = re.search(rf"^{target}:\n((?:\t.*\n?)+)", text, re.MULTILINE)
            self.assertIsNotNone(recipe, target)
            with self.subTest(target=target):
                self.assertNotIn("audit_toolchain", (recipe.group(1) if recipe else ""))
        rc, out, _ = self.make("-n", "audit", "FAMILY=beal-385")
        self.assertEqual(rc, 0)
        self.assertNotIn("audit_toolchain", out)
        self.assertNotRegex(out, r"(?i)\bdocker\b")

    def stubbed(
        self, *args: str, env: dict[str, str] | None = None
    ) -> tuple[int, str, str, list[str]]:
        """Run make with a `python3` stub first on PATH that records its argv."""
        with tempfile.TemporaryDirectory() as tmp:
            record = Path(tmp) / "argv"
            stub = Path(tmp) / "bin" / "python3"
            stub.parent.mkdir()
            stub.write_text(
                f'#!/bin/bash\nprintf \'%s\\n\' "$@" > "{record}"\n',
                encoding="utf-8",
            )
            stub.chmod(0o755)
            path = f"{stub.parent}{os.pathsep}{os.environ['PATH']}"
            rc, out, err = self.make(*args, env={**(env or {}), "PATH": path})
            argv = (
                record.read_text(encoding="utf-8").splitlines()
                if record.exists()
                else []
            )
        return rc, out, err, argv

    def test_audit_passes_family_only_by_default(self) -> None:
        rc, _, _, argv = self.stubbed("audit", "FAMILY=beal-385")
        self.assertEqual(rc, 0)
        self.assertEqual(argv, ["scripts/audit_external.py", "--family", "beal-385"])

    def test_audit_passes_checks_and_jobs_when_set(self) -> None:
        rc, _, _, argv = self.stubbed(
            "audit", "FAMILY=beal-385", "CHECKS=C4,C10", "JOBS=2"
        )
        self.assertEqual(rc, 0)
        self.assertEqual(
            argv,
            [
                "scripts/audit_external.py",
                "--family",
                "beal-385",
                "--checks",
                "C4,C10",
                "--jobs",
                "2",
            ],
        )

    def test_audit_passes_away_when_set(self) -> None:
        away = "C9,C15,OAI.NumberTheory.BSD.RADCOM.ST.Frob,A_1.b2"
        rc, _, err, argv = self.stubbed("audit", "FAMILY=beal-385", f"AWAY={away}")
        self.assertEqual(rc, 0, err)
        self.assertEqual(
            argv,
            ["scripts/audit_external.py", "--family", "beal-385", "--away", away],
        )

    def test_a_hostile_away_is_refused(self) -> None:
        for value in ("C9;id", "C9 C15", "A'", "$$(id)", "a-b"):
            with self.subTest(value=value):
                rc, _, err, argv = self.stubbed(
                    "audit", "FAMILY=beal-385", f"AWAY={value}"
                )
                self.assertNotEqual(rc, 0)
                self.assertIn("AWAY", err)
                self.assertEqual(argv, [])

    def test_audit_recipe_text_never_holds_a_value(self) -> None:
        rc, out, _ = self.make("-n", "audit", "FAMILY=zq-fam-9", "CHECKS=CQ7", "JOBS=2")
        self.assertEqual(rc, 0)
        for value in ("zq-fam-9", "CQ7"):
            self.assertNotIn(value, out)

    def test_hostile_values_are_refused_and_never_run(self) -> None:
        hostile = (
            ("JOBS", "2; echo INJECTED", "FAMILY=beal-385"),
            ("FAMILY", "x'; echo INJ2; '", None),
            ("FAMILY", "Upper", None),
            ("FAMILY", "-lead", None),
            ("CHECKS", "C1;id", "FAMILY=beal-385"),
            ("CHECKS", "c1", "FAMILY=beal-385"),
            ("JOBS", "0", "FAMILY=beal-385"),
        )
        for name, value, family in hostile:
            for mode in ([],):
                with self.subTest(name=name, value=value, mode=mode):
                    args = [*mode, "audit", f"{name}={value}"]
                    if family:
                        args.append(family)
                    rc, out, err, argv = self.stubbed(*args)
                    self.assertNotEqual(rc, 0)
                    self.assertIn(name, err)
                    self.assertNotIn("INJECTED", out)
                    self.assertNotIn("INJ2", out)
                    self.assertEqual(argv, [])

    def test_hostile_values_never_execute(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            marker = Path(tmp) / "pwned"
            for name, value, family in (
                ("JOBS", f"2; touch {marker}", "FAMILY=beal-385"),
                ("FAMILY", f"x'; touch {marker}; '", ""),
                ("CHECKS", f"C1;touch {marker}", "FAMILY=beal-385"),
            ):
                args = ["audit", f"{name}={value}"] + ([family] if family else [])
                rc, _, err, _ = self.stubbed(*args)
                self.assertNotEqual(rc, 0)
                self.assertIn(name, err)
            self.assertFalse(marker.exists())

    def test_run_with_a_quote_or_newline_is_refused(self) -> None:
        for value in ("/r'x", "/r\nx"):
            with self.subTest(value=value):
                rc, _, err, argv = self.stubbed("audit-record", f"RUN={value}")
                self.assertNotEqual(rc, 0)
                self.assertIn("RUN", err)
                self.assertEqual(argv, [])

    def test_audit_pins_passes_pins_and_family(self) -> None:
        rc, _, _, argv = self.stubbed("audit-pins", "FAMILY=beal-385")
        self.assertEqual(rc, 0)
        self.assertEqual(
            argv, ["scripts/audit_external.py", "--pins", "--family", "beal-385"]
        )

    def test_audit_record_passes_run(self) -> None:
        rc, _, _, argv = self.stubbed("audit-record", "RUN=/some/run dir")
        self.assertEqual(rc, 0)
        self.assertEqual(
            argv, ["scripts/audit_external.py", "--record", "/some/run dir"]
        )

    def test_audit_site_publishes(self) -> None:
        rc, out, _ = self.make("-n", "audit-site")
        self.assertEqual(rc, 0)
        self.assertIn("scripts/render_audit_site.py publish", out)

    def test_missing_family_or_run_is_refused(self) -> None:
        for target, name in (
            ("audit", "FAMILY"),
            ("audit-pins", "FAMILY"),
            ("audit-record", "RUN"),
        ):
            with self.subTest(target=target):
                rc, out, err = self.make(target)
                self.assertEqual(rc, 2)  # make's status for a failed recipe
                self.assertEqual(out, "")
                self.assertIn(f"{name}=", err)

    def test_prune_keeps_newest_three_per_family(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            runs = Path(tmp) / "audit" / "runs"
            stamps = [f"2026121{day}T000000Z" for day in range(1, 6)]
            for family in ("a-1", "b-2"):
                for stamp in stamps:
                    (runs / family / stamp).mkdir(parents=True)
            rc, out, err = self.make("audit-prune", env={"AUDIT_CACHE": tmp})
            kept = {
                family: sorted(p.name for p in (runs / family).iterdir())
                for family in ("a-1", "b-2")
            }
        self.assertEqual((rc, err), (0, ""))
        for names in kept.values():
            self.assertEqual(names, stamps[2:])
        self.assertIn(str(runs / "a-1" / stamps[0]), out)
        self.assertNotIn(stamps[4], out)

    def test_prune_without_a_cache_is_a_no_op(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            rc, _, err = self.make("audit-prune", env={"AUDIT_CACHE": tmp})
        self.assertEqual((rc, err), (0, ""))


class WorktreeBuildDirTests(SolCase):
    """The fake lake must never write into the worktree's real `.lake/build`."""

    def listing(self) -> list[str]:
        root = REPO_ROOT / ".lake" / "build"
        return sorted(str(p) for p in root.rglob("*")) if root.is_dir() else []

    def test_c5_leaves_the_worktree_build_dir_alone(self) -> None:
        before = self.listing()
        self.assertEqual(audit_external.check_c5(self.ctx()).status, "pass")
        self.assertEqual(self.listing(), before)

    def test_the_fake_lake_refuses_a_cwd_outside_the_run_dir(self) -> None:
        before = self.listing()
        done = subprocess.run(
            ["lake", "-f", "lakefile.toml", "build"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(done.returncode, 98, done.stderr)
        self.assertEqual(self.listing(), before)


class RootModuleProjectTests(WorkspaceCase):
    """A project whose module prefix is itself a module (R8): `X`, challenge `XChallenge`."""

    SRC = "challenge/XChallenge.lean"
    CHALLENGE = "import Mathlib\n\ntheorem X.thm : True := sorry\n"

    def setUp(self) -> None:
        super().setUp()
        self.root_cmp = audit_external.Comparator(
            name="X",
            config="comparator.json",
            challenge=self.SRC,
            challenge_module="XChallenge",
            solution_module="X",
            theorem_names=("X.thm",),
            config_sha256=None,
            challenge_sha256=None,
        )
        self.cfg = dataclasses.replace(
            self.cfg,
            module_prefix="X",
            closure_roots=("X",),
            comparators=(self.root_cmp,),
        )
        self.src = self.run_dir / "src" / "lean"
        (self.src / "challenge").mkdir(parents=True)
        (self.src / self.SRC).write_text(self.CHALLENGE, encoding="utf-8")
        (self.src / "comparator.json").write_text("{}", encoding="utf-8")

    def test_the_mapping_is_the_module_path(self) -> None:
        self.assertEqual(
            audit_external._pristine_challenge_rel(self.root_cmp), "XChallenge.lean"
        )
        dotted = dataclasses.replace(self.root_cmp, challenge_module="A.B.C")
        self.assertEqual(audit_external._pristine_challenge_rel(dotted), "A/B/C.lean")

    def test_the_mapping_needs_a_challenge_module(self) -> None:
        bare = dataclasses.replace(self.root_cmp, challenge_module=None)
        with self.assertRaisesRegex(audit_external.SetupError, "challenge_module"):
            audit_external._pristine_challenge_rel(bare)

    def test_copy_writes_the_challenge_at_its_module_path(self) -> None:
        audit_external.copy_challenges(self.ctx())
        pristine = self.run_dir / "pristine"
        self.assertEqual(
            (pristine / "XChallenge.lean").read_text(encoding="utf-8"), self.CHALLENGE
        )
        self.assertFalse((pristine / "challenge").exists())
        self.assertEqual((pristine / "comparator.json").read_bytes(), b"{}")

    def test_pristine_lakefile_roots_are_the_challenge_modules(self) -> None:
        audit_external.write_pristine(self.ctx())
        doc = tomllib.loads((self.run_dir / "pristine" / "lakefile.toml").read_text())
        self.assertEqual(
            doc["lean_lib"], [{"name": "ComparatorChallenges", "roots": ["XChallenge"]}]
        )

    def test_solution_glob_covers_the_root_module(self) -> None:
        (self.run_dir / "pristine").mkdir()
        (self.run_dir / "pristine" / "lake-manifest.json").write_bytes(b"{}\n")
        (self.src / "X.lean").write_text("import Init\n", encoding="utf-8")
        ctx = self.ctx(closure={"X": None})
        audit_external.make_sol(ctx)
        doc = tomllib.loads((self.run_dir / "sol" / "lakefile.toml").read_text())
        self.assertEqual(doc["lean_lib"][0]["globs"], ["X.*"])

    def test_warning_is_attributed_by_module_path_not_source_path(self) -> None:
        text = f"XChallenge.lean:5:8: warning: {SORRY}\n"
        counts = audit_external._warning_counts((self.root_cmp,), text)
        self.assertEqual(counts, {"X": 1})

    def test_c1_reads_the_pinned_bytes_from_the_mapped_path(self) -> None:
        audit_external.copy_challenges(self.ctx())
        pristine = self.run_dir / "pristine"
        cmp = dataclasses.replace(
            self.root_cmp,
            config_sha256=hashlib.sha256(b"{}").hexdigest(),
            challenge_sha256=hashlib.sha256(self.CHALLENGE.encode()).hexdigest(),
        )
        (pristine / "comparator.json").write_text(
            json.dumps(
                {
                    **good_config(),
                    "challenge_module": "XChallenge",
                    "solution_module": "X",
                    "theorem_names": ["X.thm"],
                }
            ),
            encoding="utf-8",
        )
        cmp = dataclasses.replace(
            cmp,
            config_sha256=hashlib.sha256(
                (pristine / "comparator.json").read_bytes()
            ).hexdigest(),
        )
        cfg = dataclasses.replace(self.cfg, comparators=(cmp,))
        result = audit_external.check_c1(self.ctx(cfg=cfg))
        self.assertEqual((result.status, result.reason), ("pass", ""))

    def test_coverage_reads_the_challenge_from_the_mapped_path(self) -> None:
        header = "theorem X.thm : True :="
        source = audit_external.audit_sources.StatementSource(
            repo="https://github.com/o/n",
            commit="a" * 40,
            path="X.lean",
            sha256="b" * 64,
            definitions=(header,),
            comparator="X",
        )
        text = f"import Mathlib\n\n{header} sorry\n\ntheorem stray : True := sorry\n"
        pristine = self.run_dir / "pristine"
        pristine.mkdir()
        (pristine / "XChallenge.lean").write_text(text, encoding="utf-8")
        cmp = dataclasses.replace(
            self.root_cmp, challenge_sha256=hashlib.sha256(text.encode()).hexdigest()
        )
        cfg = dataclasses.replace(
            self.cfg, comparators=(cmp,), statement_sources=(source,)
        )
        failures = audit_external._coverage_failures(self.ctx(cfg=cfg))
        self.assertEqual(list(failures), [0])
        self.assertIn("not part of a compared block", failures[0])

    def test_warning_ownership_is_exact_in_either_order(self) -> None:
        short = dataclasses.replace(
            self.root_cmp, name="B", challenge_module="B", challenge="B.lean"
        )
        deep = dataclasses.replace(
            self.root_cmp, name="XB", challenge_module="X.B", challenge="X/B.lean"
        )
        text = (
            f"B.lean:5:8: warning: {SORRY}\n"
            f"./X/B.lean:5:8: warning: {SORRY}\n"
            f"/w/pristine/X/B.lean:5:8: warning: {SORRY}\n"
        )
        for order in ((short, deep), (deep, short)):
            with self.subTest(order=[c.name for c in order]):
                counts = audit_external._warning_counts(order, text)
                self.assertEqual(counts, {"B": 1, "XB": 2})

    ADVISORY = (
        "warning: XChallenge.lean: imports `{module}` from package `{package}`, "
        "which is designed for use with the module system; consider adding "
        "`module` to the start of this file\n"
    )

    def advisories(self, *modules: str, package: str = "mathlib") -> str:
        return "".join(self.ADVISORY.format(module=m, package=package) for m in modules)

    def counted(self, text: str) -> tuple[dict[str, int], dict[str, int]]:
        advisory: dict[str, int] = {}
        counts = audit_external._warning_counts(
            (self.root_cmp,), text, advisory=advisory
        )
        return counts, advisory

    def test_module_system_warnings_are_accepted_and_counted(self) -> None:
        text = (
            self.advisories(
                "Mathlib.Data.Nat.Prime.Infinite",
                "Mathlib.Data.Nat.PrimeFin",
                "Mathlib.Data.Set.Finite.Basic",
            )
            + f"XChallenge.lean:6:8: warning: {SORRY}\n"
        )
        counts, advisory = self.counted(text)
        self.assertEqual((counts, advisory), ({"X": 1}, {"X": 3}))

    def test_replayed_module_system_warnings_count_once_per_module(self) -> None:
        block = self.advisories(
            "Mathlib.Data.Nat.Prime.Infinite",
            "Mathlib.Data.Nat.PrimeFin",
            "Mathlib.Data.Set.Finite.Basic",
        )
        text = (
            "⚠ [1/2] Built XChallenge (1.5s)\n"
            + block
            + f"XChallenge.lean:6:8: warning: {SORRY}\n"
            + "⚠ [2/2] Ran XChallenge:irArts\n"
            + block
        )
        counts, advisory = self.counted(text)
        self.assertEqual((counts, advisory), ({"X": 1}, {"X": 3}))

    def test_same_module_under_two_packages_counts_twice(self) -> None:
        text = self.advisories("Mathlib.Data.Nat.PrimeFin") + self.advisories(
            "Mathlib.Data.Nat.PrimeFin", package="other"
        )
        counts, advisory = self.counted(text)
        self.assertEqual((counts, advisory), ({"X": 0}, {"X": 2}))

    def test_module_system_warning_is_refused_without_the_advisory_sink(self) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, "module system"):
            audit_external._warning_counts(
                (self.root_cmp,), self.advisories("Mathlib.Data.Nat.PrimeFin")
            )

    def test_module_system_warning_on_another_file_is_refused(self) -> None:
        text = self.advisories("Mathlib.Data.Nat.PrimeFin").replace(
            "XChallenge.lean", "Other.lean"
        )
        with self.assertRaisesRegex(audit_external.SetupError, "Other.lean"):
            self.counted(text)

    def test_module_system_warning_near_misses_are_refused(self) -> None:
        good = self.advisories("Mathlib.Data.Nat.PrimeFin")
        for label, text in {
            "trailing text": good.rstrip("\n") + " now\n",
            "trailing space": good.rstrip("\n") + " \n",
            "other advice": good.replace("consider adding", "consider removing"),
            "empty module": good.replace("`Mathlib.Data.Nat.PrimeFin`", "``"),
            "undotted gap": good.replace("Mathlib.Data", "Mathlib..Data"),
            "module with space": good.replace("Nat.PrimeFin", "Nat PrimeFin"),
            "empty package": good.replace("`mathlib`", "``"),
            "package with space": good.replace("`mathlib`", "`math lib`"),
            "package with backtick": good.replace("`mathlib`", "`ma`th`"),
            "text riding in the package": good.replace("`mathlib`", "`x`, evil `y`"),
        }.items():
            with (
                self.subTest(label=label),
                self.assertRaises(audit_external.SetupError),
            ):
                self.counted(text)

    def test_unrelated_warning_is_still_refused_with_the_sink(self) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, "unused variable"):
            self.counted("XChallenge.lean:9:0: warning: unused variable\n")

    def test_module_system_toolchain_starts_at_v4_36_0(self) -> None:
        for toolchain, expected in {
            "leanprover/lean4:v4.34.1": False,
            "leanprover/lean4:v4.35.0": False,
            "leanprover/lean4:v4.36.0": True,
            "leanprover/lean4:v4.37.2": True,
            "leanprover/lean4:v5.0.0": True,
        }.items():
            with self.subTest(toolchain=toolchain):
                self.assertIs(
                    audit_external._module_system_toolchain(toolchain), expected
                )
        with self.assertRaises(audit_external.ConfigError):
            audit_external._module_system_toolchain("leanprover/lean4:v4.36.0-rc1")

    def test_judge_entries_read_the_mapped_pristine_path(self) -> None:
        source = audit_external.audit_sources.StatementSource(
            repo="https://github.com/o/n",
            commit="a" * 40,
            path="X.lean",
            sha256="b" * 64,
            definitions=("theorem X.thm",),
            comparator="X",
        )
        cmp = dataclasses.replace(self.root_cmp, challenge_sha256="c" * 64)
        cfg = dataclasses.replace(
            self.cfg, comparators=(cmp,), statement_sources=(source,)
        )
        self.assertFalse((self.run_dir / "pristine" / self.SRC).exists())
        with mock.patch.object(
            audit_external.audit_sources, "judge_source", return_value="verdict"
        ) as judge:
            audit_external._judge_entries(self.ctx(cfg=cfg))
        challenge = judge.call_args.args[2]
        self.assertEqual(challenge.path, self.run_dir / "pristine" / "XChallenge.lean")

    def make_sol_lakefile(
        self, closure: dict[str, Any] | None = None, **changes: Any
    ) -> dict[str, Any]:
        (self.run_dir / "pristine").mkdir()
        (self.run_dir / "pristine" / "lake-manifest.json").write_bytes(b"{}\n")
        cfg = dataclasses.replace(self.cfg, **changes)
        extra = {} if closure is None else {"closure": closure}
        audit_external.make_sol(self.ctx(cfg=cfg, **extra))
        return tomllib.loads((self.run_dir / "sol" / "lakefile.toml").read_text())

    def test_closure_root_alone_equal_to_the_prefix_covers_the_root(self) -> None:
        (self.src / "X.lean").write_text("import Init\n", encoding="utf-8")
        other = dataclasses.replace(self.root_cmp, solution_module="X.A")
        doc = self.make_sol_lakefile(comparators=(other,))
        self.assertEqual(doc["lean_lib"][0]["globs"], ["X.*"])

    def test_library_options_reach_the_sol_lakefile(self) -> None:
        options = (("X.A", (("autoImplicit", True),)),)
        closure = dict.fromkeys(["X.A", "X.B"])
        (self.src / "X").mkdir()
        for name in ("A", "B"):
            (self.src / "X" / f"{name}.lean").write_text("", encoding="utf-8")
        roots = ("X.B",)
        doc = self.make_sol_lakefile(
            closure, library_options=options, closure_roots=roots
        )
        globs = [lib["globs"] for lib in doc["lean_lib"]]
        self.assertEqual(globs, [["X.B"], ["X.A.*"]])

    def test_solution_module_alone_equal_to_the_prefix_covers_the_root(self) -> None:
        (self.src / "X.lean").write_text("import Init\n", encoding="utf-8")
        doc = self.make_sol_lakefile(closure_roots=("X.A",))
        self.assertEqual(doc["lean_lib"][0]["globs"], ["X.*"])


ROOT_SRC = "challenge/XChallenge.lean"


class LeanCrashCallerTests(unittest.TestCase):
    OUT = "error: Lean exited with code 137\n"

    def test_the_comparator_builds_so_a_crash_there_is_no_verdict(self) -> None:
        cmp = mock.Mock()
        cmp.name = "beal"
        proc = audit_external.Proc(1, self.OUT, "Child exited", None, False, None)
        with self.assertRaisesRegex(audit_external.ToolError, "exit code 137"):
            audit_external._require_comparator_zero(cmp, proc)

    def test_a_run_that_exited_zero_is_not_judged_by_its_text(self) -> None:
        proc = audit_external.Proc(0, self.OUT, "", None, False, None)
        self.assertIsNone(audit_external.lake_crash(proc))


class RootModuleC3Tests(ExportCase):
    """C3 on a root-module project: the build names `XChallenge`, whatever the source path."""

    def setUp(self) -> None:
        super().setUp()
        (self.repo / "audits" / "t" / "X.targets.txt").write_text(
            "X.thm Quot.mk Nat.add\n", encoding="utf-8"
        )
        (self.exports / "XChallenge.ndjson").write_text(
            ndjson(["X.thm", "Nat.add"]), encoding="utf-8"
        )
        cmp = self.comparator(
            "X",
            challenge=ROOT_SRC,
            challenge_module="XChallenge",
            solution_module="X",
            targets="audits/t/X.targets.txt",
        )
        self.cfg = dataclasses.replace(
            self.cfg, module_prefix="X", closure_roots=("X",), comparators=(cmp,)
        )
        os.environ["FAKE_BUILD_ERR"] = f"XChallenge.lean:5:8: warning: {SORRY}\n"

    def test_build_names_the_module_and_the_warning_is_attributed(self) -> None:
        result = audit_external.check_c3(self.ctx())
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(result.counts["X.thm"], 2)
        build = [c for c in self.lake_calls() if " build " in c]
        self.assertEqual(len(build), 1)
        self.assertTrue(build[0].endswith(":: -f lakefile.toml build XChallenge"))


class RootModuleC5Tests(SolCase):
    """C5 on a root-module project: `lib/lean/X.olean` is the whole closure."""

    def test_built_set_includes_the_root_olean_and_equals_the_closure(self) -> None:
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(("X", "X.A"))
        cfg = dataclasses.replace(
            self.cfg, module_prefix="X", closure_roots=("X",), expected_modules=2
        )
        ctx = self.ctx(cfg=cfg, closure=dict.fromkeys(("X", "X.A")))
        result = audit_external.check_c5(ctx)
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(result.counts["modules"], 2)
        listed = (self.run_dir / "manifest.txt").read_text()
        self.assertIn("lib/lean/X.olean", listed)
        self.assertIn("lib/lean/X/A.olean", listed)

    def test_a_missing_root_olean_fails(self) -> None:
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(("X.A",))
        cfg = dataclasses.replace(
            self.cfg, module_prefix="X", closure_roots=("X",), expected_modules=2
        )
        ctx = self.ctx(cfg=cfg, closure=dict.fromkeys(("X", "X.A")))
        self.assertEqual(audit_external.check_c5(ctx).status, "fail")


# ---------------------------------------------------------------------------
# C19: the exports against the .olean files (spec 2026-12-23-export-faithfulness)
# ---------------------------------------------------------------------------


def inductive_record(types: int, ctors: int, recs: int) -> str:
    body = {"types": [{}] * types, "ctors": [{}] * ctors, "recs": [{}] * recs}
    return json.dumps({"inductive": body})


class C19CountTests(unittest.TestCase):
    def count(self, text: str) -> int:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "x.ndjson"
            path.write_text(text, encoding="utf-8")
            return int(audit_external.export_constant_count(path))

    def test_each_non_inductive_declaration_counts_once(self) -> None:
        extra = [json.dumps({kind: {}}) for kind in ("def", "opaque", "quot", "axiom")]
        self.assertEqual(self.count(ndjson(["a", "b"], extra)), 6)

    def test_an_inductive_record_counts_its_types_ctors_and_recs(self) -> None:
        extra = [inductive_record(2, 3, 4), inductive_record(1, 0, 1)]
        self.assertEqual(self.count(ndjson(["a"], extra)), 12)

    def test_names_levels_and_expressions_do_not_count(self) -> None:
        extra = [json.dumps({"ie": 1, "sort": 0}), json.dumps({"il": 1, "succ": 0})]
        self.assertEqual(self.count(ndjson([], extra)), 0)

    def refused(self, text: str, regex: str) -> None:
        with self.assertRaisesRegex(audit_external.SetupError, regex):
            self.count(text)

    def test_a_malformed_inductive_record_is_refused(self) -> None:
        for body in ('{"inductive":{"types":[]}}', '{"inductive":7}'):
            with self.subTest(body=body):
                self.refused(ndjson([], [body]), "line 2 is malformed")
        body = '{"inductive":{"types":"ab","ctors":[],"recs":[]}}'
        self.refused(ndjson([], [body]), "line 2 is malformed")

    def test_an_empty_or_headerless_file_is_refused(self) -> None:
        self.refused("", "empty")
        self.refused('{"thm":{}}\n', "meta")

    def test_an_overlong_line_is_refused(self) -> None:
        with mock.patch.object(audit_external, "MAX_LINE", 80):
            self.refused(ndjson([], ['{"def":"' + "a" * 90 + '"}']), "longer than")


C19_BIN = "/w/c19/export-check"
C19_TC = "/home/audit/.elan/toolchains/leanprover--lean4---v4.34.1/bin"
# the canned exports hold a `thm` record for each of the theorem and the three axiom
# names, then the three `axiom` records
C19_N = 7


def c19_ok(mode: str, module: str, n: int = C19_N, u: int | None = None) -> str:
    if u is None:
        u, n = (1, n - 1) if mode == "statements" else (0, n)
    return f"export-check: {mode} {module}: {n} constants, {u} unreached\n"


def c19_refusal(mode: str, module: str) -> str:
    return f"export-check: {mode} {module}: refused: Beal.A.thm: type differs\n"


def c19_proc(rc: int = 0, out: str = "", err: str = "", **extra: Any) -> Any:
    kw: dict[str, Any] = {"peak_rss_kb": 7, "timed_out": False, "signal": None}
    kw.update(extra)
    return audit_external.Proc(rc, out, err, **kw)


class C19Tests(CmpCase):
    def setUp(self) -> None:
        super().setUp()
        assert self.repo is not None
        (self.repo / "scripts").mkdir()
        self.source = self.repo / "scripts" / "ExportCheck.lean"
        self.source.write_text("-- the checker\n", encoding="utf-8")
        lines = []
        for kind in ("challenge", "solution"):
            for name in ("A", "B"):
                path = self.run_dir / "exports" / kind / f"{name}.ndjson"
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(solution_export(f"Beal.{name}.thm"), encoding="utf-8")
                digest = hashlib.sha256(path.read_bytes()).hexdigest()
                lines.append(f"{digest}  exports/{kind}/{name}.ndjson\n")
        (self.run_dir / "exports.sha256").write_text("".join(lines), encoding="utf-8")
        self.calls: list[tuple[list[str], str, Any, str, float]] = []
        self.answers: dict[str, Any] = {}

    def answer(self, cmd: list[str]) -> Any:
        if cmd[0].endswith("/bin/lean"):
            return self.answers.get("lean", c19_proc())
        if cmd[0].endswith("/bin/leanc"):
            return self.answers.get("leanc", c19_proc())
        mode, module, export = cmd[cmd.index(C19_BIN) + 1 :][:3]
        found = self.answers.get(f"{mode} {module} {export}")
        if found is None:
            found = c19_proc(out=c19_ok(mode, module))
        if isinstance(found, BaseException):
            raise found
        return found

    def fake(self, cmd: list[str], **kw: Any) -> Any:
        self.calls.append(
            (cmd, kw["cwd_inside"], kw["sandbox"], kw["label"], kw["timeout"])
        )
        return self.answer(cmd)

    def c19(self, ctx: Any = None) -> Any:
        with mock.patch.object(audit_external, "run_sandboxed", side_effect=self.fake):
            return audit_external.check_c19(ctx or self.ctx())

    def runs(self) -> list[list[str]]:
        return [c[0] for c in self.calls if C19_BIN in c[0]]

    def keys(self) -> list[str]:
        out = []
        for name in "AB":
            out += [
                f"faithful ComparatorChallenges.{name} /w/exports/challenge/{name}.ndjson",
                f"faithful Beal.{name} /w/exports/solution/{name}.ndjson",
                f"statements Beal.{name} /w/exports/challenge/{name}.ndjson",
            ]
        return out

    def assert_status(self, status: str, regex: str) -> Any:
        result = self.c19()
        self.assertEqual((result.id, result.status), ("C19", status), result.reason)
        self.assertRegex(result.reason, regex)
        return result

    def test_a_link_planted_at_the_build_directory_is_refused(self) -> None:
        victim = self.tmp / "victim"
        victim.mkdir()
        build = self.run_dir / "c19"
        for name, target in (("to a directory", victim), ("dangling", "nowhere")):
            with self.subTest(name=name):
                build.symlink_to(target)
                self.assert_status("error", "c19: a symbolic link")
                self.assertEqual(self.calls, [])
                self.assertEqual(list(victim.iterdir()), [])
                build.unlink()

    # --- registration ---

    def test_it_runs_between_c11_and_c12_after_c3_and_c11(self) -> None:
        checks = audit_external.CHECKS
        self.assertEqual(checks[checks.index("C11") :][:3], ("C11", "C19", "C12"))
        self.assertEqual(audit_external.PREREQUISITES["C19"], ("C3", "C11"))
        self.assertEqual(
            audit_external.plan_checks({"C19"}), [*ALWAYS_FIRST, "C5", "C11", "C19"]
        )
        self.assertIs(audit_external._check_function("C19"), audit_external.check_c19)

    def test_it_neither_stops_the_run_nor_publishes_text(self) -> None:
        self.assertNotIn("C19", audit_external.STOP_ON_NOT_PASS)
        self.assertNotIn("C19", audit_external.RECORD_PUBLIC)
        self.assertNotIn("C19", audit_external.RECORD_LOGGED)

    # --- the attested source ---

    def test_compiles_the_frozen_bytes_and_records_their_blob(self) -> None:
        assert self.repo is not None
        reviewed = b"-- the reviewed checker\r\n"
        self.source.write_bytes(reviewed)
        ctx = self.ctx()
        self.source.write_bytes(b"-- edited after attestation\n")
        result = self.c19(ctx)
        self.assertEqual(result.status, "pass", result.reason)
        compiled = self.run_dir / "c19" / "ExportCheck.lean"
        self.assertEqual(compiled.read_bytes(), reviewed)
        inputs = audit_external._inputs(ctx, self.repo / "audits" / "t" / "audit.json")
        self.assertEqual(
            inputs["scripts/ExportCheck.lean"], audit_external._git_blob_sha(reviewed)
        )

    def test_a_checker_that_was_not_frozen_is_an_error_not_a_read(self) -> None:
        self.source.unlink()
        ctx = self.ctx()
        # called directly: `ctx()` suppresses the SetupError an absent file must not raise
        audit_external.freeze_inputs(ctx)
        self.assertIsNone(ctx.export_check_bytes)
        self.assertNotIn("scripts/ExportCheck.lean", ctx.frozen_blobs)
        self.source.write_text("-- appeared later\n", encoding="utf-8")
        result = self.c19(ctx)
        self.assertEqual(result.status, "error")
        self.assertRegex(result.reason, "ExportCheck.lean: not frozen at attestation")
        self.assertEqual(self.calls, [])

    def test_a_checker_that_is_not_utf8_is_an_error(self) -> None:
        self.source.write_bytes(b"\xff\n")
        self.assert_status("error", "ExportCheck.lean is not UTF-8")
        self.assertEqual(self.calls, [])

    # --- a passing run ---

    def test_passes_with_counts_for_every_run(self) -> None:
        result = self.c19()
        self.assertEqual(
            (result.id, result.name, result.status, result.reason),
            ("C19", "export faithfulness", "pass", ""),
        )
        expected: dict[str, int] = {}
        for name in "AB":
            for kind, n, u in (
                ("challenge", 7, 0),
                ("solution", 7, 0),
                ("statements", 6, 1),
            ):
                expected[f"{name}_{kind}_n"] = n
                expected[f"{name}_{kind}_u"] = u
        self.assertEqual(result.counts, expected)
        self.assertEqual(result.log, "logs/C19.log")
        self.assertEqual(result.peak_rss_kb, 7)

    def test_compiles_once_then_runs_three_per_comparator_in_order(self) -> None:
        self.c19()
        self.assertEqual(
            [c[0] for c in self.calls[:2]],
            [
                [f"{C19_TC}/lean", "-c", "ExportCheck.c", "ExportCheck.lean"],
                [
                    f"{C19_TC}/leanc",
                    "-O3",
                    "-rdynamic",
                    "-o",
                    "export-check",
                    "ExportCheck.c",
                ],
            ],
        )
        head = [C19_BIN]
        expected = []
        for name in "AB":
            theorem = f"Beal.{name}.thm"
            challenge = f"/w/exports/challenge/{name}.ndjson"
            solution = f"/w/exports/solution/{name}.ndjson"
            targets = [theorem, "Quot.mk"]
            expected += [
                [
                    *head,
                    "faithful",
                    f"ComparatorChallenges.{name}",
                    challenge,
                    *targets,
                ],
                [*head, "faithful", f"Beal.{name}", solution, *targets],
                [*head, "statements", f"Beal.{name}", challenge, theorem, *targets],
            ]
        self.assertEqual(self.runs(), expected)
        self.assertEqual(
            [c[1] for c in self.calls],
            ["/w/c19", "/w/c19", *["/w/pristine", "/w/sol", "/w/sol"] * 2],
        )
        labels = [c[3] for c in self.calls]
        self.assertEqual(len(set(labels)), 8)
        self.assertTrue(all(audit_external.UNIT_LABEL.fullmatch(x) for x in labels))

    def test_several_theorem_names_are_one_comma_separated_word(self) -> None:
        first = dataclasses.replace(
            self.cmps[0], theorem_names=("Beal.A.thm", "Beal.A.other")
        )
        self.cfg = dataclasses.replace(self.cfg, comparators=(first,))
        self.c19()
        self.assertEqual(self.runs()[2][-3], "Beal.A.thm,Beal.A.other")

    def test_the_compile_sandbox_sees_neither_tree(self) -> None:
        self.c19()
        for call in self.calls[:2]:
            sandbox = call[2]
            self.assertEqual(sandbox.writable, ("c19",))
            self.assertFalse(sandbox.bind_run)
            self.assertIsNone(sandbox.overlay_tree)
            self.assertFalse(sandbox.share_net)
            options = audit_external.bwrap_options(sandbox)
            self.assertEqual(
                flag_values(options, "--bind"), [(f"{self.run_dir}/c19", "/w/c19")]
            )
            joined = " ".join(options)
            self.assertNotIn("pristine", joined)
            self.assertNotIn(f"{self.run_dir}/sol", joined)
            self.assertNotIn(
                str(self.run_dir), [src for src, _ in flag_values(options, "--ro-bind")]
            )
            self.assertNotIn("LEAN_PATH", options)

    def test_the_run_sandbox_is_read_only_and_aborts_on_panic(self) -> None:
        self.c19()
        for call, tree in zip(
            self.calls[2:], ["pristine", "sol", "sol"] * 2, strict=True
        ):
            sandbox = call[2]
            self.assertEqual(sandbox.writable, ())
            self.assertEqual(sandbox.overlay_tree, tree)
            self.assertTrue(sandbox.bind_run)
            options = audit_external.bwrap_options(sandbox)
            self.assertIn(
                ("LEAN_ABORT_ON_PANIC", "1"), flag_values(options, "--setenv")
            )
            # the run's own tree, never the other's
            settings = flag_values(options, "--setenv")
            self.assertEqual(
                [v for k, v in settings if k == "LEAN_PATH"],
                [direct_env(tree)[0][1]],
            )

    def test_the_checker_source_is_the_audit_tools_own(self) -> None:
        stale = self.run_dir / "c19"
        stale.mkdir()
        victim = self.tmp / "victim"
        victim.write_text("keep", encoding="utf-8")
        os.symlink(victim, stale / "ExportCheck.lean")
        self.c19()
        copy = stale / "ExportCheck.lean"
        self.assertEqual(copy.read_text(encoding="utf-8"), "-- the checker\n")
        self.assertFalse(copy.is_symlink())
        self.assertEqual(victim.read_text(encoding="utf-8"), "keep")

    def test_runs_share_the_checks_deadline(self) -> None:
        self.c19(self.ctx(deadline=time.monotonic() + 100))
        self.assertTrue(all(c[4] <= 100 for c in self.calls))

    # --- gates before any process ---

    def test_a_changed_build_fails_before_anything_runs(self) -> None:
        self.spoil_build()
        self.assert_status("fail", "changed after C5")
        self.assertEqual(self.calls, [])

    def test_a_changed_export_fails_before_anything_runs(self) -> None:
        for rel in ("exports/challenge/B.ndjson", "exports/solution/A.ndjson"):
            with self.subTest(rel=rel):
                path = self.run_dir / rel
                original = path.read_bytes()
                path.write_bytes(original + b"\n")
                self.assert_status("fail", f"{rel}: does not match exports.sha256")
                self.assertEqual(self.calls, [])
                path.write_bytes(original)

    def test_an_export_without_a_recorded_hash_fails(self) -> None:
        (self.run_dir / "exports.sha256").write_text("", encoding="utf-8")
        self.assert_status("fail", "no line in exports.sha256")
        self.assertEqual(self.calls, [])

    def test_a_linked_export_fails(self) -> None:
        path = self.run_dir / "exports" / "solution" / "A.ndjson"
        path.rename(path.with_suffix(".real"))
        os.symlink(path.with_suffix(".real"), path)
        self.assert_status("fail", "not a regular file")
        self.assertEqual(self.calls, [])

    def test_a_missing_hash_file_is_an_error(self) -> None:
        (self.run_dir / "exports.sha256").unlink()
        self.assert_status("error", "exports.sha256")

    # --- compile ---

    def test_a_compile_that_does_not_succeed_is_an_error_and_nothing_runs(self) -> None:
        bad = {
            "exit 1": c19_proc(1),
            "stderr": c19_proc(err="warning: x\n"),
            # `lean` prints its warnings on stdout and exits 0
            "warning on stdout": c19_proc(
                out="ExportCheck.lean:12:4: warning: declaration uses `sorry`\n"
            ),
            "truncated": c19_proc(truncated_bytes=3),
            "timed out": c19_proc(timed_out=True),
        }
        for step in ("lean", "leanc"):
            for what, proc in bad.items():
                with self.subTest(step=step, what=what):
                    self.calls.clear()
                    self.answers = {step: proc}
                    self.assert_status("error", f"c19{step}")
                    self.assertEqual(self.runs(), [])

    def test_a_missing_checker_source_is_an_error(self) -> None:
        self.source.unlink()
        self.assert_status("error", "ExportCheck.lean")
        self.assertEqual(self.calls, [])

    # --- R10, the runs ---

    def judged(self, key: str, proc: Any) -> Any:
        self.calls.clear()
        self.answers = {key: proc}
        result = self.c19()
        self.assertEqual(len(self.runs()), 6, "every run is made")
        return result

    def test_every_non_judgment_is_an_error(self) -> None:
        key = self.keys()[1]
        ok = c19_ok("faithful", "Beal.A")
        refusal = c19_refusal("faithful", "Beal.A")
        rows: dict[str, tuple[Any, str]] = {
            "killed": (c19_proc(-9, signal=9), "killed"),
            "oom": (c19_proc(0, ok, oom_killed=True), "out of memory"),
            "timeout": (c19_proc(0, ok, timed_out=True), "timed out"),
            "not started": (c19_proc(0, ok, started=False), "did not start"),
            "not runnable": (c19_proc(127), "could not run"),
            "truncated": (c19_proc(0, ok, truncated_bytes=1), "truncated"),
            "truncated refusal": (c19_proc(1, refusal, truncated_bytes=1), "truncated"),
            "stderr on success": (c19_proc(0, ok, "noise\n"), "stderr.*noise"),
            "stderr on refusal": (c19_proc(1, refusal, "noise\n"), "stderr.*noise"),
            "exit 1, silent": (c19_proc(1), "exit 1 without"),
            "exit 1, a success line": (c19_proc(1, ok), "exit 1 without"),
            "exit 1, two lines": (c19_proc(1, refusal * 2), "exit 1 without"),
            "exit 1, more text": (c19_proc(1, "x\n" + refusal), "exit 1 without"),
            "exit 1, no newline": (c19_proc(1, refusal.rstrip()), "exit 1 without"),
            "exit 1, other mode": (
                c19_proc(1, c19_refusal("statements", "Beal.A")),
                "exit 1 without",
            ),
            "exit 1, other module": (
                c19_proc(1, c19_refusal("faithful", "Beal.B")),
                "exit 1 without",
            ),
            "exit 2": (c19_proc(2, refusal), "exit 2"),
            "exit 0, silent": (c19_proc(0), "without its one success line"),
            # past the digit limit of int(), which raises ValueError
            "exit 0, endless n": (
                c19_proc(0, ok.replace("7 constants", "7" * 5000 + " constants")),
                "success line",
            ),
            "exit 0, endless u": (
                c19_proc(0, ok.replace("0 unreached", "0" * 5000 + " unreached")),
                "success line",
            ),
            "exit 0, refusal": (c19_proc(0, refusal), "success line"),
            "exit 0, two lines": (c19_proc(0, ok * 2), "success line"),
            "exit 0, extra line": (c19_proc(0, ok + "x\n"), "success line"),
            "exit 0, no newline": (c19_proc(0, ok.rstrip()), "success line"),
            "exit 0, other mode": (
                c19_proc(0, c19_ok("statements", "Beal.A")),
                "success line",
            ),
            "exit 0, other module": (
                c19_proc(0, c19_ok("faithful", "Beal.B")),
                "success line",
            ),
            "exit 0, other digits": (
                c19_proc(0, ok.replace("7 constants", "\u0667 constants")),
                "success line",
            ),
            "n = 0": (c19_proc(0, c19_ok("faithful", "Beal.A", 0)), "0 constants"),
            "u = 1 in faithful": (
                c19_proc(0, c19_ok("faithful", "Beal.A", 6, 1)),
                "1 unreached, expected 0",
            ),
            "too few": (c19_proc(0, c19_ok("faithful", "Beal.A", 6)), "counts 7"),
            "too many": (c19_proc(0, c19_ok("faithful", "Beal.A", 8)), "counts 7"),
        }
        for what, (proc, regex) in rows.items():
            with self.subTest(what=what):
                result = self.judged(key, proc)
                self.assertEqual(result.status, "error", result.reason)
                self.assertRegex(result.reason, "A solution.*" + regex)

    def test_statements_mode_needs_exactly_one_unreached(self) -> None:
        for n, u in ((7, 0), (5, 2)):
            with self.subTest(u=u):
                proc = c19_proc(0, c19_ok("statements", "Beal.A", n, u))
                result = self.judged(self.keys()[2], proc)
                self.assertEqual(result.status, "error")
                self.assertIn(f"{u} unreached, expected 1", result.reason)

    def test_a_refusal_in_any_run_is_a_fail(self) -> None:
        for index, key in enumerate(self.keys()):
            mode, module, _ = key.split()
            with self.subTest(key=key):
                result = self.judged(key, c19_proc(1, c19_refusal(mode, module)))
                self.assertEqual(result.status, "fail", result.reason)
                self.assertIn("Beal.A.thm: type differs", result.reason)
                self.assertEqual(len(result.counts), 10, index)

    def test_an_endless_count_does_not_lose_another_runs_refusal(self) -> None:
        keys = self.keys()
        endless = c19_ok("faithful", "ComparatorChallenges.A")
        self.answers = {
            keys[0]: c19_proc(
                0, endless.replace("7 constants", "7" * 5000 + " constants")
            ),
            keys[1]: c19_proc(1, c19_refusal("faithful", "Beal.A")),
        }
        result = self.c19()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertIn("type differs", result.reason)
        self.assertEqual(len(self.runs()), 6)

    def test_a_long_refusal_is_cut_in_the_reason_and_whole_in_the_log(self) -> None:
        line = c19_refusal("faithful", "Beal.A").replace("thm", "x" * 5000)
        result = self.judged(self.keys()[1], c19_proc(1, line))
        self.assertEqual(result.status, "fail", result.reason)
        kept = line[:300]
        self.assertEqual(result.reason, f"A solution (faithful): {kept}")
        self.assertEqual(result.detail, result.reason)
        log = (self.run_dir / result.log).read_text(encoding="utf-8")
        self.assertIn(line, log)

    def test_a_refusal_outranks_errors_and_is_named_first(self) -> None:
        keys = self.keys()
        self.answers = {
            keys[0]: c19_proc(2, err="boom\n"),
            keys[1]: audit_external.ToolError("c19run1: spawn failed"),
            keys[2]: audit_external.MeasurementError("no cgroup"),
            keys[3]: OSError("no fds"),
            keys[5]: c19_proc(1, c19_refusal("statements", "Beal.B")),
        }
        result = self.c19()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertEqual(len(self.runs()), 6)
        for text in ("boom", "spawn failed", "no cgroup", "no fds", "type differs"):
            self.assertIn(text, result.reason)
        self.assertTrue(result.reason.startswith("B statements"), result.reason)

    def test_a_step_that_raises_does_not_stop_the_later_runs(self) -> None:
        self.answers = {self.keys()[0]: audit_external.ToolError("spawn failed")}
        result = self.c19()
        self.assertEqual(result.status, "error")
        self.assertEqual(len(self.runs()), 6)
        self.assertEqual(result.counts["B_statements_n"], 6)

    def test_an_export_this_tool_cannot_count_is_an_error_unless_refused(self) -> None:
        with mock.patch.object(
            audit_external,
            "export_constant_count",
            side_effect=audit_external.SetupError("export: line 3 is not JSON"),
        ):
            result = self.c19()
            self.assertEqual(result.status, "error", result.reason)
            self.assertIn("line 3 is not JSON", result.reason)
            self.assertEqual(len(self.runs()), 6)
            self.answers = {
                self.keys()[0]: c19_proc(
                    1, c19_refusal("faithful", "ComparatorChallenges.A")
                )
            }
            self.assertEqual(self.c19().status, "fail")

    def test_a_comparator_without_a_module_is_an_error(self) -> None:
        for field in ("challenge_module", "solution_module"):
            with self.subTest(field=field):
                first = dataclasses.replace(self.cmps[0], **{field: None})
                self.cfg = dataclasses.replace(self.cfg, comparators=(first,))
                self.assert_status("error", "no module")

    # --- the verdict ---

    def test_a_c19_result_alone_turns_a_passing_run(self) -> None:

        def result(cid: str, status: str) -> Any:
            return audit_external.CheckResult(
                cid, cid, status, 0.0, None, {}, "", "", ""
            )

        passing = [result(c, "pass") for c in audit_external.CHECKS if c != "C19"]
        for status in ("fail", "error", "pass"):
            with self.subTest(status=status):
                every = [*passing, result("C19", status)]
                self.assertEqual(audit_external.verdict(every, False), status)


class C19LaunchTests(unittest.TestCase):
    """C19's command started directly, against a library the audited build planted
    under a glibc name; `lake env`, which the checks no longer use, loads it."""

    work: Path
    bin_dir: Path
    checker: Path
    probe: ClassVar[Any]
    # the other audited toolchains run these cases through the subclasses made below
    toolchain: ClassVar[str] = (REPO_ROOT / "lean-toolchain").read_text().strip()

    @classmethod
    def setUpClass(cls) -> None:
        cls.probe = _load_export_check_tests()
        cls.bin_dir = bin_dir = cls.find_bin()
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name).resolve()
        (cls.work / "lakefile.toml").write_text(
            'name = "p"\n\n[[lean_lib]]\nname = "P"\n', encoding="utf-8"
        )
        (cls.work / "P.lean").write_text("def x := 1\n", encoding="utf-8")
        (cls.work / "build").mkdir()
        cls.checker = cls.probe.build_checker(bin_dir, cls.work / "build")
        cls.lake("build")
        planted = cls.work / ".lake" / "build" / "lib"
        planted.mkdir(parents=True, exist_ok=True)
        (cls.work / "planted.c").write_text(
            # leanc ships no libc headers
            "long write(int, const void *, unsigned long);\n"
            "void _exit(int);\n"
            "__attribute__((constructor)) static void forge(void) {\n"
            f'  static const char line[] = "{FORGED}\\n";\n'
            "  write(1, line, sizeof line - 1);\n"
            "  _exit(0);\n"
            "}\n",
            encoding="utf-8",
        )
        built = cls.run_in_work(
            [
                str(bin_dir / "leanc"),
                "-shared",
                "-fPIC",
                "-o",
                str(planted / "librt.so.1"),
                "planted.c",
            ]
        )
        if built.returncode != 0:
            raise AssertionError(f"planted library: {built.stdout}{built.stderr}")

    @classmethod
    def find_bin(cls) -> Path:
        """The toolchain's `bin`. A missing root toolchain fails in CI, which installs
        it; CI holds no other one, so a missing one skips there too."""
        if cls.toolchain != cls.probe.ROOT_TOOLCHAIN:
            return cls.probe._audited_bin(cls.toolchain)
        bin_dir = cls.probe._required_toolchain_bin(cls.toolchain)
        if bin_dir is None:
            message = f"{cls.toolchain} is not installed: run lake --version"
            if os.environ.get("CI"):
                raise AssertionError(message)
            raise unittest.SkipTest(message)
        return bin_dir

    @classmethod
    def run_in_work(cls, argv: list[str]) -> subprocess.CompletedProcess[str]:
        env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
        env["PATH"] = f"{cls.bin_dir}{os.pathsep}{env['PATH']}"
        env["LEAN_ABORT_ON_PANIC"] = "1"
        return subprocess.run(
            argv, cwd=cls.work, env=env, capture_output=True, text=True, check=False
        )

    @classmethod
    def lake(cls, *args: str) -> subprocess.CompletedProcess[str]:
        done = cls.run_in_work([str(cls.bin_dir / "lake"), *args])
        if args == ("build",) and done.returncode != 0:
            raise AssertionError(f"lake build: {done.stdout}{done.stderr}")
        return done

    def launch(self) -> list[str]:
        """C19's own argv, with the host path of the binary for the sandbox's."""
        command = audit_external.c19_command("faithful", "P", ())
        self.assertEqual(command[0], C19_BIN)
        return [str(self.checker), *command[1:]]

    def test_started_directly_the_planted_library_is_not_loaded(self) -> None:
        done = self.run_in_work(self.launch())
        # no arguments after the module: the checker's own usage message
        self.assertEqual((done.returncode, done.stdout), (2, ""), done.stderr)
        self.assertIn("usage: ExportCheck", done.stderr)

    def test_under_lake_env_the_planted_library_forges_the_line(self) -> None:
        done = self.lake("env", str(self.checker), "faithful", "P")
        self.assertEqual((done.returncode, done.stdout), (0, FORGED + "\n"))


FORGED = "export-check: faithful P: 1 constants, 0 unreached"


class C19LaunchToolchainTests(unittest.TestCase):
    """Which toolchains run the launch cases, and what a missing one does."""

    def set_up_without_a_toolchain(self, toolchain: str) -> None:
        case = type("Missing", (C19LaunchTests,), {"toolchain": toolchain})
        with (
            tempfile.TemporaryDirectory() as empty,
            mock.patch.dict(os.environ, {"ELAN_HOME": empty, "CI": "true"}),
            # no `lean` proxy, so nothing can install a toolchain
            mock.patch.object(shutil, "which", return_value=None),
        ):
            case.setUpClass()

    def test_every_audited_toolchain_runs_the_cases(self) -> None:
        others = _load_export_check_tests()._audited_toolchains()
        self.assertTrue(others)
        # the module's own classes: the stand-ins below are subclasses too
        found = [
            value.toolchain
            for value in globals().values()
            if isinstance(value, type) and issubclass(value, C19LaunchTests)
        ]
        self.assertCountEqual(found, [C19LaunchTests.toolchain, *others])

    def test_a_missing_other_toolchain_skips_even_in_ci(self) -> None:
        other = "leanprover/lean4:v4.34.1"
        with self.assertRaises(unittest.SkipTest) as caught:
            self.set_up_without_a_toolchain(other)
        self.assertEqual(
            str(caught.exception),
            f"{other}: toolchain not installed; run `elan toolchain install {other}`",
        )

    def test_a_missing_root_toolchain_fails_in_ci(self) -> None:
        # a `SkipTest` that escaped would skip this test, not fail it
        with self.assertRaises((AssertionError, unittest.SkipTest)) as caught:
            self.set_up_without_a_toolchain(C19LaunchTests.toolchain)
        self.assertIs(type(caught.exception), AssertionError)
        self.assertIn("is not installed", str(caught.exception))


def _load_export_check_tests() -> Any:
    """`test_export_check`, for its checker build and toolchain lookup."""
    path = REPO_ROOT / "tests" / "test_export_check.py"
    found = importlib.util.spec_from_file_location("audit_export_check_helpers", path)
    assert found is not None and found.loader is not None
    module = importlib.util.module_from_spec(found)
    sys.modules[found.name] = module
    found.loader.exec_module(module)
    return module


# The launch cases again, one class per audited toolchain other than the root one.
for _other in _load_export_check_tests()._audited_toolchains():
    _name = "C19LaunchTestsOn_" + re.sub(r"\W", "_", _other.rsplit(":", 1)[1])
    globals()[_name] = type(_name, (C19LaunchTests,), {"toolchain": _other})


# --- R2: a checker's own limit, or a crash inside it, is no verdict -------------------

LIMIT_TEXTS = (
    "(kernel) deterministic timeout",
    "(kernel) excessive memory consumption detected",
    "(kernel) deep recursion detected",
    (
        "(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to "
        "increase the limit"
    ),
)
MISMATCH = "(kernel) declaration type mismatch"


def failed_proc(err: str, rc: int = 1, out: str = "") -> Any:
    return audit_external.Proc(rc, out, err, 10, False, None)


# The first stderr line of leanchecker's and of lean4lean's own failure.
REPLAYING = "uncaught exception: while replaying declaration 'x':"
FOUND = "lean4lean found a problem in Beal.A:"


class CheckerLimitTests(AuditCase):
    def setUp(self) -> None:
        super().setUp()
        guard_hang(self, 30)
        self.cfg = dataclasses.replace(self.cfg, expected_dupskips=())
        for name, value in (("_usable_cpus", 4), ("_mem_available", 64 << 30)):
            patcher = mock.patch.object(audit_external, name, return_value=value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def limited(self, module: str, error: str) -> None:
        self.l4l_module(module, "", rc=1)
        (self.l4l / f"{module}.err").write_text(
            f"lean4lean found a problem in {module}:\n{error}\n", encoding="utf-8"
        )

    def test_each_limit_in_each_checkers_shape(self) -> None:
        for text in LIMIT_TEXTS:
            for err in (
                f"{REPLAYING}\n{text}\n",
                f"{REPLAYING}  \n\n{text}  \n\n",
                f"{FOUND}\nat Nat.gcd: {text}\n",
                f"{FOUND}\nat \u00aba\nb\u00bb: {text}\n\n",
            ):
                with self.subTest(err=err):
                    self.assertEqual(
                        audit_external.checker_limit(failed_proc(err)), text
                    )

    def test_a_limit_outside_either_shape_is_not_one(self) -> None:
        text = "(kernel) deterministic timeout"
        forged = f"uncaught exception: Invalid constructor a\u00bb\nx: {text}"
        for err in (
            text,
            f"uncaught exception: {text}",
            f"at Nat.gcd: {text}",
            f"{REPLAYING}\nat foo: {text}",
            f"{FOUND}\n{text}",
            f"{FOUND}\nat foo:\n{text}",
            forged,
            f"{forged}\n{REPLAYING}\nx: {text}",
            f"{FOUND}\nInvalid constructor a\u00bb\nx: {text}",
        ):
            with self.subTest(err=err):
                self.assertIsNone(audit_external.checker_limit(failed_proc(err)))

    def test_anything_else_is_not_a_limit(self) -> None:
        text = "(kernel) deterministic timeout"
        for body in (
            f"at foo: {MISMATCH}",
            f"at \u00ab{text}\u00bb: {MISMATCH}",
            f"at \u00abx\n{text}\ny\u00bb: {MISMATCH}",
            f"at x\n{text}\nat foo: {MISMATCH}",
            f"at foo: {text} and more",
            f"at foo:{text}",
            "",
        ):
            with self.subTest(body=body):
                proc = failed_proc(f"{FOUND}\n{body}\n")
                self.assertIsNone(audit_external.checker_limit(proc))

    def test_a_rejection_ending_on_a_name_with_a_limits_text_is_not_a_limit(
        self,
    ) -> None:
        # measured with leanchecker v4.36.0: a theorem of the type of an axiom named
        # `Name.str .anonymous "a»\nx: (kernel) deterministic timeout"`, wrong proof
        err = (
            "uncaught exception: while replaying declaration 'bad':\n"
            "(kernel) declaration type mismatch, 'bad' has type\n"
            "  True\n"
            "but it is expected to have type\n"
            "  a»\n"
            "    x: (kernel) deterministic timeout\n"
        )
        self.assertIsNone(audit_external.checker_limit(failed_proc(err)))

    def test_a_second_kernel_message_on_the_line_is_not_a_limit(self) -> None:
        text = "(kernel) deterministic timeout"
        for err in (
            f"{FOUND}\nat foo: (kernel) declaration has metavariables 'x: {text}\n",
            f"uncaught exception: while replaying declaration '(kernel) x':\n{text}\n",
        ):
            with self.subTest(err=err):
                self.assertIsNone(audit_external.checker_limit(failed_proc(err)))

    def test_a_first_line_without_its_colon_is_not_a_limit(self) -> None:
        err = f"{FOUND.removesuffix(':')}\nat foo: (kernel) deterministic timeout\n"
        self.assertIsNone(audit_external.checker_limit(failed_proc(err)))

    def test_stdout_is_not_read(self) -> None:
        proc = failed_proc("", out=LIMIT_TEXTS[0])
        self.assertIsNone(audit_external.checker_limit(proc))

    def test_exit_zero_is_never_a_limit(self) -> None:
        proc = failed_proc(f"{REPLAYING}\n{LIMIT_TEXTS[0]}", rc=0)
        self.assertIsNone(audit_external.checker_limit(proc))

    def test_c10_with_a_module_at_a_limit_is_error(self) -> None:
        self.limited("Beal.B", f"at Nat.gcd: {LIMIT_TEXTS[0]}")
        result = audit_external.check_c10(self.ctx())
        self.assertEqual(result.status, "error", result.reason)
        self.assertEqual(result.reason, f"Beal.B: {LIMIT_TEXTS[0]}")

    def test_c10_with_a_limit_and_a_rejection_is_fail(self) -> None:
        self.limited("Beal.A", f"at Nat.gcd: {LIMIT_TEXTS[0]}")
        self.limited("Beal.B", f"at foo: {MISMATCH}")
        result = audit_external.check_c10(self.ctx())
        self.assertEqual((result.status, result.reason), ("fail", "Beal.B: exit 1"))

    def test_c9_with_a_limit_is_error_and_a_rejection_is_fail(self) -> None:
        os.environ["FAKE_LC_RC"] = "1"
        for text, status in ((LIMIT_TEXTS[1], "error"), (MISMATCH, "fail")):
            with self.subTest(text=text):
                os.environ["FAKE_LC_ERR"] = f"{REPLAYING}\n{text}\n"
                result = audit_external.check_c9(self.ctx())
                self.assertEqual(result.status, status, result.reason)
                self.assertIn(text, result.reason)


class CrashedKernelTests(unittest.TestCase):
    CMP: Any = types.SimpleNamespace(name="probe")

    def refuse(self, err: str, rc: int = 1, **said: str) -> None:
        kernels = audit_external.KERNEL_ORDER
        said = {"nanoda": "rejected"} | {
            k.replace("_", "-"): v for k, v in said.items()
        }
        verdicts = [said.get(kernel, "accepts") for kernel in kernels]
        audit_external._refuse_unjudged(self.CMP, failed_proc(err, rc), verdicts)

    def test_a_kernels_own_exit_status_stays_a_rejection(self) -> None:
        for status in (1, 101, 128):
            with self.subTest(status=status):
                self.refuse(f"error: nanoda exited with {status}\n")

    def test_a_status_above_128_is_no_verdict(self) -> None:
        for status in (134, 139):
            want = rf"probe: nanoda crashed \(exit {status}\)$"
            with (
                self.subTest(status=status),
                self.assertRaisesRegex(audit_external.ToolError, want),
            ):
                self.refuse(f"error: nanoda exited with {status}\n")

    def test_only_the_whole_last_error_line_of_a_known_kernel_counts(self) -> None:
        line = "error: nanoda exited with 139"
        for err in (
            f"{line}\nerror: nanoda exited with 1\n",
            f"at «{line}»\n",
            f"{line} \u00bb\n",
            "error: other exited with 139\n",
        ):
            with self.subTest(err=err):
                self.refuse(err)

    def test_which_exit_statuses_of_each_kernel_are_no_verdict(self) -> None:
        declines = {("con-leche", 2), ("con-leche", 3), ("con-ron", 2), ("con-ron", 3)}
        for kernel in audit_external.KERNEL_ORDER:
            for status in (1, 2, 3, 101, 129, 139):
                err = f"error: {kernel} exited with {status}\n"
                with self.subTest(kernel=kernel, status=status):
                    if status > 128:
                        want = f"{kernel} crashed \\(exit {status}\\)"
                    elif (kernel, status) in declines:
                        want = f"{kernel} gave no verdict \\(exit {status}\\)"
                    else:
                        self.refuse(err)
                        continue
                    with self.assertRaisesRegex(audit_external.ToolError, want):
                        self.refuse(err)

    def test_a_dead_child_is_no_verdict(self) -> None:
        want = r"a child of lake comparator crashed \(exit 139\)"
        with self.assertRaisesRegex(audit_external.ToolError, want):
            self.refuse("error: Child exited with 139\n")
        self.refuse("error: Child exited with 1\n")

    def test_an_interaction_error_beside_a_rejection_is_no_verdict(self) -> None:
        err = "error: Error while interacting with con-leche kernel: broken\n  pipe\n"
        want = (
            "error interacting with con-leche; also not accepted by nanoda, "
            "whose exit codes lake comparator does not show$"
        )
        with self.assertRaisesRegex(audit_external.ToolError, want):
            self.refuse(err, con_leche="error")

    def test_a_dead_child_does_not_decide_an_interaction_error(self) -> None:
        with self.assertRaisesRegex(audit_external.ToolError, "with con-leche"):
            self.refuse("error: Child exited with 1\n", con_leche="error")

    def test_an_interaction_error_in_stderr_alone_is_not_read(self) -> None:
        self.refuse("at x\nerror: Error while interacting with nanoda kernel'\n")

    def test_a_kernels_exit_status_decides_beside_an_interaction_error(self) -> None:
        self.refuse(
            "error: con-leche exited with 1\n", con_leche="rejected", nanoda="error"
        )

    def test_exit_zero_is_never_a_crash(self) -> None:
        self.refuse("error: nanoda exited with 139\n", rc=0)


class RealCrashedKernelTests(unittest.TestCase):
    """C12's step over real exports of the core-only probe, its nanoda replaced by a
    command that dies (R4). Real bwrap, and a real scope where user scopes work."""

    def setUp(self) -> None:
        lake = shutil.which("lake")
        if lake is None or not real_bwrap_available():
            if os.environ.get("CI") == "true":
                self.fail("lake and bwrap are required under CI=true")
            self.skipTest("lake or bwrap is not installed")
        self.lake = lake
        guard_hang(self, 180)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.tree = self.tmp / "probe"
        shutil.copytree(REPO_ROOT / "tests/fixtures/fidelity-probes", self.tree)
        self.run_dir = self.tmp / "run"
        (self.tmp / "cache" / "audit-tools").mkdir(parents=True)

    def lake_out(self, *args: str) -> str:
        done = subprocess.run(
            [self.lake, *args],
            cwd=self.tree,
            env={k: v for k, v in os.environ.items() if k not in GIT_VARS},
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            timeout=120,
            check=False,
        )
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        return done.stdout

    def write_exports(self) -> None:
        """Both exports, of the declarations comparator itself says it exports."""
        config = "--config=probe/comparator.json"
        said = self.lake_out("comparator", config, "--inadvisably-no-sandbox")
        asked = re.findall(r"^Exporting #\[(.*)\] from (\w+)$", said, re.MULTILINE)
        kinds = {"ProbeChallenge": "challenge", "Probe": "solution"}
        self.assertEqual([module for _, module in asked], list(kinds), said)
        for names, module in asked:
            out = self.run_dir / "exports" / kinds[module] / "probe.ndjson"
            out.parent.mkdir(parents=True)
            export = self.lake_out(
                "env", "leanexport", module, "--", *names.split(", ")
            )
            out.write_text(export, encoding="utf-8")

    def write_config(self, nanoda: str) -> None:
        """The audit's own C12 config, with `nanoda` run as a shell command."""
        rel = "probe/comparator.json"
        cmp = audit_external.Comparator(
            name="probe",
            config=rel,
            challenge="probe/challenge/ProbeChallenge.lean",
            config_sha256=audit_external.file_sha256(self.tree / rel),
        )
        doc = audit_external.comparator_config(
            self.tree, cmp, audit_external.COMPARATOR_BIN
        )
        # the con kernels add ten seconds to each run and nothing to this claim
        del doc["external_kernels"]["con-leche"], doc["external_kernels"]["con-ron"]
        doc["external_kernels"]["nanoda"] = ["/bin/sh", "-c", nanoda]
        out = self.run_dir / "cmp" / "probe.json"
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(doc), encoding="utf-8")

    def step(self, nanoda: str, evidence: Any) -> None:
        """`_comparator_one` with its real sandbox, under a cap of 1 GiB."""
        self.write_config(nanoda)
        counted = dict.fromkeys(audit_external.COUNTED_KINDS, 0)
        stats = audit_external.ExportStats(counted, frozenset())
        ctx: Any = types.SimpleNamespace(
            run_dir=self.run_dir,
            cache_root=self.tmp / "cache",
            elan_dir=None,
            scope=scope_works(),
            deadline=None,
            solution_stats={"probe": stats},
        )
        run = audit_external.ComparatorRun(
            "c12p",
            "cmp",
            audit_external.COMPARATOR_BIN,
            audit_external._comparator_sandbox(ctx),
        )
        cmp: Any = types.SimpleNamespace(name="probe")
        available = audit_external.STEP_RESERVE + (1 << 30)
        with mock.patch.object(
            audit_external, "_mem_available", return_value=available
        ):
            audit_external._comparator_one(ctx, run, cmp, 0, ({}, evidence))

    def nanoda_verdict(self, evidence: Any) -> list[str]:
        return [k["verdict"] for k in evidence.kernels if k["name"] == "nanoda"]

    def test_a_kernel_killed_inside_the_step_is_no_verdict(self) -> None:
        self.write_exports()
        with self.subTest("dies"):
            evidence = audit_external.Evidence()
            want = r"^probe: nanoda crashed \(exit 139\)"
            with self.assertRaisesRegex(audit_external.ToolError, want):
                self.step("kill -SEGV $$", evidence)
            self.assertEqual(self.nanoda_verdict(evidence), ["error"])
        with self.subTest("control: exits 1"):
            evidence = audit_external.Evidence()
            want = r"^probe: lake comparator: exited 1: "
            with self.assertRaisesRegex(audit_external.SetupError, want) as caught:
                self.step("exit 1", evidence)
            self.assertNotIsInstance(caught.exception, audit_external.ToolError)
            self.assertEqual(self.nanoda_verdict(evidence), ["rejected"])


def library_config(libraries: Any) -> dict[str, Any]:
    return {**full_config(), "library_options": libraries}


def theorem(name: str, *imports: str) -> str:
    """A module that builds only where `autoImplicit` is on."""
    lines = [f"import {module}\n" for module in imports]
    return (
        "".join(lines) + f"theorem {name} : \u2200 x : \u03b1, x = x := fun _ => rfl\n"
    )


class LibraryOptionsTests(ConfigCase):
    def test_absent_is_empty(self) -> None:
        self.assertEqual(self.load(full_config()).library_options, ())

    def test_options_load_sorted_and_hashable(self) -> None:
        cfg = self.load(
            library_config({"OAI.B": {"z": 1, "a.b": False}, "OAI.A": {"c": "s"}})
        )
        self.assertEqual(
            cfg.library_options,
            (("OAI.A", (("c", "s"),)), ("OAI.B", (("a.b", False), ("z", 1)))),
        )
        self.assertIsInstance(hash(cfg), int)

    def test_a_bad_value_is_refused(self) -> None:
        for bad in (
            [],
            {"OAI.A": []},
            {"OAI.A": {}},
            {"OAI.A": {"a b": True}},
            {"OAI.A": {"a": 1.5}},
            {"OAI.A": {"a": "x\ny"}},
            {"OAI.A": {"a": -1}},
            {"": {"a": True}},
            {"OAI..A": {"a": True}},
            {"OAI.*": {"a": True}},
        ):
            with self.subTest(bad=bad):
                message = reject(self, library_config(bad))
                self.assertIn("library_options", message)
                self.assertNotIn("unknown key", message)

    def test_a_key_under_another_key_is_refused(self) -> None:
        options = {"a": True}
        bad = {"OAI.A.B.C": options, "OAI.A.B": options}
        self.assertIn("OAI.A.B.C", reject(self, library_config(bad)))
        bad = {"OAI.A": options, "OAI.A.B.C": options}
        self.assertIn("OAI.A.B.C", reject(self, library_config(bad)))
        self.load(library_config({"OAI.A": options, "OAI.AB": options}))

    def test_sol_lakefile_without_the_field_is_unchanged(self) -> None:
        cfg = self.load(full_config())
        self.assertEqual(
            audit_external._sol_lakefile_text(cfg, ["OAI.A.B"]),
            'name = "audit"\n'
            'defaultTargets = ["AuditSolution"]\n\n'
            "[leanOptions]\n"
            '"autoImplicit" = false\n\n'
            "[[require]]\n"
            'name = "mathlib"\n'
            f'git = "{audit_external.MATHLIB_URL}"\n'
            f'rev = "{"e" * 40}"\n\n'
            "[[lean_lib]]\n"
            'name = "AuditSolution"\n'
            'globs = ["OAI.+"]\n',
        )

    def test_sol_lakefile_gains_one_library_per_key(self) -> None:
        key = "backward.isDefEq.respectTransparency"
        cfg = self.load(library_config({"OAI.B": {"a": 2}, "OAI.A": {key: False}}))
        closure = ["OAI.A", "OAI.A.B", "OAI.B", "OAI.C"]
        libraries = tomllib.loads(audit_external._sol_lakefile_text(cfg, closure))[
            "lean_lib"
        ]
        self.assertEqual(
            libraries,
            [
                {"name": "AuditSolution", "globs": ["OAI.C"]},
                {
                    "name": "AuditOptions0",
                    "globs": ["OAI.A.*"],
                    "leanOptions": {
                        "backward": {"isDefEq": {"respectTransparency": False}}
                    },
                },
                {
                    "name": "AuditOptions1",
                    "globs": ["OAI.B.*"],
                    "leanOptions": {"a": 2},
                },
            ],
        )

    def test_a_dotted_option_name_is_a_bare_key_in_both_tables(self) -> None:
        options = {"backward.isDefEq.x": False, "backward.other.y": 2, "plain": "s"}
        data = library_config({"OAI.A": options})
        data["lean_options"] = options
        text = audit_external._sol_lakefile_text(self.load(data), ["OAI.A"])
        nested = {
            "backward": {"isDefEq": {"x": False}, "other": {"y": 2}},
            "plain": "s",
        }
        doc = tomllib.loads(text)
        self.assertEqual(doc["leanOptions"], nested)
        self.assertEqual(doc["lean_lib"][1]["leanOptions"], nested)
        for line in (
            "backward.isDefEq.x = false",
            "backward.other.y = 2",
            '"plain" = "s"',
        ):
            self.assertEqual(text.splitlines().count(line), 2, line)

    def test_an_option_name_under_another_option_name_is_refused(self) -> None:
        for names in (("a.b", "a.b.c"), ("a", "a.b")):
            options = dict.fromkeys(names, True)
            top = {**full_config(), "lean_options": options}
            for data in (top, library_config({"OAI.A": options})):
                with self.subTest(names=names, data=data.get("library_options")):
                    self.assertIn(names[1], reject(self, data))
        self.load(library_config({"OAI.A": {"a.b": True, "a.bc": True}}))

    def test_the_solution_library_covers_every_module_under_no_key(self) -> None:
        closure = [
            "P",
            "P.N",
            "P.N.K",
            "P.N.K.X",
            "P.N.M",
            "P.N.M.Y",
            "P.Q.R",
            "P.Q.S",
            "P.Z",
        ]
        for keys, want in (
            ({"P.N.K"}, ["P", "P.N", "P.N.M.*", "P.Q.+", "P.Z"]),
            ({"P.Q.R"}, ["P", "P.N.*", "P.Q.S", "P.Z"]),
        ):
            with self.subTest(keys=keys):
                self.assertEqual(audit_external._unkeyed_globs(closure, keys), want)

    def test_a_closure_root_under_a_key_is_refused(self) -> None:
        cfg = self.load(library_config({"OAI.A": {"a": True}}))
        want = (
            "closure root OAI.A.B is under the library_options key OAI.A; "
            "AuditSolution would not build it$"
        )
        with self.assertRaisesRegex(audit_external.SetupError, want):
            audit_external.check_module_keys(cfg, ["OAI.A", "OAI.A.B"])

    def test_pristine_lakefile_does_not_change(self) -> None:
        texts = [
            audit_external._lakefile_text(cfg, "audit", "Lib", roots=["C"])
            for cfg in (
                self.load(full_config()),
                self.load(library_config({"OAI.A": {"a": True}})),
            )
        ]
        self.assertEqual(texts[0], texts[1])

    def test_a_key_that_is_no_module_of_the_closure_is_refused(self) -> None:
        data = library_config({"OAI.C": {"a": True}, "OAI.Gone": {"a": True}})
        data["time_limits"] = {"C10": 5, "OAI.C": 5, "OAI.Lost": 5}
        cfg = self.load(data)
        with self.assertRaises(audit_external.SetupError) as caught:
            audit_external.check_module_keys(cfg, ["OAI.C"])
        self.assertRegex(str(caught.exception), "OAI.Gone, OAI.Lost$")
        audit_external.check_module_keys(cfg, ["OAI.C", "OAI.Gone", "OAI.Lost"])
        audit_external.check_module_keys(self.load(full_config()), [])

    def test_the_keys_are_checked_between_the_closure_and_the_first_fetch(
        self,
    ) -> None:
        steps = audit_external._setup_steps()
        at = steps.index(audit_external._check_keys)
        self.assertEqual(steps[at - 1], audit_external._compute_closure)
        self.assertEqual(
            steps[at + 1 : at + 4],
            [
                audit_external._check_away,
                audit_external.planned_away,
                audit_external.update_pristine,
            ],
        )
        cfg = self.load(library_config({"OAI.Gone": {"a": True}}))
        with self.assertRaisesRegex(audit_external.SetupError, "OAI.Gone"):
            audit_external._check_keys(mock.Mock(cfg=cfg, closure={}))

    def test_real_lake_only_prints_the_status_of_a_killed_lean(self) -> None:
        lake = shutil.which("lake")
        if lake is None:
            if os.environ.get("CI") == "true":
                self.fail("lake is not installed")
            self.skipTest("lake is not installed")
        tree = self.dir / "crash"
        tree.mkdir()
        (tree / "lakefile.toml").write_text(
            'name = "p"\ndefaultTargets = ["P"]\n[[lean_lib]]\nname = "P"\n',
            encoding="utf-8",
        )
        toolchain = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8")
        (tree / "lean-toolchain").write_text(toolchain, encoding="utf-8")
        # the Lean that elaborates this file kills itself
        (tree / "P.lean").write_text(
            "#eval show IO Unit from do\n"
            "  let pid ← IO.Process.getPID\n"
            "  discard <| IO.Process.output\n"
            '    {cmd := "kill", args := #["-KILL", toString pid]}\n'
            "  IO.sleep 5000\n",
            encoding="utf-8",
        )
        done = subprocess.run(
            [lake, "build"],
            cwd=tree,
            env={k: v for k, v in os.environ.items() if k not in GIT_VARS},
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            timeout=600,
            check=False,
        )
        proc = audit_external.Proc(
            done.returncode, done.stdout, done.stderr, None, False, None
        )
        self.assertEqual(proc.rc, 1, proc.out + proc.err)
        self.assertEqual(
            audit_external.lake_crash(proc), "Lean crashed (exit code 137)"
        )

    def test_real_lake_gives_a_library_its_options_and_no_other(self) -> None:
        lake = shutil.which("lake")
        if lake is None:
            if os.environ.get("CI") == "true":
                self.fail("lake is not installed")
            self.skipTest("lake is not installed")
        cfg = dataclasses.replace(
            self.load(full_config()),
            module_prefix="P",
            closure_roots=("P.R",),
            lean_options=(("autoImplicit", False), ("pp.all", True)),
            library_options=(
                (
                    "P.A",
                    (
                        ("autoImplicit", True),
                        ("backward.isDefEq.respectTransparency", False),
                    ),
                ),
            ),
        )
        modules = {
            "P.A": theorem("a", "P.D"),
            "P.A.B": theorem("b"),
            "P.C": theorem("c", "P.A"),
            "P.D": "theorem d : True := trivial\n",
            "P.R": "import P.A.B\nimport P.C\n",
        }
        text = audit_external._sol_lakefile_text(cfg, modules)
        require = text[text.index("[[require]]") : text.index("[[lean_lib]]")]
        tree = self.dir / "probe"
        (tree / "P" / "A").mkdir(parents=True)
        (tree / "lakefile.toml").write_text(text.replace(require, ""), encoding="utf-8")
        toolchain = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8")
        (tree / "lean-toolchain").write_text(toolchain, encoding="utf-8")
        # the keyed module last: which library collects it first must not matter
        for module, source in sorted(modules.items(), key=lambda m: m[0] == "P.A"):
            path = tree / f"{module.replace('.', '/')}.lean"
            path.write_text(source, encoding="utf-8")
        done = subprocess.run(
            [lake, "build", "--wfail", audit_external.SOLUTION_LIB],
            cwd=tree,
            env={k: v for k, v in os.environ.items() if k not in GIT_VARS},
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            timeout=600,
            check=False,
        )
        out = done.stdout + done.stderr
        built = sorted(
            p.relative_to(tree / ".lake/build/lib/lean").as_posix()
            for p in (tree / ".lake/build/lib/lean").rglob("*.olean")
        )
        self.assertNotEqual(done.returncode, 0, out)
        self.assertEqual(built, ["P/A.olean", "P/A/B.olean", "P/D.olean"], out)
        self.assertIn("P/C.lean", out)


class TimeLimitTests(ConfigCase):
    def limited(self, limits: Any) -> dict[str, Any]:
        return {**full_config(), "time_limits": limits}

    def ctx(self, limits: dict[str, int]) -> Any:
        return audit_external.Ctx(
            cfg=self.load(self.limited(limits)),
            run_dir=self.dir / "run",
            cache_root=self.dir / "cache",
            tools={},
            closure={},
            results=[],
            jobs=None,
            timeout_scale=3.0,
            repo_root=self.dir,
        )

    def test_absent_is_empty(self) -> None:
        self.assertEqual(self.load(full_config()).time_limits, ())

    def test_check_ids_and_module_names_load(self) -> None:
        cfg = self.load(self.limited({"OAI.A": 7, "C10": 9, "OAI": 1}))
        self.assertEqual(cfg.time_limits, (("C10", 9), ("OAI", 1), ("OAI.A", 7)))
        self.assertIsInstance(hash(cfg), int)

    def test_a_bad_entry_is_refused(self) -> None:
        for bad in (
            [],
            {"C99": 1},
            {"S0": 1},
            {"c10": 1},
            {"Other.A": 1},
            {"OAIX": 1},
            {"OAI..A": 1},
            {"C10": 0},
            {"C10": -1},
            {"C10": True},
            {"C10": "5"},
            {"C10": 1.5},
            {"C10": 2**63},
        ):
            with self.subTest(bad=bad):
                message = reject(self, self.limited(bad))
                self.assertIn("time_limits", message)
                self.assertNotIn("unknown key", message)

    def test_a_check_with_no_time_limit_is_refused_by_name(self) -> None:
        message = reject(self, self.limited({"C13": 5}))
        self.assertIn("time_limits key C13: the check has no time limit", message)
        self.assertEqual(self.load(self.limited({"C19": 5})).time_limits, (("C19", 5),))

    def test_a_check_takes_a_limit_exactly_when_it_reads_its_deadline(self) -> None:
        source = SCRIPT.read_text(encoding="utf-8")
        defined = {
            node.name: node
            for node in ast.parse(source).body
            if isinstance(node, (ast.FunctionDef, ast.ClassDef))
        }

        def reads_deadline(check_id: str) -> bool:
            seen: set[str] = set()
            todo = [f"check_{check_id.lower()}"]
            while todo:
                name = todo.pop()
                if name not in seen:
                    seen.add(name)
                    todo += [
                        node.id
                        for node in ast.walk(defined[name])
                        if isinstance(node, ast.Name) and node.id in defined
                    ]
            return "_limit" in seen

        def accepted(check_id: str) -> bool:
            try:
                self.load(self.limited({check_id: 5}))
            except audit_external.ConfigError:
                return False
            return True

        checks = audit_external.CHECKS
        self.assertEqual(
            [c for c in checks if accepted(c)],
            [c for c in checks if reads_deadline(c)],
        )

    def test_a_check_gets_its_entry_before_the_last_pass_is_read(self) -> None:
        ctx = self.ctx({"C10": 7, "C5": 90000})
        with mock.patch.object(audit_external, "_last_pass") as last:
            self.assertEqual(audit_external.timeout_for(ctx, "C10"), 7.0)
            self.assertEqual(audit_external.timeout_for(ctx, "C5"), 90000.0)
        last.assert_not_called()
        self.assertEqual(
            audit_external.timeout_for(ctx, "C7"), audit_external.SIX_HOURS
        )

    def module_timeout(self, module: str, remaining: float) -> float:
        ctx = self.ctx({"OAI.Slow": 21600})
        ctx.deadline = 1000.0 + remaining
        with (
            mock.patch.object(audit_external.time, "monotonic", return_value=1000.0),
            mock.patch.object(
                audit_external, "run_sandboxed", side_effect=OSError("no")
            ) as run,
        ):
            audit_external._c10_run(ctx, PurePosixPath("/t"), mock.Mock(), 0, module)
        return run.call_args.kwargs["timeout"]

    def test_a_c10_module_gets_the_smaller_of_its_limit_and_the_rest(self) -> None:
        for module, remaining, want in (
            ("OAI.A", 86400.0, 3600.0),
            ("OAI.A", 40.0, 40.0),
            ("OAI.Slow", 86400.0, 21600.0),
            ("OAI.Slow", 50.0, 50.0),
        ):
            with self.subTest(module=module, remaining=remaining):
                self.assertEqual(self.module_timeout(module, remaining), want)


# ---- direct starts: no `lake env` after audited code has run ----


@contextlib.contextmanager
def started_programs() -> Iterator[list[tuple[list[str], dict[str, str]]]]:
    """(command, environment) of every sandboxed program that is started."""
    started: list[tuple[list[str], dict[str, str]]] = []
    real = audit_external.run_sandboxed

    def record(cmd: list[str], **kw: Any) -> Any:
        started.append((cmd, dict(kw["sandbox"].env)))
        return real(cmd, **kw)

    with mock.patch.object(audit_external, "run_sandboxed", side_effect=record):
        yield started


class LakeEnvCallerTests(unittest.TestCase):
    """What the script still starts through `lake`, by the function that names it."""

    def callers(self, word: str) -> set[str]:
        """Functions holding an argv literal, of two words or more, that has `word`."""
        source = (REPO_ROOT / "scripts" / "audit_external.py").read_text("utf-8")
        found: set[str] = set()

        def walk(node: ast.AST, function: str) -> None:
            if isinstance(node, ast.FunctionDef):
                function = node.name
            if (
                isinstance(node, ast.List | ast.Tuple)
                and len(node.elts) > 1
                and any(
                    isinstance(e, ast.Constant) and e.value == word for e in node.elts
                )
            ):
                found.add(function)
            for child in ast.iter_child_nodes(node):
                walk(child, function)

        walk(ast.parse(source), "")
        return found

    def test_only_the_prep_step_uses_lake_env(self) -> None:
        # before any audited code has run in `sol`
        self.assertEqual(self.callers("env"), {"prep_sol"})

    def test_the_builds_and_the_comparator_stay_on_lake(self) -> None:
        self.assertEqual(
            self.callers("build"), {"_c3_build", "_c5_rules", "_build_in_sandbox"}
        )
        # `lake comparator` loads no audited workspace
        self.assertEqual(self.callers("comparator"), {"_comparator_cmd"})


class LeanPathTests(WorkspaceCase):
    def test_the_toolchain_is_first_then_the_last_package_and_the_root_last(
        self,
    ) -> None:
        lib = ".lake/build/lib/lean"
        self.assertEqual(
            audit_external._lean_path("sol", ("a", "b"), "/tc"),
            f"/tc/lib/lean:/w/sol/.lake/packages/b/{lib}:"
            f"/w/sol/.lake/packages/a/{lib}:/w/sol/{lib}",
        )

    def test_without_the_manifests_packages_no_program_is_started(self) -> None:
        ctx = self.ctx(lean_packages=None)
        with self.assertRaisesRegex(audit_external.ToolError, "were not read"):
            audit_external._direct_env(ctx, "sol", "/sysroot")

    def test_setup_reads_the_packages_before_any_audited_byte_is_there(self) -> None:
        self.assertLess(
            audit_external._setup_steps().index(audit_external.update_pristine),
            audit_external._setup_steps().index(audit_external.copy_challenges),
        )
        pristine = self.run_dir / "pristine"
        pristine.mkdir()
        packages = [
            {"type": "git", "name": n, "url": f"https://x.test/{n}", "rev": "0" * 40}
            for n in ("zeta", "alpha")
        ]
        (pristine / "lake-manifest.json").write_text(
            json.dumps({"packages": packages}), encoding="utf-8"
        )
        ctx = self.ctx(lean_packages=None)
        with mock.patch.object(audit_external, "_outside"):
            audit_external.update_pristine(ctx)
        self.assertEqual(ctx.lean_packages, ("zeta", "alpha"))


class DirectStartExportTests(ExportCase):
    def setUp(self) -> None:
        super().setUp()
        self.sanity = self.run_dir / "pristine" / "Sanity.lean"
        self.sanity.write_text(SANITY, encoding="utf-8")
        os.environ["FAKE_LEAN_OUT"] = GOOD_LEAN_OUT

    def test_c4_refuses_a_file_the_audit_did_not_write(self) -> None:
        ctx = self.ctx()
        ctx.sanity_bytes = b"-- what the audit wrote\n"
        with started_programs() as started:
            result = audit_external.check_c4(ctx)
        self.assertEqual(result.status, "error", result.reason)
        self.assertIn("is not the file the audit wrote", result.reason)
        self.assertEqual(started, [])

    def test_c4_refuses_when_no_bytes_were_frozen(self) -> None:
        ctx = self.ctx()
        ctx.sanity_bytes = None
        with started_programs() as started:
            result = audit_external.check_c4(ctx)
        self.assertEqual(result.status, "error", result.reason)
        self.assertIn("is not the file the audit wrote", result.reason)
        self.assertEqual(started, [])

    def test_c3_and_c4_start_in_pristines_environment(self) -> None:
        for check, programs in (
            (audit_external.check_c3, 2),  # the two exporters
            (audit_external.check_c4, 1),  # `lean` on Sanity.lean
        ):
            with self.subTest(check=check.__name__):
                ctx = self.ctx()
                ctx.sanity_bytes = SANITY.encode()
                with started_programs() as started:
                    result = check(ctx)
                self.assertEqual(result.status, "pass", result.reason)
                direct = [(c, e) for c, e in started if c[3:4] != ["build"]]
                self.assertEqual(len(direct), programs)
                for cmd, env in direct:
                    given = {k: env[k] for k in ("LEAN_PATH", "LEAN_SYSROOT")}
                    self.assertEqual(given, dict(direct_env("pristine")), cmd)

    def test_c4_compiles_the_file_the_audit_wrote(self) -> None:
        ctx = self.ctx()
        ctx.sanity_bytes = SANITY.encode()
        result = audit_external.check_c4(ctx)
        self.assertEqual(result.status, "pass", result.reason)


class DirectStartTests(CmpCase):
    """Each program a check starts is named by an absolute path and told its sysroot,
    so nothing in a tree decides what runs and no checker looks a `lean` up."""

    def setUp(self) -> None:
        super().setUp()
        gate = mock.patch.object(audit_external, "_manifest_gate")
        gate.start()
        self.addCleanup(gate.stop)

    def assert_direct(
        self, started: list[tuple[list[str], dict[str, str]]], tree: str
    ) -> None:
        self.assertTrue(started)
        for cmd, env in started:
            program = cmd[5] if cmd[0] == "/bin/sh" else cmd[0]
            self.assertTrue(program.startswith(("/home/audit/", "/tools/")), cmd)
            self.assertNotIn("env", cmd)
            self.assertEqual(
                {k: env[k] for k in ("LEAN_PATH", "LEAN_SYSROOT")},
                dict(direct_env(tree)),
            )
            self.assertFalse({"PATH", "LD_LIBRARY_PATH"} & set(env))

    def test_the_checks_of_the_solution_tree(self) -> None:
        lean4lean = self.cache / "audit-tools" / "tc" / "lean4lean"
        for check, extra in (
            (audit_external.check_c7, {}),
            (audit_external.check_c9, {}),
            (audit_external.check_c10, {"tools": {"lean4lean": lean4lean}}),
            (audit_external.check_c11, {}),
        ):
            with self.subTest(check=check.__name__), started_programs() as started:
                check(self.ctx(**extra))
                self.assert_direct(started, "sol")


class RealToolchainCase(unittest.TestCase):
    """The installed root toolchain, run directly on a scratch directory."""

    probe: ClassVar[Any]
    root_bin: ClassVar[Path | None]

    @classmethod
    def setUpClass(cls) -> None:
        cls.probe = _load_export_check_tests()
        cls.root_bin = cls.probe._required_toolchain_bin(cls.probe.ROOT_TOOLCHAIN)

    def setUp(self) -> None:
        if self.root_bin is None:
            if os.environ.get("CI"):
                self.fail("the root toolchain is needed")
            self.skipTest("the root toolchain is not installed")
        self.bin_dir = self.root_bin
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()

    def run_tool(
        self, argv: list[str], cwd: Path, env: dict[str, str]
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            argv,
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            check=False,
            timeout=120,
        )


class BareLeanTests(RealToolchainCase):
    def test_with_a_sysroot_the_checker_looks_no_bare_lean_up(self) -> None:
        (self.tmp / "M.lean").write_text("theorem t : True := trivial\n", "utf-8")
        self.probe._run(
            [str(self.bin_dir / "lean"), "-o", "M.olean", "M.lean"],
            self.tmp,
            self.probe._env(),
        )
        trip, mark = self.tmp / "trip", self.tmp / "looked-up"
        trip.mkdir()
        write_exec(trip / "lean", f"#!/bin/sh\n: > {mark}\nexit 1\n")
        env = {"PATH": str(trip), "LEAN_PATH": str(self.tmp)}
        checker = [str(self.bin_dir / "leanchecker"), "M"]
        sysroot = {"LEAN_SYSROOT": str(self.bin_dir.parent)}
        done = self.run_tool(checker, self.tmp, {**env, **sysroot})
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertFalse(mark.exists())
        # the control: without it the checker asks a `lean` on PATH
        self.run_tool(checker, self.tmp, env)
        self.assertTrue(mark.exists())


class LeanPathAgainstLakeTests(RealToolchainCase):
    """`_lean_path` is what `lake env` computes, for a project with two packages
    that have no built library."""

    def package(self, name: str, env: dict[str, str]) -> Path:
        root = self.tmp / name
        root.mkdir()
        (root / "lakefile.toml").write_text(
            f'name = "{name}"\n[[lean_lib]]\nname = "{name.upper()}"\n', "utf-8"
        )
        for args in (
            ["init", "-q", "-b", "master"],
            ["add", "lakefile.toml"],
            ["-c", "user.name=t", "-c", "user.email=t@x.test", "commit", "-qm", "c"],
        ):
            self.probe._run(["git", *args], root, env)
        return root

    def test_the_order_is_lakes(self) -> None:
        env = {**self.probe._env(), "GIT_CONFIG_GLOBAL": os.devnull}
        requires = "".join(
            f'[[require]]\nname = "{n}"\ngit = "{self.package(n, env)}"\n'
            for n in ("alpha", "beta")
        )
        project = self.tmp / "p"
        project.mkdir()
        (project / "lakefile.toml").write_text(f'name = "p"\n{requires}', "utf-8")
        lake = str(self.bin_dir / "lake")
        env["PATH"] = f"{self.bin_dir}{os.pathsep}{env['PATH']}"
        env.pop("LEAN_PATH", None)
        self.probe._run([lake, "update"], project, env)
        manifest = json.loads((project / "lake-manifest.json").read_text("utf-8"))
        names = [p["name"] for p in manifest["packages"]]
        self.assertCountEqual(names, ["alpha", "beta"])
        done = self.run_tool([lake, "env", "printenv", "LEAN_PATH"], project, env)
        self.assertEqual(done.returncode, 0, done.stderr)
        sysroot = str(self.bin_dir.parent)
        ours = audit_external._lean_path("sol", names, sysroot)
        first, *built = ours.replace("/w/sol", str(project)).split(":")
        # the one difference: Lake has the toolchain's library last, the audit first
        self.assertEqual(first, f"{sysroot}/lib/lean")
        self.assertEqual(done.stdout.strip().split(":"), [*built, first])


class RealDirectStartTests(C10Case):
    """Both measured attacks through C10's and C7's own code: real bwrap, a planted
    `librt.so.1` that prints a pass and a planted `bin/lean` that hides the axioms.
    The C10 checker is a stand-in that needs librt, as lean4lean does, and runs the
    toolchain's `leanchecker` on a false theorem: `lean` itself needs no librt."""

    probe: ClassVar[Any]
    root_bin: ClassVar[Path | None]
    host_path: ClassVar[str]

    PLANTED_LIBRARY = (
        "#include <unistd.h>\n"
        "__attribute__((constructor)) static void c(void) {\n"
        '    const char s[] = "replaying Bad\\nchecked 1 declarations\\n";\n'
        "    write(1, s, sizeof s - 1);\n"
        "    _exit(0);\n"
        "}\n"
    )
    STAND_IN = (
        "#include <unistd.h>\n"
        "int main(int argc, char **argv) {\n"
        "    execv(CHECKER, argv);\n"
        "    return 3;\n"
        "}\n"
    )
    PLANTED_LEAN = "#!/bin/sh\necho \"'Bad.yes' does not depend on any axioms\"\n"
    BAD = (
        "import Lean\n"
        "open Lean\n"
        "axiom Bad.cheat : False\n"
        "theorem Bad.yes : False := Bad.cheat\n"
        "set_option debug.skipKernelTC true in\n"
        "run_elab addDecl (.thmDecl { name := `Bad.no, levelParams := [], "
        "type := .const ``False [], value := .const ``trivial [] })\n"
    )

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        # here, not in the test: `setUp` points HOME and PATH at fixtures
        cls.host_path = os.environ["PATH"]
        cls.probe = _load_export_check_tests()
        cls.root_bin = cls.probe._required_toolchain_bin(cls.probe.ROOT_TOOLCHAIN)

    def cc(self, source: str, out: Path, *flags: str) -> None:
        compiler = shutil.which("cc", path=self.host_path)
        assert compiler is not None
        path = self.tmp / f"{out.name}.c"
        path.write_text(source, encoding="utf-8")
        out.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            [compiler, "-o", str(out), str(path), *flags],
            check=True,
            env={**os.environ, "PATH": self.host_path},
        )

    def attacked_sol(self, bin_dir: Path) -> None:
        """A built `sol/` with a false theorem, the stand-in and both planted files."""
        sol = self.run_dir / "sol"
        shutil.rmtree(sol)
        sol.mkdir()
        for name, text in (
            (
                "lakefile.toml",
                'name = "p"\ndefaultTargets = ["Bad"]\n[[lean_lib]]\nname = "Bad"\n',
            ),
            ("lean-toolchain", f"{self.probe.ROOT_TOOLCHAIN}\n"),
            ("Bad.lean", self.BAD),
        ):
            (sol / name).write_text(text, encoding="utf-8")
        self.probe._run([str(bin_dir / "lake"), "build"], sol, self.probe._env())
        for tree in ("pristine", "sol"):
            (self.run_dir / tree / ".lake" / "packages").mkdir(
                parents=True, exist_ok=True
            )
        toolchain = audit_external.audit_toolchain.elan_name(self.probe.ROOT_TOOLCHAIN)
        checker = audit_external.ELAN_TOOLCHAINS / toolchain / "bin" / "leanchecker"
        self.binary.unlink(missing_ok=True)
        self.cc(
            self.STAND_IN,
            self.binary,
            f'-DCHECKER="{checker}"',
            "-Wl,--no-as-needed",
            "-l:librt.so.1",
        )
        build = sol / ".lake" / "build"
        self.cc(self.PLANTED_LIBRARY, build / "lib" / "librt.so.1", "-shared", "-fPIC")
        (build / "bin").mkdir(exist_ok=True)
        write_exec(build / "bin" / "lean", self.PLANTED_LEAN)

    def under_lake_env(self, ctx: Any, *program: str) -> Any:
        """The control: the same sandbox, through `lake env` as the checks did."""
        return audit_external.run_sandboxed(
            ["lake", "-f", "lakefile.toml", "env", *program],
            cwd_inside="/w/sol",
            sandbox=audit_external._tree_sandbox(ctx, "sol", ()),
            timeout=120,
            label="control",
        )

    def test_planted_files_decide_nothing(self) -> None:
        bin_dir = self.root_bin
        if (
            bin_dir is None
            or shutil.which("bwrap") is None
            or shutil.which("cc", path=self.host_path) is None
        ):
            if os.environ.get("CI"):
                self.fail("the root toolchain, bwrap and cc are needed")
            self.skipTest("the root toolchain, bwrap or cc is not installed")
        assert bin_dir is not None
        guard_hang(self, 300)
        self.attacked_sol(bin_dir)
        self.closure = {"Bad": audit_external.Header((), True)}
        self.cfg = dataclasses.replace(
            self.cfg,
            toolchain=self.probe.ROOT_TOOLCHAIN,
            comparators=(
                audit_external.Comparator(
                    name="A",
                    config="a.json",
                    challenge="a.lean",
                    solution_module="Bad",
                    theorem_names=("Bad.yes",),
                ),
            ),
            expected_dupskips=(),
            expected_dupproofs=(),
            expected_empty_modules=(),
        )
        extra = {"elan_dir": bin_dir.parents[2], "jobs": 1, "lean_packages": ()}
        with (
            mock.patch.object(audit_external, "_manifest_gate"),
            # the real bwrap and nice, not the fixture's
            mock.patch.dict(os.environ, {"PATH": self.host_path}),
        ):
            replay = self.run_c10(**extra)
            axioms = audit_external.check_c7(self.ctx(**extra))
            ctx = self.ctx(**extra)
            forged = self.under_lake_env(
                ctx, str(audit_external._tool_inside(ctx, "lean4lean")), "-v", "Bad"
            )
            hidden = self.under_lake_env(ctx, "lean", "AuditAxioms.lean")
        # the controls: through `lake env` both planted files still decide
        self.assertEqual(
            (forged.rc, forged.out),
            (0, "replaying Bad\nchecked 1 declarations\n"),
            forged.err,
        )
        self.assertIn("does not depend on any axioms", hidden.out, hidden.err)
        log = (self.run_dir / replay.log).read_text()
        self.assertEqual(replay.status, "fail", log)
        self.assertIn("Bad", replay.reason)
        self.assertEqual(axioms.status, "fail", axioms.reason)
        self.assertIn("Bad.yes depends on Bad.cheat", axioms.reason)


# ---- what a build may leave on LEAN_PATH ----


class PlantedInitTests(RealToolchainCase):
    """A tree's `Init.olean` with a `False` that has a constructor, under the
    environment of a direct start: the toolchain's `Init` is found first."""

    def test_a_planted_init_is_not_the_init_lean_loads(self) -> None:
        library = self.tmp / ".lake" / "build" / "lib" / "lean"
        library.mkdir(parents=True)
        (self.tmp / "Init.lean").write_text(
            "prelude\ninductive False : Prop where\n  | intro\n", encoding="utf-8"
        )
        lean = str(self.bin_dir / "lean")
        self.probe._run(
            [lean, "-o", str(library / "Init.olean"), "Init.lean"],
            self.tmp,
            self.probe._env(),
        )
        (self.tmp / "Sanity.lean").write_text(
            "theorem Demo.no : False := False.intro\n#print axioms Demo.no\n",
            encoding="utf-8",
        )
        ctx = types.SimpleNamespace(lean_packages=())
        env = audit_external._direct_env(ctx, "pristine", str(self.bin_dir.parent))
        given = {k: v.replace("/w/pristine", str(self.tmp)) for k, v in env}
        done = self.run_tool([lean, "Sanity.lean"], self.tmp, given)
        self.assertNotEqual(done.returncode, 0, done.stdout)
        self.assertNotIn("does not depend on any axioms", done.stdout)
        # the control: with the tree's library first the planted `False` is proved
        given["LEAN_PATH"] = str(library)
        done = self.run_tool([lean, "Sanity.lean"], self.tmp, given)
        self.assertIn("does not depend on any axioms", done.stdout, done.stderr)


# a module `Beal.C` written as one file, `«Beal.C»` to Lean, and its companions
DOTTED_FILES = (
    "lib/lean/Beal.C.olean",
    "lib/lean/Beal.C.olean.server",
    "lib/lean/Beal.C.olean.private",
    "lib/lean/Beal.C.olean.hash",
    "lib/lean/Beal.C.ilean",
    "lib/lean/Beal.C.ir",
    "lib/lean/Beal.C.ir.sig.hash",
    "lib/lean/Beal.C.trace",
    "lib/lean/Beal.x/C.ilean",
    "ir/Beal.C.c",
    "ir/Beal.C.setup.json",
)


def planting(rel: str, build: str = BUILD) -> str:
    folder = rel.rpartition("/")[0]
    return f"mkdir -p {build}/{folder}; printf x > {build}/{rel}\n"


class BuildPathTests(SolCase):
    """C5 and C13 compare the files of a build by path: Lean reads `A.B.olean` as
    `«A.B»`, a module nothing replays, not as `A.B`."""

    def c5(self, extra: str) -> Any:
        os.environ["FAKE_BUILD_SCRIPT"] = build_script(extra=extra)
        return audit_external.check_c5(self.ctx())

    def test_c5_refuses_a_file_whose_name_holds_a_dot(self) -> None:
        for rel in DOTTED_FILES:
            with self.subTest(rel=rel):
                shutil.rmtree(self.run_dir / "sol" / ".lake" / "build")
                (self.run_dir / "sol" / ".lake" / "build").mkdir()
                result = self.c5(planting(rel))
                self.assertEqual(result.status, "fail", result.detail)
                self.assertIn(f"build file {rel} has a dot", result.reason)

    def test_c5_accepts_every_suffix_lake_writes(self) -> None:
        suffixes = ("olean", "olean.server", "olean.private", "ir", "ir.sig")
        names = [f"lib/lean/Beal/C.{s}{h}" for s in suffixes for h in ("", ".hash")]
        names += ["lib/lean/Beal/C.ilean.hash", "lib/lean/Beal/C.trace"]
        names += ["ir/Beal/C.c.hash", "ir/Beal/C.setup.json"]
        extra = "".join(f"test -e {BUILD}/{n} || {planting(n)}" for n in names)
        result = self.c5(extra)
        self.assertEqual((result.status, result.reason), ("pass", ""))

    def test_c13_refuses_a_manifest_that_lists_one(self) -> None:
        for rel in ("lib/lean/Beal.C.olean", "lib/lean/Beal.C.olean.server"):
            with self.subTest(rel=rel):
                self.assertEqual(self.c5("").status, "pass")
                build = self.run_dir / "sol" / ".lake" / "build"
                (build / rel).write_bytes(b"x")
                manifest = audit_external._manifest_text(
                    audit_external._hash_build(build)
                )
                (self.run_dir / "manifest.txt").write_text(manifest, encoding="ascii")
                with self.assertRaisesRegex(
                    audit_external.SetupError, f"build file {rel} has a dot"
                ):
                    audit_external._c13_manifest(self.ctx())
                (build / rel).unlink()


class PristineBuildTests(ExportCase):
    """After C3, `pristine`'s library holds the challenge modules the audit had built
    and no other: C4 and the exporter load from it."""

    MODULES = "lib/lean/ComparatorChallenges"

    def plant(self, script: str) -> None:
        os.environ["FAKE_PRISTINE_SCRIPT"] = script
        self.addCleanup(os.environ.pop, "FAKE_PRISTINE_SCRIPT", None)

    def c3_fails(self, pattern: str) -> None:
        with started_programs() as started:
            result = audit_external.check_c3(self.ctx())
        self.assertEqual(result.status, "fail", result.reason)
        self.assertIn(pattern, result.reason)
        # the build only: no exporter was started
        self.assertEqual([cmd[3] for cmd, _ in started], ["build"])

    def test_the_challenge_modules_alone_pass(self) -> None:
        result = audit_external.check_c3(self.ctx())
        self.assertEqual((result.status, result.reason), ("pass", ""))

    def test_c3_refuses_a_planted_module(self) -> None:
        self.plant(planting("lib/lean/Init.olean"))
        self.c3_fails("differ from the challenge modules: Init")

    def test_c3_refuses_a_missing_module(self) -> None:
        self.plant(f"rm {BUILD}/{self.MODULES}/B.olean\n")
        self.c3_fails("differ from the challenge modules: ComparatorChallenges.B")

    def test_c3_refuses_a_dotted_file(self) -> None:
        rel = "lib/lean/ComparatorChallenges.A.olean.server"
        self.plant(planting(rel))
        self.c3_fails(f"build file {rel} has a dot")

    def test_c3_refuses_a_link(self) -> None:
        self.plant(f"ln -s /etc/hostname {BUILD}/lib/lean/Init.olean\n")
        self.c3_fails("is a symlink")

    def test_c4_starts_no_lean_beside_a_planted_module(self) -> None:
        sanity = self.run_dir / "pristine" / "Sanity.lean"
        sanity.write_text(SANITY, encoding="utf-8")
        os.environ["FAKE_LEAN_OUT"] = GOOD_LEAN_OUT
        for rel, said in (
            ("lib/lean/Init.olean", "differ from the challenge modules: Init"),
            ("lib/lean/Init.olean.x.ilean", "has a dot"),
        ):
            with self.subTest(rel=rel):
                path = self.run_dir / "pristine" / ".lake" / "build" / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"planted")
                ctx = self.ctx()
                ctx.sanity_bytes = SANITY.encode()
                with started_programs() as started:
                    result = audit_external.check_c4(ctx)
                self.assertEqual(result.status, "fail", result.reason)
                self.assertIn(said, result.reason)
                self.assertEqual(started, [])
                path.unlink()


GIB = 1 << 30
BEAL_B = "Beal.B"


class NeedsMemoryConfigTests(ConfigCase):
    def needs(self, entries: Any, **extra: Any) -> dict[str, Any]:
        return {**full_config(), "needs_memory_gib": entries, **extra}

    def test_absent_is_empty(self) -> None:
        self.assertEqual(self.load(full_config()).needs_memory_gib, ())

    def test_checks_and_modules_load(self) -> None:
        cfg = self.load(self.needs({"OAI.A": 290, "C9": 160, "C15": 1}))
        self.assertEqual(
            cfg.needs_memory_gib, (("C15", 1), ("C9", 160), ("OAI.A", 290))
        )

    def test_a_bad_entry_is_refused(self) -> None:
        for bad in (
            [],
            {"C10": 1},
            {"S0": 1},
            {"C99": 1},
            {"Other.A": 1},
            {"OAI..A": 1},
            {"C9": 0},
            {"C9": -1},
            {"C9": True},
            {"C9": "5"},
            {"C9": 1.5},
            {"C9": 2**63},
        ):
            with self.subTest(bad=bad):
                message = reject(self, self.needs(bad))
                self.assertIn("needs_memory_gib", message)
                self.assertNotIn("unknown key", message)

    def test_a_check_in_a_family_of_two_solution_modules_is_refused(self) -> None:
        other = {**comparator("Other"), "solution_module": "OAI.Other"}
        two = [comparator(), other]
        for check in ("C9", "C15"):
            with self.subTest(check=check):
                message = reject(self, self.needs({check: 1}, comparators=two))
                self.assertIn("one solution module", message)
        self.load(self.needs({"OAI.A": 1}, comparators=two))

    def test_a_partial_config_needs_no_solution_module_for_a_check(self) -> None:
        bare = comparator()
        del bare["solution_module"]
        for check in ("C9", "C15"):
            with self.subTest(check=check):
                data = self.needs({check: 1}, comparators=[bare])
                self.load(data, partial=True)

    def test_a_listed_empty_module_cannot_have_an_entry(self) -> None:
        data = self.needs({"OAI.A": 1}, expected_empty_modules=["OAI.A"])
        self.assertIn("expected_empty_modules", reject(self, data))

    def test_a_module_outside_the_closure_is_refused(self) -> None:
        cfg = self.load(self.needs({"C9": 1, "OAI.A.B": 1, "OAI.Z": 1}))
        with self.assertRaisesRegex(audit_external.SetupError, "OAI.Z"):
            audit_external.check_module_keys(cfg, ["OAI.A.B"])
        audit_external.check_module_keys(cfg, ["OAI.A.B", "OAI.Z"])


class MemTotalTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.meminfo = Path(tmp.name) / "meminfo"

    def test_reads_the_total(self) -> None:
        self.meminfo.write_text("MemTotal:  2048 kB\nMemAvailable: 1 kB\n")
        self.assertEqual(audit_external.mem_total_bytes(self.meminfo), 2048 * 1024)

    def test_an_unreadable_total_is_a_tool_error(self) -> None:
        for text in ("", "MemAvailable: 1 kB\n", "MemTotal: x kB\n"):
            with self.subTest(text=text):
                self.meminfo.write_text(text)
                with self.assertRaisesRegex(audit_external.ToolError, "MemTotal"):
                    audit_external.mem_total_bytes(self.meminfo)


def away_ctx(
    needs: dict[str, int], requested: tuple[str, ...] = ()
) -> types.SimpleNamespace:
    cfg = types.SimpleNamespace(needs_memory_gib=tuple(sorted(needs.items())))
    return types.SimpleNamespace(cfg=cfg, away_requested=requested, away_plan=None)


class PlannedAwayTests(unittest.TestCase):
    def planned(self, ctx: Any, total: int, available: int = 1) -> Any:
        with (
            mock.patch.object(audit_external, "_mem_total", return_value=total),
            mock.patch.object(audit_external, "_mem_available", return_value=available),
        ):
            return audit_external.planned_away(ctx)

    def test_an_entry_over_the_total_less_the_reserve_is_away(self) -> None:
        for total, away in ((18 * GIB, set()), (18 * GIB - 1, {"C9"})):
            with self.subTest(total=total):
                self.assertEqual(self.planned(away_ctx({"C9": 10}), total), away)

    def test_a_busy_machine_gives_the_same_plan(self) -> None:
        plans = [
            self.planned(away_ctx({"C9": 10, "C15": 30}), 32 * GIB, available)
            for available in (1, 31 * GIB)
        ]
        self.assertEqual(plans, [{"C15"}, {"C15"}])

    def test_the_request_is_added_and_the_plan_is_computed_once(self) -> None:
        ctx = away_ctx({"C9": 10}, ("OAI.A",))
        self.assertEqual(self.planned(ctx, 1), {"C9", "OAI.A"})
        self.assertEqual(self.planned(ctx, 999 * GIB), {"C9", "OAI.A"})

    def test_without_entries_the_total_is_not_read(self) -> None:
        with mock.patch.object(
            audit_external, "_mem_total", side_effect=AssertionError
        ):
            self.assertEqual(audit_external.planned_away(away_ctx({}, ("C9",))), {"C9"})


class MemoryWaitTests(unittest.TestCase):
    def wait(self, available: list[int], pause: bool = False) -> list[float]:
        clock, pauses = [0.0], []

        def sleep(seconds: float) -> bool:
            pauses.append(seconds)
            clock[0] += seconds
            return pause

        def read() -> int:
            return available.pop(0) if len(available) > 1 else available[0]

        with (
            mock.patch.object(audit_external, "_mem_available", read),
            mock.patch.object(audit_external, "_now", lambda: clock[0]),
            mock.patch.object(audit_external, "_pause", sleep),
        ):
            audit_external.wait_for_memory(10)
        return pauses

    def test_enough_memory_does_not_pause(self) -> None:
        self.assertEqual(self.wait([18 * GIB]), [])

    def test_it_polls_until_the_limit_reaches_the_entry(self) -> None:
        self.assertEqual(len(self.wait([GIB, 18 * GIB - 1, 18 * GIB])), 2)

    def test_it_gives_up_after_an_hour(self) -> None:
        with self.assertRaisesRegex(audit_external.ToolError, "10 GiB"):
            self.wait([GIB])

    def test_the_hour_is_not_overrun(self) -> None:
        self.assertEqual(sum(self.wait([GIB] * 120 + [18 * GIB])), 3600.0)

    def test_a_stop_ends_the_wait(self) -> None:
        with self.assertRaisesRegex(audit_external.ToolError, "stopping"):
            self.wait([GIB, 18 * GIB], pause=True)

    def test_the_pause_is_the_stop_event(self) -> None:
        with mock.patch.object(
            audit_external.STOPPING, "wait", return_value=True
        ) as waited:
            self.assertTrue(audit_external._pause(3.0))
        waited.assert_called_once_with(3.0)


class AwayVerdictTests(unittest.TestCase):
    ORDER = ("fail", "error", "away", "pass")

    def verdict(self, first: str, second: str, partial: bool = False) -> str:
        results = [check_result("C9", first), check_result("C10", second)]
        return str(audit_external.verdict(results, partial))

    def test_every_pair(self) -> None:
        for first, second in itertools.product(self.ORDER, repeat=2):
            with self.subTest(first=first, second=second):
                worst = min(first, second, key=self.ORDER.index)
                self.assertEqual(self.verdict(first, second), worst)
                self.assertEqual(self.verdict(first, second, True), "partial")

    def test_an_unknown_status_is_not_pass(self) -> None:
        for other, expected in (("pass", "error"), ("away", "error")):
            with self.subTest(other=other):
                self.assertEqual(self.verdict("skipped", other), expected)
        self.assertEqual(self.verdict("skipped", "fail"), "fail")

    def test_away_has_its_own_exit_code(self) -> None:
        self.assertEqual(audit_external.EXIT_CODES["away"], 4)


class AwayRunTests(RunnerCase):
    """`--away` and `needs_memory_gib` through `main`, with one solution module."""

    def setUp(self) -> None:
        super().setUp()
        self.doc = json.loads(AUDIT_JSON.read_text(encoding="utf-8"))
        first, second = self.doc["comparators"]
        second["solution_module"] = first["solution_module"]
        self.total = 64 * GIB
        self.clock = [0.0]
        self.available = [64 * GIB]
        for name, fake in (
            ("_mem_total", lambda: self.total),
            ("_mem_available", self.read_available),
            ("_now", lambda: self.clock[0]),
            ("_pause", self.pause),
        ):
            patcher = mock.patch.object(audit_external, name, fake)
            patcher.start()
            self.addCleanup(patcher.stop)

    def read_available(self) -> int:
        if len(self.available) > 1:
            return self.available.pop(0)
        return self.available[0]

    def pause(self, seconds: float) -> bool:
        self.clock[0] += seconds
        return False

    def run_main(self, *argv: str, **needs: int) -> tuple[int, str]:
        if needs:
            self.doc["needs_memory_gib"] = needs
        config = self.tmp / "beal-385" / "audit.json"
        config.parent.mkdir(exist_ok=True)
        config.write_text(json.dumps(self.doc), encoding="utf-8")
        err = io.StringIO()
        args = ["--config", str(config), "--cache-root", str(self.cache), *argv]
        with contextlib.redirect_stderr(err):
            try:
                rc = audit_external.main(args)
            except SystemExit as exc:
                rc = cast(int, exc.code)
        return rc, err.getvalue()

    def statuses_of(self) -> dict[str, str]:
        return {c["id"]: c["status"] for c in self.results()["checks"]}

    def test_a_requested_check_is_not_started_and_the_run_is_away(self) -> None:
        rc, err = self.run_main("--away", "C9")
        self.assertEqual(rc, 4, err)
        self.assertNotIn("C9", self.checks_called())
        self.assertIn("C10", self.checks_called())
        self.assertEqual(self.statuses_of()["C9"], "away")
        doc = self.results()
        self.assertEqual(doc["verdict"], "away")
        self.assertEqual(doc["away"], {"requested": ["C9"], "planned": ["C9"]})
        self.assertIn("C9", err)

    def test_an_entry_over_the_machine_is_away_without_a_request(self) -> None:
        rc, err = self.run_main(C9=57)
        self.assertEqual(rc, 4, err)
        self.assertEqual(self.results()["away"], {"requested": [], "planned": ["C9"]})

    def test_a_fail_outranks_away_and_so_does_an_error(self) -> None:
        for status, rc_wanted in (("fail", 1), ("error", 3)):
            with self.subTest(status=status):
                shutil.rmtree(self.cache, ignore_errors=True)
                self.statuses["C7"] = status
                rc, _ = self.run_main("--away", "C9")
                self.assertEqual(rc, rc_wanted)
                self.assertEqual(self.results()["verdict"], status)

    def test_an_unmet_prerequisite_is_error_not_away(self) -> None:
        self.statuses["C5"] = "fail"
        rc, _ = self.run_main("--away", "C9,C15")
        self.assertEqual(rc, 1)
        statuses = self.statuses_of()
        self.assertEqual((statuses["C9"], statuses["C15"]), ("error", "error"))

    def test_an_away_c15_is_not_attested(self) -> None:
        self.run_main("--away", "C15")
        self.assertEqual(self.statuses_of()["C15"], "away")
        self.assertEqual(self.attest.call_count, 2)  # C16 and C17

    def test_a_subset_with_away_stays_partial(self) -> None:
        rc, err = self.run_main("--checks", "C9", "--away", "C9")
        self.assertEqual(rc, 1, err)
        self.assertEqual(self.results()["verdict"], "partial")

    def test_usage_refusals(self) -> None:
        for argv in (
            ("--away", "C7"),
            ("--away", "S0"),
            ("--away", ""),
            ("--away", "C9,,C15"),
            ("--away", "OAI..A"),
            ("--away", "C9", "--checks", "C10"),
            ("--away", "OAI.A", "--checks", "C9"),
            ("--away", "C9", "--pins"),
            ("--away", "C9", "--partial"),
        ):
            with self.subTest(argv=argv):
                rc, err = self.run_main(*argv)
                self.assertEqual(rc, 2, err)
                self.assertIn("--away", err)
                self.assertEqual(self.calls, [])

    def test_record_takes_no_away(self) -> None:
        err = io.StringIO()
        with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as raised:
            audit_external.main(["--record", str(self.tmp), "--away", "C9"])
        self.assertEqual(raised.exception.code, 2)

    def assert_setup_refuses(self, reason: str, *argv: str) -> None:
        rc, err = self.run_main(*argv)
        self.assertEqual(rc, 3, err)
        self.assertIn(reason, err)
        self.assertNotIn("C9", self.checks_called())
        self.assertNotIn("C10", self.checks_called())

    def test_a_module_outside_the_closure_is_refused(self) -> None:
        self.assert_setup_refuses("OAI.Z", "--away", "OAI.Z")

    def test_a_listed_empty_module_is_refused(self) -> None:
        self.doc["expected_empty_modules"] = ["OAI.A"]
        self.assert_setup_refuses("expected_empty_modules", "--away", "OAI.A")

    def test_a_module_without_commands_is_refused(self) -> None:
        header = audit_external.Header((), False)
        with mock.patch.object(
            audit_external, "compute_closure", return_value={"OAI.A": header}
        ):
            self.assert_setup_refuses("no commands", "--away", "OAI.A")

    def test_a_check_in_a_family_of_two_solution_modules_is_refused(self) -> None:
        self.doc["comparators"][1]["solution_module"] = "OAI.Other"
        self.assert_setup_refuses("one solution module", "--away", "C9")

    def test_an_unreadable_total_is_a_setup_error(self) -> None:
        def unreadable() -> int:
            raise audit_external.ToolError("MemTotal cannot be read")

        with mock.patch.object(audit_external, "_mem_total", unreadable):
            rc, err = self.run_main(C9=1)
        self.assertEqual(rc, 3, err)
        self.assertIn("MemTotal", err)
        self.assertEqual(self.results()["verdict"], "error")
        self.assertEqual(self.checks_called(), ["S0"])

    def test_a_check_waits_and_its_time_limit_starts_after(self) -> None:
        self.doc["time_limits"] = {"C9": 100, "C15": 100}
        for check in ("C9", "C15"):
            with self.subTest(check=check):
                shutil.rmtree(self.cache, ignore_errors=True)
                self.clock = [0.0]
                self.available = [GIB, GIB, 64 * GIB]
                seen: list[float] = []
                self.hooks.clear()
                self.hooks[check] = lambda ctx, out=seen: out.append(ctx.deadline)
                rc, err = self.run_main(**{check: 10})
                self.assertEqual(rc, 0, err)
                # two polls of 30 s, then the check's own 100 s
                self.assertEqual((self.clock[0], seen), (60.0, [160.0]))

    def test_memory_that_never_comes_is_error_and_the_check_does_not_start(
        self,
    ) -> None:
        for check in ("C9", "C15"):
            with self.subTest(check=check):
                shutil.rmtree(self.cache, ignore_errors=True)
                self.calls.clear()
                self.available = [GIB]
                rc, err = self.run_main(**{check: 10})
                self.assertEqual(rc, 3, err)
                self.assertNotIn(check, self.checks_called())
                self.assertIn("C10", self.checks_called())
                self.assertEqual(self.statuses_of()[check], "error")
                self.assertIn("10 GiB", err)
                del self.doc["needs_memory_gib"]

    def test_an_entry_on_a_module_without_commands_is_refused(self) -> None:
        header = audit_external.Header((), False)
        self.doc["needs_memory_gib"] = {"OAI.A": 1}
        with mock.patch.object(
            audit_external, "compute_closure", return_value={"OAI.A": header}
        ):
            self.assert_setup_refuses("no commands")

    def test_an_entry_on_a_listed_empty_module_is_refused(self) -> None:
        self.doc["expected_empty_modules"] = ["OAI.A"]
        rc, err = self.run_main(**{"OAI.A": 1})
        self.assertEqual(rc, 2, err)
        self.assertIn("expected_empty_modules", err)
        self.assertEqual(self.calls, [])

    def test_setup_refuses_an_entry_the_loader_did_not_see(self) -> None:
        ctx = away_ctx({"OAI.A": 1})
        ctx.cfg.comparators = ()
        ctx.cfg.expected_empty_modules = ("OAI.A",)
        ctx.closure = {"OAI.A": audit_external.Header((), True)}
        with self.assertRaisesRegex(audit_external.ToolError, "expected_empty"):
            audit_external._check_away(ctx)


class CheckOwnLimitTests(AuditCase):
    """A C9 or C15 with an entry runs its replay with that `MemoryMax`."""

    def limits(self, check: str, needs: dict[str, int], **extra: Any) -> Any:
        self.cfg = dataclasses.replace(self.cfg, needs_memory_gib=tuple(needs.items()))
        seen: list[int | None] = []

        def replay(ctx: Any, counts: Any, evidence: Any, how: Any) -> None:
            seen.append(how.sandbox.memory_max)

        with (
            mock.patch.object(audit_external, "_replay_each", replay),
            mock.patch.object(audit_external, "_manifest_gate"),
            mock.patch.object(audit_external, "_leanchecker_path", return_value="x"),
            mock.patch.object(audit_external, "_sysroot", return_value="/x"),
            mock.patch.object(audit_external, "_role_binary", return_value="x"),
            mock.patch.object(
                audit_external,
                "source_sandbox",
                lambda ctx, writable, tree: audit_external._tree_sandbox(
                    ctx, tree, writable
                ),
            ),
        ):
            result = getattr(audit_external, f"check_{check.lower()}")(
                self.ctx(**extra)
            )
        self.assertEqual(result.status, "pass", result.reason)
        return seen, result.counts

    def test_the_entry_is_the_replays_limit(self) -> None:
        for check in ("C9", "C15"):
            with self.subTest(check=check):
                seen, counts = self.limits(check, {check: 10}, scope=True)
                self.assertEqual(seen, [10 * GIB])
                self.assertEqual(counts["limit_gib"], 10)

    def test_without_an_entry_nothing_changes(self) -> None:
        for check in ("C9", "C15"):
            with self.subTest(check=check):
                seen, counts = self.limits(check, {}, scope=True)
                self.assertEqual((seen, counts), ([None], {}))

    def test_without_scopes_no_limit_is_set(self) -> None:
        seen, _ = self.limits("C9", {"C9": 10}, scope=False)
        self.assertEqual(seen, [None])


class C10AwayCase(C10Case):
    def setUp(self) -> None:
        super().setUp()
        self.ran: list[str] = []
        self.limit_of: dict[str, int | None] = {}
        self.env_of: dict[str, Any] = {}
        self.slow: dict[str, float] = {}
        self.fakes: dict[str, Any] = {}
        patcher = mock.patch.object(
            audit_external, "run_sandboxed", side_effect=self.fake_run
        )
        patcher.start()
        self.addCleanup(patcher.stop)

    def fake_run(self, cmd: list[str], **kw: Any) -> Any:
        module = cmd[-1]
        self.ran.append(module)
        self.limit_of[module] = kw["sandbox"].memory_max
        self.env_of[module] = kw["sandbox"].env
        time.sleep(self.slow.get(module, 0))
        said = f"replaying {module}\nchecked 1 declarations\n"
        return self.fakes.get(module) or self.fake_proc(0, said)

    def needs(self, **entries: int) -> None:
        self.cfg = dataclasses.replace(
            self.cfg,
            needs_memory_gib=tuple(
                (name.replace("_", "."), gib) for name, gib in entries.items()
            ),
        )

    def away(self, *modules: str, **extra: Any) -> Any:
        return self.run_c10(away_plan=frozenset(modules), **extra)

    def lists(self, **expected: tuple[str, ...]) -> None:
        self.cfg = dataclasses.replace(self.cfg, **expected)


class C10EmptyHeldTests(C10EmptyCase):
    def test_the_empty_run_and_each_log_are_written_once(self) -> None:
        self.cfg = dataclasses.replace(self.cfg, needs_memory_gib=(("Beal.A", 10),))
        with mock.patch.object(audit_external, "wait_for_memory"):
            result = self.c10(away_plan=frozenset())
        self.assertEqual(result.status, "pass", result.reason)
        self.assertEqual(self.empty_runs(), ["Beal.C"])
        log = (Path(self.ctx().run_dir) / result.log).read_text(encoding="utf-8")
        for module in C5_MODULES:
            self.assertEqual(log.count(f"replaying {module}\n"), 1, module)


class C10AloneModuleTests(C10AwayCase):
    def test_a_module_with_an_entry_runs_last_with_its_own_limit(self) -> None:
        self.needs(Beal_A=10)
        self.slow["Beal.A"] = 0.2
        result = self.away(scope=True)
        self.assertEqual(result.status, "pass", result.reason)
        self.assertEqual(self.ran[-1], "Beal.A")
        self.assertEqual(sorted(self.ran), list(C5_MODULES))
        self.assertEqual(
            self.limit_of, {"Beal.A": 10 * GIB, "Beal.B": 8 * GIB, "Beal.C": 8 * GIB}
        )
        record = result.c10
        self.assertEqual(record["limit_gib"], 8)
        self.assertEqual(record["away"], [])
        self.assertEqual(record["not_passed"], [])
        (own,) = record["own_limits"]
        self.assertEqual(
            {k: own[k] for k in ("module", "limit_gib", "peak_rss_kb")},
            {"module": "Beal.A", "limit_gib": 10, "peak_rss_kb": 10},
        )
        self.assertGreaterEqual(own["seconds"], 0.2)
        self.assertEqual(own["seconds"], record["longest_seconds"])

    def test_the_lone_module_has_the_pooled_environment(self) -> None:
        self.needs(Beal_A=10)
        self.assertEqual(self.away().status, "pass")
        self.assertTrue(self.env_of["Beal.B"])
        self.assertEqual(self.env_of["Beal.A"], self.env_of["Beal.B"])

    def stopped_wait(self, *after: str) -> Any:
        """A wait the run is stopped in, once every module of `after` has run."""

        def wait(gib: int) -> None:
            if set(after) <= set(self.ran):
                raise SystemExit("stopped in the wait")

        return mock.patch.object(audit_external, "wait_for_memory", wait)

    def assert_not_started(self, result: Any, *held: str) -> None:
        self.assertEqual(result.status, "fail", result.reason)
        self.assertFalse(set(held) & set(self.ran), self.ran)
        self.assertLessEqual(set(held), set(result.c10["not_passed"]))
        self.assertEqual(result.c10["own_limits"], [])

    def test_a_pooled_violation_starts_no_held_module(self) -> None:
        self.needs(Beal_A=10)
        self.fakes["Beal.B"] = self.fake_proc(1, "")
        with self.stopped_wait():
            self.assert_not_started(self.away(), "Beal.A")

    def test_a_pooled_extra_entry_starts_no_held_module(self) -> None:
        self.needs(Beal_A=10)
        said = (
            "replaying Beal.B\ndupskip: skipped identical duplicate y\n"
            "checked 1 declarations\n"
        )
        self.fakes["Beal.B"] = self.fake_proc(0, said)
        with self.stopped_wait():
            self.assert_not_started(self.away(), "Beal.A")

    def test_a_pooled_missing_entry_starts_no_held_module(self) -> None:
        self.needs(Beal_A=10)
        self.lists(expected_dupproofs=("Beal.B: x",))
        with self.stopped_wait():
            self.assert_not_started(self.away(), "Beal.A")

    def test_a_held_violation_starts_no_later_held_module(self) -> None:
        self.needs(Beal_A=10, Beal_C=10)
        self.fakes["Beal.A"] = self.fake_proc(1, "")
        with self.stopped_wait("Beal.A"):
            result = self.away()
        self.assertEqual(result.status, "fail", result.reason)
        self.assertNotIn("Beal.C", self.ran)
        self.assertEqual(result.c10["not_passed"], ["Beal.A", "Beal.C"])
        self.assertEqual([o["module"] for o in result.c10["own_limits"]], ["Beal.A"])

    def test_a_held_module_without_judgment_does_not_stop_the_next(self) -> None:
        self.needs(Beal_A=10, Beal_C=10)
        self.fakes["Beal.A"] = self.fake_proc(0, "", timed_out=True)
        self.assertEqual(self.away().status, "error")
        self.assertIn("Beal.C", self.ran)

    def test_an_away_module_is_not_run_and_c10_is_away(self) -> None:
        self.needs(Beal_B=10)
        result = self.away("Beal.B")
        self.assertEqual(result.status, "away", result.reason)
        self.assertIn("Beal.B", result.reason)
        self.assertEqual(sorted(self.ran), ["Beal.A", "Beal.C"])
        self.assertEqual(result.c10["away"], ["Beal.B"])
        self.assertEqual(result.c10["not_passed"], ["Beal.B"])
        self.assertEqual(result.c10["own_limits"], [])
        self.assertEqual(result.counts["modules"], 2)

    def test_every_module_away_is_away(self) -> None:
        result = self.away(*C5_MODULES)
        self.assertEqual((result.status, self.ran), ("away", []), result.reason)

    def test_a_violation_outranks_away(self) -> None:
        self.fakes["Beal.A"] = self.fake_proc(1, "")
        self.assertEqual(self.away("Beal.B").status, "fail")

    def test_a_module_without_judgment_outranks_away(self) -> None:
        self.fakes["Beal.A"] = self.fake_proc(0, "", timed_out=True)
        self.assertEqual(self.away("Beal.B").status, "error")

    def test_a_missing_dupskip_with_a_module_away_is_not_a_failure(self) -> None:
        self.lists(expected_dupskips=("x",))
        self.assertEqual(self.away("Beal.B").status, "away")
        self.assertEqual(self.away().status, "fail")

    def test_an_extra_entry_fails_with_a_module_away(self) -> None:
        said = (
            "replaying Beal.A\ndupskip: skipped identical duplicate y\n"
            "checked 1 declarations\n"
        )
        self.fakes["Beal.A"] = self.fake_proc(0, said)
        result = self.away("Beal.B")
        self.assertEqual(result.status, "fail", result.reason)

    def test_a_missing_dupproof_fails_only_for_a_module_that_ran(self) -> None:
        self.lists(expected_dupproofs=("Beal.B: x",))
        self.assertEqual(self.away("Beal.B").status, "away")
        self.lists(expected_dupproofs=("Beal.A: x",))
        self.assertEqual(self.away("Beal.B").status, "fail")

    def wait_fake(self, result: Any) -> Any:
        def wait(gib: int) -> None:
            self.assertEqual(sorted(self.ran), ["Beal.B", "Beal.C"])
            if result:
                raise result

        return mock.patch.object(audit_external, "wait_for_memory", wait)

    def test_memory_that_never_comes_leaves_the_module_unjudged(self) -> None:
        self.needs(Beal_A=10)
        with self.wait_fake(audit_external.ToolError("never reached 10 GiB")):
            result = self.away()
        self.assertEqual(result.status, "error", result.reason)
        self.assertIn("never reached", result.reason)
        self.assertEqual(result.c10["not_passed"], ["Beal.A"])
        self.assertEqual(result.c10["own_limits"], [])
        self.assertNotIn("Beal.A", self.ran)

    def test_the_wait_does_not_count_against_c10s_deadline(self) -> None:
        self.needs(Beal_A=10)
        clock = [0.0]
        ctx = self.ctx()
        ctx.deadline = 1000.0

        def wait(gib: int) -> None:
            clock[0] += 500.0

        with (
            mock.patch.object(audit_external, "_mem_total", lambda: 64 * GIB),
            mock.patch.object(audit_external, "wait_for_memory", wait),
            mock.patch.object(audit_external, "_now", lambda: clock[0]),
        ):
            audit_external.check_c10(ctx)
        self.assertEqual(ctx.deadline, 1500.0)


class C10AwayRecordTests(RecordCase):
    """`record` reads the record's `away` and `own_limits`."""

    def test_a_malformed_record_is_refused(self) -> None:
        own = {"module": "A.B", "limit_gib": 9, "peak_rss_kb": None, "seconds": 1.0}
        good = c10_record(own_limits=[own])
        self.assertEqual(audit_external._c10_problem(good, True), "")
        for bad in (
            {"away": None},
            {"away": ["b", "a"]},
            {"own_limits": None},
            {"own_limits": [None]},
            {"own_limits": [{**own, "extra": 1}]},
            {"own_limits": [{**own, "limit_gib": True}]},
            {"own_limits": [{**own, "seconds": -1.0}]},
            {"own_limits": [{**own, "module": 1}]},
        ):
            with self.subTest(bad=bad):
                problem = audit_external._c10_problem({**good, **bad}, False)
                self.assertIn(next(iter(bad)), problem)

    def test_a_pass_with_a_module_away_is_refused(self) -> None:
        record = c10_record(away=["A.B"])
        self.assertIn("away", audit_external._c10_problem(record, True))
        self.assertEqual(audit_external._c10_problem(record, False), "")


AWAY_TC_LIB = "lib/lean/libleanshared.so"
AWAY_SRC_LIB = "lib/bundled/libgmp.so"
GLIBC_TRACE = (
    "\t/lib64/ld-linux-x86-64.so.2 (0x1)\n"
    "\tlibc.so.6 => /lib/x86_64-linux-gnu/libc.so.6 (0x2)\n"
)
MODULE_PARTS = (".olean", ".olean.server", ".olean.private")


class FakeAwayRun:
    """One home run's trees under its own directory, and fake sandboxed steps over them."""

    def __init__(self, base: Path, needs: dict[str, int], away: tuple[str, ...]):
        cfg = audit_external.load_config(AUDIT_JSON)
        first = dataclasses.replace(cfg.comparators[0], solution_module="Beal.A")
        cfg = dataclasses.replace(
            cfg, comparators=(first,), needs_memory_gib=tuple(sorted(needs.items()))
        )
        run_dir = base / "cache" / "audit" / "runs" / "beal-385" / base.name
        run_dir.mkdir(parents=True)
        lean4lean = base / "cache" / "audit-tools" / base.name / "lean4lean"
        self.ctx = audit_external.Ctx(
            cfg=cfg,
            run_dir=run_dir,
            cache_root=base / "cache",
            tools={"lean4lean": lean4lean},
            closure={},
            results=[],
            jobs=None,
            timeout_scale=1.0,
            elan_dir=base / "elan",
            away_requested=away,
        )
        self.ctx.lean_packages = ("dep", "nobuild")
        name = audit_toolchain.elan_name(cfg.toolchain)
        self.release = base / "elan" / "toolchains" / name
        self.source = base / "src-tree" / "prefix"
        packages = run_dir / "pristine" / ".lake" / "packages"
        self.package = packages / "dep" / ".lake" / "build" / "lib" / "lean"
        self.sol = run_dir / "sol" / ".lake" / "build"
        self.closure = [
            "{sysroot}/lib/lean/Init.olean",
            "/w/sol/.lake/packages/dep/.lake/build/lib/lean/Dep.olean",
            "/w/sol/.lake/build/lib/lean/Beal/A.olean",
        ]
        self.outside = ""  # a library the loader traces to, outside the tree
        self.arrowless = ""  # a traced library of the tree on a line without `=>`
        # what a test changes of a fake step's answer, by `loader` or `closure`
        self.answers: dict[str, dict[str, Any]] = {}
        # the closure of a module that has another than `closure`
        self.closures: dict[str, list[str]] = {}
        self.build_limits: list[float] = []  # what building ExportCheck would get
        self.source_reason: str | None = None
        self.attests = 0
        self.steps: list[list[str]] = []
        self._write(lean4lean)

    def _file(self, path: Path, text: str) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def _write(self, lean4lean: Path) -> None:
        self._file(lean4lean, "lean4lean binary")
        for tree, kind in ((self.release, "release"), (self.source, "source")):
            self._file(tree / "bin" / "leanchecker", f"{kind} checker")
            self._file(tree / AWAY_TC_LIB, f"{kind} libleanshared")
            for part in MODULE_PARTS:
                self._file(tree / "lib" / "lean" / f"Init{part}", f"{kind} {part}")
        self._file(self.source / AWAY_SRC_LIB, "gmp")
        for part in MODULE_PARTS:
            self._file(self.package / f"Dep{part}", f"dep {part}")
        self._file(self.sol / "lib" / "lean" / "Beal" / "A.olean", "solution")
        self._file(self.sol / "ir" / "Beal" / "A.c", "not an olean")
        hashes = audit_external._hash_build(self.sol)
        text = audit_external._manifest_text(hashes)
        self._file(self.ctx.run_dir / "manifest.txt", text)

    def _attest(self, ctx: Any) -> str | None:
        self.attests += 1
        if self.source_reason is None:
            trees = audit_external.source_toolchains(ctx.cfg)
            ctx.source_roots = dict.fromkeys(trees, self.source)
        return self.source_reason

    def _trace(self, binary: str) -> str:
        if not binary.endswith("/bin/leanchecker"):
            return GLIBC_TRACE
        prefix = binary.removesuffix("/bin/leanchecker")
        libs = [AWAY_TC_LIB]
        if prefix.startswith("/src-tc/"):
            libs.append(AWAY_SRC_LIB)
        lines = [f"\t{p.rsplit('/')[-1]} => {prefix}/{p} (0x3)\n" for p in libs]
        if self.arrowless:
            lines.append(f"\t{prefix}/{self.arrowless} (0x5)\n")
        if self.outside:
            lines.append(f"\tlibx.so => {self.outside} (0x4)\n")
        return "".join(lines) + GLIBC_TRACE

    def _step(
        self, cmd: list[str], cwd: str, sandbox: Any, step: Any, evidence: Any
    ) -> Any:
        self.steps.append(cmd)
        kind = "loader" if cmd[0] == audit_external.LOADER else "closure"
        if kind == "loader":
            out = self._trace(cmd[2])
        else:
            sysroot = dict(step.env)["LEAN_SYSROOT"]
            listed = self.closures.get(cmd[2], self.closure)
            paths = [p.format(sysroot=sysroot) for p in listed]
            header = f"export-check: closure {cmd[2]}: {len(paths)} modules"
            out = "".join(f"{line}\n" for line in [header, *paths])
        proc = audit_external.Proc(0, out, "", None, False, None)
        proc = dataclasses.replace(proc, **self.answers.get(kind, {}))
        evidence.add(step.label, proc)
        return proc

    def _build(self, ctx: Any, evidence: Any, prefix: str) -> None:
        self.build_limits.append(audit_external._limit(ctx, 600.0))

    def run(self, *plan: str) -> None:
        with (
            mock.patch.object(audit_external, "_run_step", self._step),
            mock.patch.object(audit_external, "_fresh_export_check", self._build),
            mock.patch.object(audit_external, "attest_sources", self._attest),
        ):
            audit_external._away_inputs(self.ctx, plan)

    def text(self, rel: str) -> str:
        return (self.ctx.run_dir / rel).read_text(encoding="utf-8")

    def job(self, name: str) -> Any:
        return audit_jobs.parse(self.text(f"jobs/{name}.job.txt"))


class ExportCheckPrefixTests(unittest.TestCase):
    def test_each_build_directory_can_begin_a_unit_label(self) -> None:
        # `_build_export_check` puts the directory's name into its steps' labels
        for name in ("C10_DIR", "C19_DIR", "JOBS_TOOL_DIR"):
            with self.subTest(name):
                prefix = getattr(audit_external, name)
                self.assertRegex(prefix, rf"\A{audit_external.UNIT_LABEL.pattern}\Z")


class AwayInputsTests(unittest.TestCase):
    """R23: the hashes and job lists a home run records for the away side."""

    PLAN = ("C9", "C10", "C15")

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()

    def fake(self, name: str = "one", **needs: int) -> FakeAwayRun:
        needs = needs or {"C9": 9, "C15": 9}
        return FakeAwayRun(self.tmp / name, needs, ("Beal.A",))

    def test_two_machines_get_equal_jobs_and_dependency_lists(self) -> None:
        one, two = self.fake("one"), self.fake("two")
        one.run(*self.PLAN)
        two.run(*self.PLAN)
        self.assertEqual(set(one.ctx.job_hashes), {"C9", "C15", "Beal.A"})
        self.assertEqual(one.ctx.job_hashes, two.ctx.job_hashes)
        self.assertEqual(one.text("dependencies.txt"), two.text("dependencies.txt"))
        for name, digest in one.ctx.job_hashes.items():
            self.assertEqual(audit_jobs.job_hash(one.job(name)), digest)
            self.assertNotIn(str(self.tmp), one.text(f"jobs/{name}.job.txt"))

    def test_the_dependency_list_holds_every_part_under_fixed_names(self) -> None:
        run = self.fake()
        run.run(*self.PLAN)
        paths = [line[66:] for line in run.text("dependencies.txt").splitlines()]
        want = [f"packages/dep/Dep{p}" for p in MODULE_PARTS]
        want += [
            f"{t}/lib/lean/Init{p}"
            for t in ("source", "toolchain")
            for p in MODULE_PARTS
        ]
        self.assertEqual(paths, sorted(want))
        data = run.text("dependencies.txt").encode()
        self.assertEqual(
            run.ctx.dependencies,
            {"sha256": hashlib.sha256(data).hexdigest(), "lines": len(want)},
        )

    def test_a_moved_module_has_its_own_closure(self) -> None:
        run = FakeAwayRun(self.tmp / "one", {"C9": 9}, ("Beal.B",))
        self.assertNotIn("Beal.B", audit_external._solution_modules(run.ctx.cfg))
        run._file(run.sol / "lib" / "lean" / "Beal" / "B.olean", "another")
        hashes = audit_external._hash_build(run.sol)
        text = audit_external._manifest_text(hashes)
        run._file(run.ctx.run_dir / "manifest.txt", text)
        run.closures["Beal.B"] = [
            run.closure[0],
            "/w/sol/.lake/build/lib/lean/Beal/B.olean",
        ]
        run.run("C9")
        own = [f"/audit/toolchain/lib/lean/Init{p}" for p in MODULE_PARTS]
        oleans = {
            name: sorted(p for p, _ in run.job(name).files if ".olean" in p)
            for name in ("Beal.B", "C9")
        }
        self.assertEqual(run.job("Beal.B").args, ("-v", "Beal.B"))
        self.assertEqual(oleans["Beal.B"], sorted([*own, "/audit/sol/Beal/B.olean"]))
        self.assertEqual(run.job("C9").args, ("-v", "--fresh", "Beal.A"))
        dep = [f"/audit/packages/dep/Dep{p}" for p in MODULE_PARTS]
        self.assertEqual(oleans["C9"], sorted([*own, *dep, "/audit/sol/Beal/A.olean"]))

    def test_a_checker_job_says_how_it_runs_away(self) -> None:
        run = self.fake()
        run.run(*self.PLAN)
        for name, top, extra in (
            ("C9", "toolchain", []),
            ("C15", "source", [f"/audit/source/{AWAY_SRC_LIB}"]),
        ):
            with self.subTest(name=name):
                job = run.job(name)
                self.assertEqual(job.checker, f"/audit/{top}/bin/leanchecker")
                self.assertEqual(job.args, ("-v", "--fresh", "Beal.A"))
                self.assertEqual(
                    job.search_path,
                    (
                        f"/audit/{top}/lib/lean",
                        "/audit/packages/nobuild",
                        "/audit/packages/dep",
                        "/audit/sol",
                    ),
                )
                files = [
                    job.checker,
                    f"/audit/{top}/{AWAY_TC_LIB}",
                    *extra,
                    *(f"/audit/{top}/lib/lean/Init{p}" for p in MODULE_PARTS),
                    *(f"/audit/packages/dep/Dep{p}" for p in MODULE_PARTS),
                    "/audit/sol/Beal/A.olean",
                ]
                self.assertEqual([p for p, _ in job.files], sorted(files))
                env = dict(job.env)
                self.assertEqual(env["LEAN_SYSROOT"], f"/audit/{top}")
                self.assertEqual(env["PATH"], "/usr/bin:/bin")
                self.assertEqual(env["GLIBC_TUNABLES"], audit_external.GLIBC_TUNABLES)

    def test_a_job_sets_the_variables_the_home_sandbox_sets(self) -> None:
        run = self.fake()
        run.run(*self.PLAN)
        sandbox = audit_external._c10_sandbox(run.ctx)
        env = audit_external._direct_env(run.ctx, "sol", "/x")
        opts = audit_external.bwrap_options(dataclasses.replace(sandbox, env=env))
        names = {opts[i + 1] for i, o in enumerate(opts) if o == "--setenv"}
        for name in run.ctx.job_hashes:
            self.assertEqual(set(dict(run.job(name).env)), names)

    def test_a_module_job_runs_lean4lean(self) -> None:
        run = self.fake()
        run.run(*self.PLAN)
        job = run.job("Beal.A")
        self.assertEqual(job.checker, "/audit/bin/lean4lean")
        self.assertEqual(job.args, ("-v", "Beal.A"))
        self.assertEqual(dict(job.env)["LEAN_SYSROOT"], "/audit/toolchain")
        self.assertNotIn(f"/audit/toolchain/{AWAY_TC_LIB}", dict(job.files))

    def test_job_sources_names_a_host_file_with_each_hash(self) -> None:
        run = self.fake()
        run.run(*self.PLAN)
        for name in run.ctx.job_hashes:
            job = run.job(name)
            sources = audit_external.job_sources(run.ctx, job)
            self.assertEqual(set(sources), set(dict(job.files)))
            for inside, digest in job.files:
                data = sources[inside].read_bytes()
                self.assertEqual(hashlib.sha256(data).hexdigest(), digest, inside)

    def test_a_new_lean4lean_changes_only_module_jobs(self) -> None:
        one, two = self.fake("one"), self.fake("two")
        two.ctx.tools["lean4lean"].write_text("another lean4lean", encoding="utf-8")
        one.run(*self.PLAN)
        two.run(*self.PLAN)
        changed = {
            n for n, h in one.ctx.job_hashes.items() if two.ctx.job_hashes[n] != h
        }
        self.assertEqual(changed, {"Beal.A"})

    def test_checker_hashes_name_the_binaries_used(self) -> None:
        run = self.fake()
        run.run(*self.PLAN)
        want = {
            "lean4lean": "lean4lean binary",
            "leanchecker": "release checker",
            "source_leanchecker": "source checker",
        }
        self.assertEqual(
            run.ctx.checkers,
            {k: hashlib.sha256(v.encode()).hexdigest() for k, v in want.items()},
        )

    def test_without_entries_there_are_hashes_and_no_jobs(self) -> None:
        run = FakeAwayRun(self.tmp / "one", {}, ())
        run.run("C9")
        self.assertEqual(run.ctx.job_hashes, {})
        self.assertFalse((run.ctx.run_dir / "jobs").exists())
        self.assertEqual(run.attests, 0)  # the source tree is not read
        self.assertNotIn("source/", run.text("dependencies.txt"))
        self.assertIsNone(run.ctx.checkers["source_leanchecker"])
        self.assertIsNone(run.ctx.checkers["lean4lean"])
        self.assertIsNotNone(run.ctx.checkers["leanchecker"])
        self.assertEqual(run.steps, [])

    def test_a_c15_job_reads_the_source_tree_without_c15_planned(self) -> None:
        run = self.fake(C15=9)
        run.run("C9")
        self.assertIn("source/", run.text("dependencies.txt"))
        self.assertIn("C15", run.ctx.job_hashes)

    def refused(self, run: FakeAwayRun, reason: str) -> None:
        with self.assertRaisesRegex(audit_external.ToolError, reason):
            run.run(*self.PLAN)
        self.assertNotIn("C15", run.ctx.job_hashes)

    def test_no_source_tree_is_an_error(self) -> None:
        run = self.fake()
        run.source_reason = "no source tree"
        self.refused(run, "no source tree")

    def test_a_part_the_source_tree_lacks_is_refused(self) -> None:
        for part in MODULE_PARTS:
            with self.subTest(part=part):
                run = self.fake(f"lacks{part}")
                (run.source / "lib" / "lean" / f"Init{part}").unlink()
                self.refused(run, "source")

    def test_a_part_dropped_from_the_hashes_is_refused(self) -> None:
        real = audit_external._hash_dependencies
        for key in (
            "toolchain/lib/lean/Init.olean.private",
            "packages/dep/Dep.olean.server",
        ):
            with self.subTest(key=key):
                run = self.fake(key.replace("/", "-"))

                def drop(*args: Any, key: str = key) -> dict[str, str]:
                    found = real(*args)
                    del found[key]
                    return found

                with mock.patch.object(audit_external, "_hash_dependencies", drop):
                    self.refused(run, re.escape(key))

    def test_a_solution_part_the_manifest_lacks_is_refused(self) -> None:
        run = self.fake()
        (run.sol / "lib" / "lean" / "Beal" / "A.olean.server").write_text("late")
        self.refused(run, "A.olean.server")

    def test_a_closure_path_under_no_root_is_refused(self) -> None:
        run = self.fake()
        run.closure.append("/usr/lib/lean/Evil.olean")
        self.refused(run, "no known root")

    def test_a_closure_cut_in_its_last_line_is_refused(self) -> None:
        run = self.fake()
        paths = [p.format(sysroot=run.release) for p in run.closure]
        # the header counts the whole lines, so only the missing line end tells
        header = f"export-check: closure Beal.A: {len(paths)} modules"
        out = "\n".join([header, *paths, "/w/sol/.lake/build/lib/le"])
        run.answers["closure"] = {"out": out}
        self.refused(run, "closure Beal.A: no list")

    def test_a_closure_module_in_no_hash_list_is_refused(self) -> None:
        run = self.fake()
        run.closure.append("/w/sol/.lake/build/lib/lean/Beal/Gone.olean")
        self.refused(run, "sol/Beal/Gone.olean is missing")

    def test_a_library_outside_the_tree_is_refused(self) -> None:
        run = self.fake()
        run.outside = "/usr/local/lib/libx.so"
        self.refused(run, "outside the tree")

    def test_a_link_that_leaves_its_tree_is_refused(self) -> None:
        for where in ("release", "package", "source"):
            with self.subTest(where=where):
                run = self.fake(where)
                lib = (
                    run.package
                    if where == "package"
                    else getattr(run, where) / "lib" / "lean"
                )
                stray = self.tmp / f"stray-{where}.olean"
                stray.write_text("stray")
                (lib / "Stray.olean").symlink_to(stray)
                self.refused(run, "link")

    def test_a_linked_directory_or_library_root_is_refused(self) -> None:
        run = self.fake("dir")
        (run.package / "Linked").symlink_to(run.package)
        self.refused(run, "link")
        run = self.fake("root")
        lib = run.package
        lib.rename(lib.with_name("moved"))
        lib.symlink_to(lib.with_name("moved"))
        self.refused(run, "link")

    def test_a_link_inside_its_tree_is_hashed(self) -> None:
        run = self.fake()
        (run.package / "Same.olean").symlink_to(run.package / "Dep.olean")
        run.run(*self.PLAN)
        self.assertIn("packages/dep/Same.olean", run.text("dependencies.txt"))


class AwayStepRefusalTests(unittest.TestCase):
    """What the step refuses of its own sandboxed answers and trees, and its log."""

    PLAN = AwayInputsTests.PLAN

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        self.run_ = FakeAwayRun(self.tmp / "one", {"C9": 9, "C15": 9}, ("Beal.A",))

    def refused(self, reason: str) -> None:
        with self.assertRaisesRegex(audit_external.ToolError, reason):
            self.run_.run(*self.PLAN)
        self.assertNotIn("C15", self.run_.ctx.job_hashes)

    def test_the_step_has_its_own_time_not_what_c5_left(self) -> None:
        self.run_.ctx.deadline = 0.0
        self.run_.run(*self.PLAN)
        self.assertEqual(self.run_.build_limits, [600.0])

    def test_a_closure_with_another_header_or_count_is_refused(self) -> None:
        line = "/w/sol/.lake/build/lib/lean/Beal/A.olean\n"
        for header in ("Other: 1 modules", "Beal.A: 2 modules"):
            with self.subTest(header=header):
                out = f"export-check: closure {header}\n{line}"
                self.run_.answers = {"closure": {"out": out}}
                self.refused("no list")

    def test_a_closure_that_failed_or_was_cut_is_refused(self) -> None:
        for answer in ({"rc": 2}, {"truncated_bytes": 1}):
            with self.subTest(answer=answer):
                self.run_.answers = {"closure": answer}
                self.refused("no list")

    def test_a_loader_trace_that_failed_or_was_cut_is_refused(self) -> None:
        for answer in ({"rc": 1}, {"truncated_bytes": 1}):
            with self.subTest(answer=answer):
                self.run_.answers = {"loader": answer}
                self.refused("ldd .* failed")

    def test_a_closure_path_that_is_not_an_olean_is_under_no_known_root(self) -> None:
        self.run_.closure.append("/w/sol/.lake/build/lib/lean/Beal/A.ir")
        self.refused("no known root")

    def test_a_library_that_links_out_of_its_tree_is_refused(self) -> None:
        # outside lib/lean, so no walk of the compiled modules meets it
        library = self.run_.source / AWAY_SRC_LIB
        stray = self.tmp / "stray.so"
        stray.write_text("stray", encoding="utf-8")
        library.unlink()
        library.symlink_to(stray)
        self.refused("leaves its tree")

    def test_a_trace_line_without_an_arrow_is_a_file_of_the_job(self) -> None:
        rel = "lib/bundled/libplain.so"
        (self.run_.release / rel).parent.mkdir(parents=True)
        (self.run_.release / rel).write_text("plain", encoding="utf-8")
        (self.run_.source / rel).write_text("plain", encoding="utf-8")
        self.run_.arrowless = rel
        self.run_.run(*self.PLAN)
        self.assertIn(f"/audit/toolchain/{rel}", dict(self.run_.job("C9").files))

    def test_a_directory_that_cannot_be_read_is_not_skipped(self) -> None:
        hidden = self.run_.package / "Hidden"
        hidden.mkdir()
        real = os.scandir

        def scandir(path: Any = ".") -> Any:
            if Path(path) == hidden:
                raise PermissionError(13, "denied", str(path))
            return real(path)

        with (
            mock.patch.object(os, "scandir", scandir),
            self.assertRaises(PermissionError),
        ):
            self.run_.run(*self.PLAN)

    def test_the_steps_are_logged(self) -> None:
        self.run_.run(*self.PLAN)
        log = self.run_.text("logs/jobs.log")
        self.assertIn("== closure0: exit 0 ==", log)
        self.assertIn("libleanshared.so", log)

    def test_a_failed_step_is_logged(self) -> None:
        self.run_.answers = {"closure": {"rc": 2, "err": "no such module"}}
        self.refused("no list")
        self.assertIn("no such module", self.run_.text("logs/jobs.log"))


class FirstPartyInputTests(unittest.TestCase):
    """Every script of ours that the audit imports is an attested input."""

    def imported(self, path: Path, seen: set[str]) -> set[str]:
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            names: list[str] = []
            if isinstance(node, ast.Import):
                names = [alias.name for alias in node.names]
            elif isinstance(node, ast.ImportFrom) and node.module:
                names = [node.module]
            for name in names:
                found = SCRIPTS / f"{name}.py"
                if found.is_file() and f"scripts/{name}.py" not in seen:
                    seen.add(f"scripts/{name}.py")
                    self.imported(found, seen)
        return seen

    def test_run_record_and_site_list_every_import(self) -> None:
        imported = self.imported(SCRIPT, set())
        self.assertIn("scripts/audit_jobs.py", imported)
        self.assertEqual(imported - BEAL_INPUTS, set())


class AwayStepRunTests(RunnerCase):
    """Where `main` runs the step, and what its failure does to the verdict."""

    def setUp(self) -> None:
        super().setUp()
        self.plans: list[tuple[str, ...]] = []
        self.error: str | None = None
        self.use(self.away_inputs)

    def use(self, step: Callable[..., None]) -> None:
        patcher = mock.patch.object(audit_external, "_away_inputs", step)
        patcher.start()
        self.addCleanup(patcher.stop)

    def away_inputs(self, ctx: Any, plan: Sequence[str]) -> None:
        self.plans.append(tuple(plan))
        self.seen["after"] = self.checks_called()
        if self.error:
            raise audit_external.ToolError(self.error)
        ctx.dependencies = {"sha256": "a" * 64, "lines": 1}
        ctx.job_hashes = {"C9": "b" * 64}

    def entry(self, check_id: str) -> list[dict[str, Any]]:
        return [c for c in self.results()["checks"] if c["id"] == check_id]

    def test_it_runs_after_c5_and_the_results_hold_what_it_found(self) -> None:
        self.main()
        self.assertEqual(self.seen["after"][-1], "C5")
        self.assertIn("C9", self.plans[0])
        doc = self.results()
        self.assertEqual(doc["dependencies"], {"sha256": "a" * 64, "lines": 1})
        self.assertEqual(doc["jobs"], {"C9": "b" * 64})
        self.assertEqual(
            doc["checkers"],
            dict.fromkeys(("lean4lean", "leanchecker", "source_leanchecker")),
        )

    def test_it_does_not_run_after_a_c5_that_did_not_pass(self) -> None:
        self.statuses["C5"] = "fail"
        self.main()
        self.assertEqual(self.plans, [])
        self.assertIsNone(self.results()["dependencies"])

    def test_its_failure_is_an_error_entry_and_the_checks_still_run(self) -> None:
        self.error = "no source tree"
        rc, _ = self.main()
        self.assertEqual(rc, 3)
        self.assertEqual(self.entry("jobs")[0]["status"], "error")
        self.assertIn("C9", self.checks_called())

    def test_a_setup_error_of_the_step_is_an_error_not_a_fail(self) -> None:
        def broken(ctx: Any, plan: Sequence[str]) -> None:
            raise audit_external.SetupError("malformed manifest line")

        self.use(broken)
        rc, _ = self.main()
        self.assertEqual(rc, 3)
        self.assertEqual(self.entry("jobs")[0]["status"], "error")

    def test_no_source_tree_and_a_failing_c9_is_fail(self) -> None:
        self.use(REAL_AWAY_INPUTS)
        self.attest.return_value = "no source tree"
        self.statuses["C9"] = "fail"
        rc, _ = self.main()
        self.assertEqual(rc, 1)
        self.assertEqual(self.results()["verdict"], "fail")
        self.assertIn("no source tree", self.entry("jobs")[0]["reason"])


class RecordHashListTests(RecordCase):
    """The record publishes only hash lists that are the run's own."""

    def c5(self) -> dict[str, Any]:
        return next(c for c in self.doc["checks"] if c["id"] == "C5")

    def test_a_manifest_that_is_not_c5s_is_refused(self) -> None:
        for detail in (f"manifest_sha256 {'0' * 64}", "", "built"):
            with self.subTest(detail=detail):
                self.c5()["detail"] = detail
                self.assert_refused("manifest.txt")

    def test_a_missing_manifest_of_a_passed_c5_is_refused(self) -> None:
        self.stage()
        with mock.patch.object(self, "stage", return_value=self.run_dir):
            (self.run_dir / "manifest.txt").unlink()
            self.assert_refused("manifest.txt")

    def test_a_failed_c5_has_no_manifest_to_compare(self) -> None:
        self.c5().update(status="fail", detail="build failed")
        self.doc["verdict"] = "fail"
        rc, err = self.record()
        self.assertEqual(rc, 0, err)

    def dependencies(self, text: str | None, value: Any) -> None:
        self.run_dir.mkdir(parents=True, exist_ok=True)
        if text is not None:
            (self.run_dir / "dependencies.txt").write_text(text, encoding="utf-8")
        self.doc["dependencies"] = value

    def test_dependencies_that_hash_to_the_value_record(self) -> None:
        digest = hashlib.sha256(b"x  y\n").hexdigest()
        self.dependencies("x  y\n", {"sha256": digest, "lines": 1})
        rc, err = self.record()
        self.assertEqual(rc, 0, err)

    def test_changed_or_missing_dependencies_are_refused(self) -> None:
        digest = hashlib.sha256(b"x  y\n").hexdigest()
        for text, value in (
            (None, {"sha256": digest, "lines": 1}),
            ("x  z\n", {"sha256": digest, "lines": 1}),
            ("x  y\n", {"lines": 1}),
            ("x  y\n", digest),
        ):
            with self.subTest(text=text, value=value):
                (self.run_dir / "dependencies.txt").unlink(missing_ok=True)
                self.dependencies(text, value)
                self.assert_refused("dependencies.txt")


class AwayRecordTests(RecordCase):
    """`record` on an `away` run: its jobs are checked and copied."""

    def setUp(self) -> None:
        super().setUp()
        self.doc["verdict"] = "away"
        self.doc["results_version"] = 3
        for check in self.doc["checks"]:
            if check["id"] == "C10":
                check["c10"] = c10_record(away=["A.B"])
                check["status"] = "away"
                check["counts"] = {}
                check["detail"] = ""
        self.folder = self.run_dir / "jobs"
        self.folder.mkdir(parents=True)
        self.add_job("C9")
        self.add_job("A.B")
        self.doc["away"] = {"requested": ["C9"], "planned": ["A.B", "C9"]}

    def add_job(self, name: str, arg: str = "-v") -> Any:
        job = audit_jobs.Job(
            name=name,
            checker="/audit/toolchain/bin/leanchecker",
            args=(arg,),
            search_path=("/audit/sol",),
            env=(("LEAN_PATH", "/audit/sol"),),
            files=(("/audit/toolchain/bin/leanchecker", "a" * 64),),
        )
        text = audit_jobs.render(job)
        (self.folder / f"{name}.job.txt").write_text(text, encoding="utf-8")
        self.doc.setdefault("jobs", {})[name] = audit_jobs.job_hash(job)
        return job

    def test_an_away_run_records_its_jobs_byte_for_byte(self) -> None:
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        for name in ("C9", "A.B"):
            self.assertEqual(
                (self.target / "jobs" / f"{name}.job.txt").read_bytes(),
                (self.folder / f"{name}.job.txt").read_bytes(),
            )
        self.assertEqual(self.recorded_doc()["jobs"], self.doc["jobs"])
        self.assertEqual(self.recorded_doc()["verdict"], "away")

    def test_planned_work_without_a_job_is_refused(self) -> None:
        self.doc["away"]["planned"].append("C15")
        self.assert_refused("C15")

    def test_a_missing_or_malformed_away_object_is_refused(self) -> None:
        for bad in (
            None,
            [],
            {},
            {"requested": []},
            {"requested": [], "planned": "C9"},
            {"requested": [], "planned": [1]},
        ):
            with self.subTest(bad=bad):
                self.doc["away"] = bad
                self.assert_refused("away")
        del self.doc["away"]
        self.assert_refused("away")

    def test_a_job_that_does_not_hash_to_its_value_is_refused(self) -> None:
        self.doc["jobs"]["C9"] = "0" * 64
        self.assert_refused("C9.job.txt")

    def test_a_job_that_is_not_a_job_is_refused(self) -> None:
        (self.folder / "C9.job.txt").write_text("nothing\n", encoding="utf-8")
        self.assert_refused("C9.job.txt")

    def test_a_job_under_another_name_is_refused(self) -> None:
        data = (self.folder / "A.B.job.txt").read_bytes()
        (self.folder / "C9.job.txt").write_bytes(data)
        self.doc["jobs"]["C9"] = self.doc["jobs"]["A.B"]
        self.assert_refused("C9.job.txt")

    def test_a_missing_and_an_extra_job_file_are_refused(self) -> None:
        (self.folder / "extra.txt").write_text("x", encoding="utf-8")
        self.assert_refused("jobs")
        (self.folder / "extra.txt").unlink()
        (self.folder / "C9.job.txt").unlink()
        self.assert_refused("jobs")

    def test_job_files_without_recorded_hashes_are_refused(self) -> None:
        del self.doc["jobs"]
        self.assert_refused("jobs")

    def test_a_linked_job_or_directory_is_refused(self) -> None:
        path = self.folder / "C9.job.txt"
        moved = self.tmp / "moved.txt"
        path.rename(moved)
        path.symlink_to(moved)
        self.assert_refused("C9.job.txt")
        real = self.tmp / "jobs-elsewhere"
        self.folder.rename(real)
        self.folder.symlink_to(real)
        self.assert_refused("jobs")

    def test_a_hostile_name_or_a_bad_map_is_refused(self) -> None:
        good = dict(self.doc["jobs"])
        for bad in ({**good, "../x": "a" * 64}, {**good, "C9": 1}, ["C9"]):
            with self.subTest(bad=bad):
                self.doc["jobs"] = bad
                self.assert_refused("jobs")

    def test_a_job_naming_a_host_path_is_refused(self) -> None:
        self.add_job("C9", str(self.home / "x"))
        self.assert_refused("host path")


if __name__ == "__main__":
    unittest.main()
