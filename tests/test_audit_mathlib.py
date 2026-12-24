"""Tests of scripts/audit_mathlib.py, the pure core of the Mathlib-from-source comparison:
the compared set, the comparison, the toolchain choice, the manifest, the generated root
project, the sandbox argv and the build-log parsing (spec 2026-12-22-mathlib-from-source-design,
R1 to R6, R10). The module is imported by path."""

import ast
import contextlib
import dataclasses
import fcntl
import hashlib
import importlib.util
import io
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import unittest
from collections.abc import Callable, Mapping
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT = REPO_ROOT / "scripts" / "audit_mathlib.py"
TOOLS = REPO_ROOT / "audits" / "tools.json"
sys.path.insert(0, str(SCRIPT.parent))
_spec = importlib.util.spec_from_file_location("audit_mathlib", SCRIPT)
assert _spec is not None and _spec.loader is not None
mathlib = importlib.util.module_from_spec(_spec)
sys.modules["audit_mathlib"] = mathlib
_spec.loader.exec_module(mathlib)
audit_toolchain = importlib.import_module("audit_toolchain")

V434 = "leanprover/lean4:v4.34.1"
V436 = "leanprover/lean4:v4.36.0"

# The two module commands of a real `lake build -v` log (/var/tmp/v5-walk/run1.log), verbatim.
LOG_BEAL = "trace: .> LEAN_PATH=/home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/Cli/.lake/build/lib/lean:/home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/batteries/.lake/build/lib/lean:/home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/Qq/.lake/build/lib/lean:/home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/aesop/.lake/build/lib/lean:/home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/importGraph/.lake/build/lib/lean:/home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/plausible/.lake/build/lib/lean:/home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/mathlib/.lake/build/lib/lean:/home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/build/lib/lean /home/bruce/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean /home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/batteries/Batteries/Tactic/OpenPrivate.lean -o /home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean -i /home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.ilean -c /home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/batteries/.lake/build/ir/Batteries/Tactic/OpenPrivate.c --setup /home/bruce/.cache/math-proofs/audit/runs/beal-385/20261221T171426Z/pristine/.lake/packages/batteries/.lake/build/ir/Batteries/Tactic/OpenPrivate.setup.json --json\n"
LOG_WALK = "trace: .> LEAN_PATH=/w/.lake/packages/Cli/.lake/build/lib/lean:/w/.lake/packages/batteries/.lake/build/lib/lean:/w/.lake/packages/Qq/.lake/build/lib/lean:/w/.lake/packages/aesop/.lake/build/lib/lean:/w/.lake/packages/proofwidgets/.lake/build/lib/lean:/w/.lake/packages/importGraph/.lake/build/lib/lean:/w/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/w/.lake/packages/plausible/.lake/build/lib/lean:/w/.lake/packages/mathlib/.lake/build/lib/lean:/w/.lake/build/lib/lean /home/bruce/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean /w/.lake/packages/mathlib/Mathlib/Combinatorics/SimpleGraph/Walk/Operations.lean -o /w/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Combinatorics/SimpleGraph/Walk/Operations.olean -i /w/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Combinatorics/SimpleGraph/Walk/Operations.ilean -c /w/.lake/packages/mathlib/.lake/build/ir/Mathlib/Combinatorics/SimpleGraph/Walk/Operations.c --setup /w/.lake/packages/mathlib/.lake/build/ir/Mathlib/Combinatorics/SimpleGraph/Walk/Operations.setup.json --json\n"


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def put(root: Path, rel: str, data: bytes = b"x") -> Path:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return path


class TempCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)


class ComparedSetTests(TempCase):
    def test_keys_are_package_prefixed_and_hash_the_bytes(self) -> None:
        put(self.root, "mathlib/.lake/build/lib/lean/A.olean", b"abc")
        self.assertEqual(
            mathlib.compared_set(self.root),
            {"mathlib/lib/lean/A.olean": sha(b"abc")},
        )

    def test_includes_ir_sig_c_and_unknown_suffixes(self) -> None:
        for name in ("A.ir.sig", "A.c", "A.weird"):
            put(self.root, f"p/.lake/build/{name}")
        self.assertEqual(
            sorted(mathlib.compared_set(self.root)),
            ["p/A.c", "p/A.ir.sig", "p/A.weird"],
        )

    def test_excludes_exactly_the_listed_suffixes(self) -> None:
        for name in ("A.trace", "A.hash", "A.setup.json", "A.c.o.export", "A.rsp"):
            put(self.root, f"p/.lake/build/{name}")
        put(self.root, "p/.lake/build/A.json")
        put(self.root, "p/.lake/build/A.c.o")
        self.assertEqual(
            sorted(mathlib.compared_set(self.root)), ["p/A.c.o", "p/A.json"]
        )

    def test_excludes_everything_under_bin(self) -> None:
        put(self.root, "p/.lake/build/bin/tool")
        put(self.root, "p/.lake/build/bin/sub/other")
        put(self.root, "p/.lake/build/binary.olean")
        self.assertEqual(sorted(mathlib.compared_set(self.root)), ["p/binary.olean"])

    def test_ignores_files_outside_dot_lake_build(self) -> None:
        put(self.root, "p/src/A.lean")
        put(self.root, "p/.lake/other/A.olean")
        self.assertEqual(mathlib.compared_set(self.root), {})

    def test_symlink_is_refused_naming_the_path(self) -> None:
        build = self.root / "p/.lake/build"
        build.mkdir(parents=True)
        (build / "link").symlink_to("target")
        with self.assertRaises(mathlib.BuildError) as ctx:
            mathlib.compared_set(self.root)
        self.assertIn("p/link", str(ctx.exception))

    def test_non_regular_entry_is_refused(self) -> None:
        build = self.root / "p/.lake/build"
        build.mkdir(parents=True)
        os.mkfifo(build / "pipe")
        with self.assertRaises(mathlib.BuildError) as ctx:
            mathlib.compared_set(self.root)
        self.assertIn("pipe", str(ctx.exception))

    def test_non_utf8_name_is_refused(self) -> None:
        build = os.fsencode(self.root / "p/.lake/build")
        os.makedirs(build)
        with open(build + b"/bad\xff.olean", "wb") as handle:
            handle.write(b"x")
        with self.assertRaises(mathlib.BuildError) as ctx:
            mathlib.compared_set(self.root)
        self.assertIn("UTF-8", str(ctx.exception))

    def test_bin_subtree_is_not_inspected(self) -> None:
        build = self.root / "p/.lake/build"
        (build / "bin").mkdir(parents=True)
        (build / "bin" / "link").symlink_to("x")
        self.assertEqual(mathlib.compared_set(self.root), {})

    def test_bin_below_the_top_level_is_compared(self) -> None:
        put(self.root, "p/.lake/build/lib/bin/X", b"y")
        self.assertEqual(mathlib.compared_set(self.root), {"p/lib/bin/X": sha(b"y")})

    def test_symlinked_package_dir_is_refused(self) -> None:
        put(self.root, "real/.lake/build/A.olean")
        (self.root / "p").symlink_to("real")
        for call in (mathlib.compared_set, mathlib.packages_with_build):
            with self.subTest(call=call.__name__):
                with self.assertRaises(mathlib.BuildError) as ctx:
                    call(self.root)
                self.assertIn("p: not a plain directory", str(ctx.exception))

    def test_symlinked_packages_root_is_refused(self) -> None:
        put(self.root, "real/p/.lake/build/A.olean")
        link = self.root / "packages"
        link.symlink_to("real")
        for call in (mathlib.compared_set, mathlib.packages_with_build):
            with self.subTest(call=call.__name__):
                with self.assertRaises(mathlib.BuildError) as ctx:
                    call(link)
                self.assertIn(f"{link}: not a plain directory", str(ctx.exception))

    def test_top_level_bin_symlink_to_a_directory_is_refused(self) -> None:
        build = self.root / "p/.lake/build"
        (build / "elsewhere").mkdir(parents=True)
        (build / "bin").symlink_to("elsewhere")
        with self.assertRaises(mathlib.BuildError) as ctx:
            mathlib.compared_set(self.root)
        self.assertIn("p/bin: not a regular file or directory", str(ctx.exception))

    def test_lstat_failure_on_the_root_is_refused_naming_it(self) -> None:
        with (
            mock.patch.object(
                mathlib.os, "lstat", side_effect=PermissionError(13, "denied")
            ),
            self.assertRaises(mathlib.BuildError) as ctx,
        ):
            mathlib.packages_with_build(self.root)
        self.assertIn(f"{self.root}: cannot inspect: denied", str(ctx.exception))

    def test_scandir_failure_on_the_root_is_refused_naming_it(self) -> None:
        with (
            mock.patch.object(
                mathlib.os, "scandir", side_effect=PermissionError(13, "denied")
            ),
            self.assertRaises(mathlib.BuildError) as ctx,
        ):
            mathlib.packages_with_build(self.root)
        self.assertIn(f"{self.root}: cannot list: denied", str(ctx.exception))

    def test_symlinked_dot_lake_is_refused(self) -> None:
        put(self.root, "real/build/A.olean")
        (self.root / "p").mkdir()
        (self.root / "p/.lake").symlink_to("../real")
        for call in (mathlib.compared_set, mathlib.packages_with_build):
            with self.subTest(call=call.__name__):
                with self.assertRaises(mathlib.BuildError) as ctx:
                    call(self.root)
                self.assertIn("p/.lake", str(ctx.exception))

    def test_symlinked_build_is_refused(self) -> None:
        put(self.root, "real/A.olean")
        (self.root / "p/.lake").mkdir(parents=True)
        (self.root / "p/.lake/build").symlink_to("../../real")
        for call in (mathlib.compared_set, mathlib.packages_with_build):
            with self.subTest(call=call.__name__):
                with self.assertRaises(mathlib.BuildError) as ctx:
                    call(self.root)
                self.assertIn("p/.lake/build", str(ctx.exception))

    def test_dangling_build_link_is_refused_not_treated_as_absent(self) -> None:
        (self.root / "p/.lake").mkdir(parents=True)
        (self.root / "p/.lake/build").symlink_to("nowhere")
        for call in (mathlib.compared_set, mathlib.packages_with_build):
            with self.subTest(call=call.__name__):
                with self.assertRaises(mathlib.BuildError) as ctx:
                    call(self.root)
                self.assertIn("p/.lake/build", str(ctx.exception))

    def test_build_that_is_a_file_is_refused(self) -> None:
        put(self.root, "p/.lake/build")
        with self.assertRaises(mathlib.BuildError) as ctx:
            mathlib.packages_with_build(self.root)
        self.assertIn("p/.lake/build: not a plain directory", str(ctx.exception))

    def test_non_utf8_package_name_is_refused(self) -> None:
        os.makedirs(os.fsencode(self.root) + b"/bad\xff/.lake/build")
        for call in (mathlib.compared_set, mathlib.packages_with_build):
            with self.subTest(call=call.__name__):
                with self.assertRaises(mathlib.BuildError) as ctx:
                    call(self.root)
                self.assertIn("UTF-8", str(ctx.exception))

    @unittest.skipIf(os.geteuid() == 0, "root can list a mode 000 directory")
    def test_unlistable_directory_is_refused(self) -> None:
        sub = self.root / "p/.lake/build/sub"
        sub.mkdir(parents=True)
        sub.chmod(0)
        self.addCleanup(sub.chmod, 0o755)
        with self.assertRaises(mathlib.BuildError) as ctx:
            mathlib.compared_set(self.root)
        self.assertIn("p: cannot list", str(ctx.exception))
        self.assertIn("sub", str(ctx.exception))

    def test_packages_with_build(self) -> None:
        (self.root / "a/.lake/build").mkdir(parents=True)
        (self.root / "b/.lake").mkdir(parents=True)
        (self.root / "c").mkdir()
        self.assertEqual(mathlib.packages_with_build(self.root), {"a"})

    def test_excluded_suffixes_constant(self) -> None:
        self.assertEqual(
            set(mathlib.EXCLUDED_SUFFIXES),
            {".trace", ".hash", ".setup.json", ".c.o.export", ".rsp"},
        )


class CompareTests(unittest.TestCase):
    def test_equal_sets_have_no_findings(self) -> None:
        files = {"p/a": "1", "p/b": "2"}
        result = mathlib.compare(files, dict(files), {"p"})
        self.assertEqual(
            (result.differing, result.one_sided, result.problems), ([], [], [])
        )

    def test_differing_hash_is_listed_sorted(self) -> None:
        result = mathlib.compare(
            {"p/b": "1", "p/a": "1", "p/c": "1"},
            {"p/b": "2", "p/a": "2", "p/c": "1"},
            {"p"},
        )
        self.assertEqual(result.differing, ["p/a", "p/b"])
        self.assertEqual(result.problems, [])

    def test_one_sided_keys_are_problems_each(self) -> None:
        result = mathlib.compare(
            {"p/a": "1", "p/s": "1"}, {"p/a": "1", "p/c": "1"}, {"p"}
        )
        self.assertEqual(result.one_sided, ["p/c", "p/s"])
        self.assertEqual(len(result.problems), 2)
        self.assertEqual(
            sorted(result.problems),
            [
                "p/c: present on one side only (cache)",
                "p/s: present on one side only (source)",
            ],
        )

    def test_empty_total_set_is_a_problem(self) -> None:
        result = mathlib.compare({}, {}, set())
        self.assertEqual(len(result.problems), 1)

    def test_package_with_build_and_no_keys_is_a_problem(self) -> None:
        result = mathlib.compare({"p/a": "1"}, {"p/a": "1"}, {"p", "q"})
        self.assertEqual(len(result.problems), 1)
        self.assertIn("q", result.problems[0])

    def test_package_with_keys_on_one_side_only_is_not_reported_as_empty(self) -> None:
        result = mathlib.compare({"q/a": "1"}, {}, {"q"})
        self.assertEqual(result.one_sided, ["q/a"])
        self.assertEqual(len(result.problems), 1)

    def test_differing_hash_is_listed_not_a_problem(self) -> None:
        result = mathlib.compare({"p/a": "1"}, {"p/a": "2"}, {"p"})
        self.assertEqual(result.problems, [])
        self.assertEqual(result.differing, ["p/a"])

    def test_prefix_is_not_confused_with_longer_package_name(self) -> None:
        result = mathlib.compare({"pp/a": "1"}, {"pp/a": "1"}, {"p", "pp"})
        self.assertEqual(len(result.problems), 1)
        self.assertIn("'p'", result.problems[0])


class SelectToolchainTests(TempCase):
    def stage2_tree(self, manifest: bytes = b'{"files": []}\n') -> Path:
        tree = audit_toolchain.tree_dir(self.root / "cache", V436)
        put(tree, "MANIFEST.json", manifest)
        return tree

    def pins_with_manifest(self, manifest_sha: str) -> Path:
        data = json.loads(TOOLS.read_text(encoding="utf-8"))
        data[V436]["source"]["manifest_sha256"] = manifest_sha
        path = self.root / "audits" / "tools.json"
        shutil.copytree(TOOLS.parent / "patches", path.parent / "patches")
        path.write_text(json.dumps(data), encoding="utf-8")
        return path

    def test_stage_one_uses_the_elan_release(self) -> None:
        tc = mathlib.select_toolchain(
            TOOLS, V434, self.root / "cache", self.root / "elan"
        )
        self.assertEqual(tc.kind, "release")
        self.assertIsNone(tc.tree_manifest_sha256)
        self.assertEqual(
            tc.bin_dir,
            self.root / "elan" / "toolchains" / audit_toolchain.elan_name(V434) / "bin",
        )

    def test_stage_two_with_matching_manifest_uses_the_tree(self) -> None:
        tree = self.stage2_tree()
        manifest_sha = audit_toolchain.file_sha256(tree / "MANIFEST.json")
        tools = self.pins_with_manifest(manifest_sha)
        with mock.patch.object(audit_toolchain, "verify_tree", return_value=None):
            tc = mathlib.select_toolchain(
                tools, V436, self.root / "cache", self.root / "elan"
            )
        self.assertEqual(tc.kind, "source")
        self.assertEqual(tc.tree_manifest_sha256, manifest_sha)
        self.assertEqual(tc.bin_dir, tree / "prefix" / "bin")

    def test_stage_two_manifest_mismatch_is_refused_with_remedy(self) -> None:
        self.stage2_tree()
        tools = self.pins_with_manifest("0" * 64)
        with (
            mock.patch.object(audit_toolchain, "verify_tree", return_value=None),
            self.assertRaises(mathlib.BuildError) as ctx,
        ):
            mathlib.select_toolchain(
                tools, V436, self.root / "cache", self.root / "elan"
            )
        self.assertIn("is not the pinned one", str(ctx.exception))
        self.assertTrue(
            str(ctx.exception).endswith(f"run: make audit-toolchain TOOLCHAIN={V436}")
        )

    def test_stage_two_missing_tree_is_refused_with_remedy(self) -> None:
        tools = self.pins_with_manifest("0" * 64)
        with self.assertRaises(mathlib.BuildError) as ctx:
            mathlib.select_toolchain(
                tools, V436, self.root / "cache", self.root / "elan"
            )
        self.assertTrue(
            str(ctx.exception).endswith(f"run: make audit-toolchain TOOLCHAIN={V436}")
        )

    def test_stage_two_tree_that_fails_verification_is_refused(self) -> None:
        tree = self.stage2_tree()
        tools = self.pins_with_manifest(
            audit_toolchain.file_sha256(tree / "MANIFEST.json")
        )
        with (
            mock.patch.object(
                audit_toolchain, "verify_tree", return_value="a file differs"
            ),
            self.assertRaises(mathlib.BuildError) as ctx,
        ):
            mathlib.select_toolchain(
                tools, V436, self.root / "cache", self.root / "elan"
            )
        self.assertIn("a file differs", str(ctx.exception))
        self.assertTrue(
            str(ctx.exception).endswith(f"run: make audit-toolchain TOOLCHAIN={V436}")
        )

    def test_loader_refusal_names_the_toolchain_and_the_reason(self) -> None:
        data = json.loads(TOOLS.read_text(encoding="utf-8"))
        data[V434]["source"]["stage"] = 3
        path = self.root / "audits" / "tools.json"
        shutil.copytree(TOOLS.parent / "patches", path.parent / "patches")
        path.write_text(json.dumps(data), encoding="utf-8")
        with self.assertRaises(mathlib.BuildError) as ctx:
            mathlib.select_toolchain(
                path, V434, self.root / "cache", self.root / "elan"
            )
        message = str(ctx.exception)
        self.assertIn(V434, message)
        self.assertIn("stage", message)
        self.assertEqual(message.count(V434), 1)

    def test_unreadable_tools_json_names_the_toolchain_once(self) -> None:
        missing = self.root / "audits" / "tools.json"
        with self.assertRaises(mathlib.BuildError) as ctx:
            mathlib.select_toolchain(
                missing, V434, self.root / "cache", self.root / "elan"
            )
        self.assertEqual(str(ctx.exception).count(V434), 1)

    def test_invalid_json_tools_json_names_the_toolchain_once(self) -> None:
        bad = self.root / "tools.json"
        bad.write_text("{not json", encoding="utf-8")
        with self.assertRaises(mathlib.BuildError) as ctx:
            mathlib.select_toolchain(bad, V434, self.root / "cache", self.root / "elan")
        self.assertEqual(str(ctx.exception).count(V434), 1)

    def test_toolchain_without_source_pin_is_a_build_error_naming_it(self) -> None:
        with self.assertRaises(mathlib.BuildError) as ctx:
            mathlib.select_toolchain(
                TOOLS,
                "leanprover/lean4:v0.0.0",
                self.root / "cache",
                self.root / "elan",
            )
        self.assertIn("v0.0.0", str(ctx.exception))


class ManifestTests(unittest.TestCase):
    TC = mathlib.Toolchain(
        kind="release", bin_dir=Path("/x"), tree_manifest_sha256=None
    )
    TC_SRC = mathlib.Toolchain(
        kind="source", bin_dir=Path("/x"), tree_manifest_sha256="f" * 64
    )

    def test_list_sha256_hashes_sorted_lines(self) -> None:
        expected = sha(b"a 1\nb 2\n")
        self.assertEqual(mathlib.list_sha256({"b": "2", "a": "1"}), expected)

    def test_release_manifest_fields(self) -> None:
        data = mathlib.manifest_bytes(
            "r" * 40, V434, self.TC, [("z", "2"), ("a", "1")], {"b": "2", "a": "1"}
        )
        self.assertTrue(data.endswith(b"\n"))
        self.assertEqual(
            json.loads(data),
            {
                "rev": "r" * 40,
                "toolchain": V434,
                "lean": "release",
                "CI": "true",
                "packages": [
                    {"name": "a", "commit": "1"},
                    {"name": "z", "commit": "2"},
                ],
                "files": [["a", "1"], ["b", "2"]],
            },
        )

    def test_source_manifest_adds_tree_hash(self) -> None:
        data = json.loads(mathlib.manifest_bytes("r", V436, self.TC_SRC, [], {}))
        self.assertEqual(data["lean"], "source")
        self.assertEqual(data["lean_tree_manifest_sha256"], "f" * 64)

    def test_bytes_are_canonical_and_order_independent(self) -> None:
        one = mathlib.manifest_bytes(
            "r", V434, self.TC, [("a", "1"), ("b", "2")], {"x": "1", "y": "2"}
        )
        two = mathlib.manifest_bytes(
            "r", V434, self.TC, [("b", "2"), ("a", "1")], {"y": "2", "x": "1"}
        )
        self.assertEqual(one, two)
        self.assertEqual(
            one,
            (json.dumps(json.loads(one), sort_keys=True, indent=2) + "\n").encode(),
        )


REV = "a" * 40
PKG_REV = "b" * 40


def mathlib_manifest(*packages: dict[str, object]) -> bytes:
    return json.dumps({"version": "1.3.0", "packages": list(packages)}).encode()


def manifest_entry(name: str = "batteries", rev: object = PKG_REV) -> dict[str, object]:
    return {
        "url": f"https://github.com/leanprover-community/{name}",
        "type": "git",
        "subDir": None,
        "scope": "leanprover-community",
        "rev": rev,
        "name": name,
        "manifestFile": "lake-manifest.json",
        "inputRev": "main",
        "inherited": False,
        "configFile": "lakefile.toml",
    }


class ReadPackagesTests(unittest.TestCase):
    """R2: packages come from Mathlib's own manifest; a bad rev is a usage error."""

    def test_reads_name_url_rev_in_order(self) -> None:
        got = mathlib.read_manifest(
            mathlib_manifest(manifest_entry("b1"), manifest_entry("a1", "c" * 40))
        ).packages
        self.assertEqual(
            got,
            [
                mathlib.Package(
                    "b1",
                    "https://github.com/leanprover-community/b1",
                    PKG_REV,
                    scope="leanprover-community",
                    input_rev="main",
                    config_file="lakefile.toml",
                ),
                mathlib.Package(
                    "a1",
                    "https://github.com/leanprover-community/a1",
                    "c" * 40,
                    scope="leanprover-community",
                    input_rev="main",
                    config_file="lakefile.toml",
                ),
            ],
        )

    def test_bad_rev_names_the_package(self) -> None:
        for rev in ("A" * 40, "a" * 39, "a" * 41, "main", "", "g" * 40, 7, None):
            with self.subTest(rev=rev):
                with self.assertRaises(mathlib.UsageError) as ctx:
                    mathlib.read_manifest(
                        mathlib_manifest(
                            manifest_entry("good"), manifest_entry("bad", rev)
                        )
                    )
                self.assertIn("bad", str(ctx.exception))

    def test_malformed_input_is_usage_error(self) -> None:
        for raw in (b"{", b"[]", b"\xff"):
            with self.subTest(raw=raw), self.assertRaises(mathlib.UsageError):
                mathlib.read_manifest(raw)

    def test_packages_that_is_not_a_list_is_refused_by_name(self) -> None:
        raw = json.dumps({"version": "1.3.0", "packages": 3}).encode()
        with self.assertRaises(mathlib.UsageError) as ctx:
            mathlib.read_manifest(raw)
        self.assertEqual(str(ctx.exception), "Mathlib manifest has no 'packages' list")

    def test_entry_that_is_not_an_object_is_refused_by_index(self) -> None:
        raw = json.dumps({"version": "1.3.0", "packages": [3]}).encode()
        with self.assertRaises(mathlib.UsageError) as ctx:
            mathlib.read_manifest(raw)
        self.assertEqual(
            str(ctx.exception), "Mathlib manifest package #0 is not an object"
        )

    def test_missing_field_is_usage_error(self) -> None:
        for field in ("name", "url", "rev"):
            entry = manifest_entry("p")
            del entry[field]
            with self.subTest(field=field), self.assertRaises(mathlib.UsageError):
                mathlib.read_manifest(mathlib_manifest(entry))

    def test_non_string_name_or_url_is_usage_error(self) -> None:
        for field in ("name", "url"):
            entry = manifest_entry("p")
            entry[field] = 3
            with self.subTest(field=field), self.assertRaises(mathlib.UsageError):
                mathlib.read_manifest(mathlib_manifest(entry))

    def test_defaults_when_optional_fields_absent(self) -> None:
        entry = manifest_entry("p")
        for key in ("scope", "inputRev"):
            del entry[key]
        (got,) = mathlib.read_manifest(mathlib_manifest(entry)).packages
        self.assertEqual((got.scope, got.input_rev), ("", PKG_REV))

    def test_absent_config_file_is_refused(self) -> None:
        entry = manifest_entry("pkgX")
        del entry["configFile"]
        with self.assertRaises(mathlib.UsageError) as ctx:
            mathlib.read_manifest(mathlib_manifest(entry))
        self.assertTrue(str(ctx.exception).startswith("pkgX: "), str(ctx.exception))


class ReadPackagesRulesTests(unittest.TestCase):
    """R2: every accepted field fails closed, naming the package."""

    def refuse(self, entry: dict[str, object], prefix: str) -> None:
        """The message must open with `prefix`: the package name or `package #1:`."""
        with self.assertRaises(mathlib.UsageError) as ctx:
            mathlib.read_manifest(mathlib_manifest(manifest_entry("ok"), entry))
        self.assertTrue(str(ctx.exception).startswith(prefix), str(ctx.exception))

    def test_type_must_be_git(self) -> None:
        for value in ("path", None, 3):
            entry = manifest_entry("pkgX")
            entry["type"] = value
            with self.subTest(value=value):
                self.refuse(entry, "pkgX: ")
        entry = manifest_entry("pkgX")
        del entry["type"]
        self.refuse(entry, "pkgX: ")

    def test_name_pattern(self) -> None:
        for name in ("", "-a", "a b", "a/b", "a.b", "a\n", "é", "../x"):
            entry = manifest_entry("pkgX")
            entry["name"] = name
            with self.subTest(name=name):
                self.refuse(entry, "package #1:")

    def test_name_valid_forms(self) -> None:
        got = mathlib.read_manifest(
            mathlib_manifest(manifest_entry("_a-B9"), manifest_entry("9x"))
        ).packages
        self.assertEqual([p.name for p in got], ["_a-B9", "9x"])

    def test_name_unique(self) -> None:
        with self.assertRaises(mathlib.UsageError) as ctx:
            mathlib.read_manifest(
                mathlib_manifest(manifest_entry("dup"), manifest_entry("dup"))
            )
        self.assertIn("dup", str(ctx.exception))

    def test_name_not_mathlib(self) -> None:
        with self.assertRaises(mathlib.UsageError) as ctx:
            mathlib.read_manifest(mathlib_manifest(manifest_entry("mathlib")))
        self.assertIn("mathlib", str(ctx.exception))

    def test_url_pattern(self) -> None:
        for url in (
            "http://x/y",
            "https://",
            "https://a b",
            "https://a\nb",
            "https://é.com",
            "git@github.com:a/b",
            "/local/path",
        ):
            entry = manifest_entry("pkgX")
            entry["url"] = url
            with self.subTest(url=url):
                self.refuse(entry, "pkgX: ")

    def test_config_file_allow_list(self) -> None:
        for value in ("lakefile", "../lakefile.lean", "lakefile.json", "", 3):
            entry = manifest_entry("pkgX")
            entry["configFile"] = value
            with self.subTest(value=value):
                self.refuse(entry, "pkgX: ")
        entry = manifest_entry("pkgX")
        entry["configFile"] = "lakefile.lean"
        (_, got) = mathlib.read_manifest(
            mathlib_manifest(manifest_entry("ok"), entry)
        ).packages
        self.assertEqual(got.config_file, "lakefile.lean")

    def test_scope_must_be_string_when_present(self) -> None:
        entry = manifest_entry("pkgX")
        entry["scope"] = 3
        self.refuse(entry, "pkgX: ")

    def test_input_rev_must_be_string_when_present(self) -> None:
        entry = manifest_entry("pkgX")
        entry["inputRev"] = 3
        self.refuse(entry, "pkgX: ")


class ReadManifestTests(unittest.TestCase):
    """R3: the manifest version and fixed toolchain are Mathlib's own."""

    def test_fixed_toolchain_is_a_bool_defaulting_to_false(self) -> None:
        for value, want in ((True, True), (False, False)):
            raw = json.dumps(
                {"version": "1.2.0", "fixedToolchain": value, "packages": []}
            ).encode()
            with self.subTest(value=value):
                got = mathlib.read_manifest(raw)
                self.assertIs(got.fixed_toolchain, want)
                self.assertEqual(got.version, "1.2.0")
        absent = mathlib.read_manifest(mathlib_manifest(manifest_entry("p")))
        self.assertIs(absent.fixed_toolchain, False)

    def test_bad_version_or_toolchain_refused(self) -> None:
        for doc in (
            {"packages": []},
            {"version": 1, "packages": []},
            {"version": "1.3.0", "fixedToolchain": 3, "packages": []},
            {"version": "1.3.0", "fixedToolchain": "true", "packages": []},
            {"version": "1.3.0", "fixedToolchain": None, "packages": []},
        ):
            with self.subTest(doc=doc), self.assertRaises(mathlib.UsageError):
                mathlib.read_manifest(json.dumps(doc).encode())


class RealManifestTests(TempCase):
    """R2, R3 against bytes copied from real audit runs: Mathlib's own manifest at two revs."""

    FIXTURES = REPO_ROOT / "tests" / "fixtures" / "mathlib-manifests"
    CASES = (
        ("d13f23b", "d13f23b723b8a846827a245b89c10fc7d3f11612", "1.2.0"),
        ("fc4f59e", "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "1.3.0"),
    )

    def test_real_manifests_are_read(self) -> None:
        for stem, _, version in self.CASES:
            with self.subTest(stem=stem):
                got = mathlib.read_manifest(
                    (self.FIXTURES / f"{stem}.json").read_bytes()
                )
                self.assertEqual(got.version, version)
                self.assertIs(got.fixed_toolchain, True)
                self.assertEqual(len(got.packages), 8)

    def test_generated_root_equals_the_real_one(self) -> None:
        for stem, rev, _ in self.CASES:
            with self.subTest(stem=stem):
                mathlib_doc = mathlib.read_manifest(
                    (self.FIXTURES / f"{stem}.json").read_bytes()
                )
                dest = self.root / stem
                dest.mkdir()
                mathlib.write_root(
                    dest,
                    rev,
                    mathlib_doc.packages,
                    toolchain=TS,
                    version=mathlib_doc.version,
                )
                got = json.loads((dest / "lake-manifest.json").read_bytes())
                want = json.loads((self.FIXTURES / f"{stem}.root.json").read_bytes())
                self.assertIs(got["fixedToolchain"], False)
                self.assertEqual(got, want)


class WriteRootToolchainTests(TempCase):
    def write(self, toolchain: str) -> Path:
        dest = self.root / "root-tc"
        dest.mkdir(exist_ok=True)
        mathlib.write_root(dest, REV, [], toolchain=toolchain)
        return dest

    def test_lean_toolchain_is_the_string_and_one_newline(self) -> None:
        dest = self.write("leanprover/lean4:v4.36.0")
        self.assertEqual(
            (dest / "lean-toolchain").read_bytes(), b"leanprover/lean4:v4.36.0\n"
        )

    def test_bad_toolchain_refused_before_anything_is_written(self) -> None:
        for bad in (
            "",
            "leanprover/lean4:v4.36.0\n",
            "leanprover/lean4:v4.36",
            "leanprover/lean4:v4.36.0-rc1",
            "x leanprover/lean4:v4.36.0",
        ):
            with self.subTest(bad=bad):
                dest = self.root / "bad"
                dest.mkdir(exist_ok=True)
                with self.assertRaises(mathlib.UsageError):
                    mathlib.write_root(dest, REV, [], toolchain=bad)
                self.assertEqual(list(dest.iterdir()), [])


class WriteRootTests(TempCase):
    """R3: the generated root project requires Mathlib at the rev and pins every package."""

    def setUp(self) -> None:
        super().setUp()
        self.packages = mathlib.read_manifest(
            mathlib_manifest(
                manifest_entry("batteries"), manifest_entry("Cli", "d" * 40)
            )
        ).packages
        self.dest = self.root / "root"
        self.dest.mkdir()
        mathlib.write_root(self.dest, REV, self.packages, toolchain=TS)

    def test_lakefile_requires_mathlib_at_rev(self) -> None:
        import tomllib

        doc = tomllib.loads((self.dest / "lakefile.toml").read_text(encoding="utf-8"))
        self.assertEqual(
            doc["require"],
            [
                {
                    "name": "mathlib",
                    "git": "https://github.com/leanprover-community/mathlib4",
                    "rev": REV,
                }
            ],
        )
        self.assertIn("name", doc)

    def test_manifest_lists_mathlib_then_packages(self) -> None:
        doc = json.loads((self.dest / "lake-manifest.json").read_bytes())
        self.assertEqual(doc["version"], "1.3.0")
        self.assertEqual(doc["packagesDir"], ".lake/packages")
        names = [p["name"] for p in doc["packages"]]
        self.assertEqual(names, ["mathlib", "batteries", "Cli"])
        first = doc["packages"][0]
        self.assertEqual(first["rev"], REV)
        self.assertEqual(
            first["url"], "https://github.com/leanprover-community/mathlib4"
        )
        self.assertFalse(first["inherited"])
        self.assertEqual(doc["packages"][2]["rev"], "d" * 40)
        for entry in doc["packages"][1:]:
            self.assertTrue(entry["inherited"])
            self.assertEqual(entry["type"], "git")
        for entry in doc["packages"]:
            self.assertEqual(entry["manifestFile"], "lake-manifest.json")

    def test_default_version_is_1_3_0_and_fixed_toolchain_is_json_false(self) -> None:
        doc = json.loads((self.dest / "lake-manifest.json").read_bytes())
        self.assertEqual(doc["version"], "1.3.0")
        self.assertIs(doc["fixedToolchain"], False)

    def test_copies_version(self) -> None:
        other = self.root / "v12"
        other.mkdir()
        mathlib.write_root(other, REV, self.packages, toolchain=TS, version="1.2.0")
        doc = json.loads((other / "lake-manifest.json").read_bytes())
        self.assertEqual(doc["version"], "1.2.0")

    def test_mathlib_entry_uses_lakefile_lean(self) -> None:
        doc = json.loads((self.dest / "lake-manifest.json").read_bytes())
        self.assertEqual(doc["packages"][0]["configFile"], "lakefile.lean")
        self.assertEqual(doc["packages"][0]["inputRev"], REV)

    def test_bad_rev_refused_before_any_write(self) -> None:
        empty = self.root / "empty"
        empty.mkdir()
        for rev in ("A" * 40, "a" * 39, "main", "", "a" * 40 + "\n"):
            with self.subTest(rev=rev), self.assertRaises(mathlib.UsageError):
                mathlib.write_root(empty, rev, self.packages, toolchain=TS)
            self.assertEqual(list(empty.iterdir()), [])

    def test_write_is_deterministic(self) -> None:
        other = self.root / "other"
        other.mkdir()
        mathlib.write_root(other, REV, self.packages, toolchain=TS)
        for name in ("lakefile.toml", "lake-manifest.json"):
            self.assertEqual(
                (self.dest / name).read_bytes(), (other / name).read_bytes()
            )


class GitEnvTests(unittest.TestCase):
    """R5: git runs without ambient repo selectors and without user or system config."""

    def test_strips_every_git_variable_and_nulls_config(self) -> None:
        base = {
            "GIT_DIR": "x",
            "GIT_WORK_TREE": "x",
            "GIT_COMMON_DIR": "x",
            "GIT_INDEX_FILE": "x",
            "GIT_CONFIG_GLOBAL": "/home/u/.gitconfig",
            "GIT_CONFIG_COUNT": "1",
            "GIT_CONFIG_KEY_0": "url.x.insteadOf",
            "GIT_CONFIG_VALUE_0": "y",
            "GIT_CONFIG_PARAMETERS": "'url.x.insteadOf=y'",
            "KEEP": "1",
        }
        got = mathlib.git_env(base)
        self.assertEqual(
            got,
            {
                "KEEP": "1",
                "GIT_CONFIG_GLOBAL": "/dev/null",
                "GIT_CONFIG_SYSTEM": "/dev/null",
                "GIT_TERMINAL_PROMPT": "0",
            },
        )
        self.assertIn("GIT_DIR", base)

    def test_no_credential_prompt_is_possible(self) -> None:
        got = mathlib.git_env(
            {
                "GIT_TERMINAL_PROMPT": "1",
                "GIT_ASKPASS": "x",
                "SSH_ASKPASS": "y",
                "A": "1",
            }
        )
        self.assertEqual(got["GIT_TERMINAL_PROMPT"], "0")
        self.assertNotIn("SSH_ASKPASS", got)
        self.assertNotIn("GIT_ASKPASS", got)
        self.assertEqual(got["A"], "1")

    def test_ci_from_the_host_never_reaches_git(self) -> None:
        """R16: a control run has no `CI` in any step, git steps included."""
        got = mathlib.git_env({"CI": "true", "A": "1"})
        self.assertNotIn("CI", got)
        self.assertEqual(got["A"], "1")


class BwrapArgvTests(unittest.TestCase):
    """R5: the sandbox argv per step."""

    TREE = Path("/w/tree")
    HOME = Path("/w/home")
    CMD = ("lake", "build")

    def tc(self, kind: str = "source"):
        bin_dir = (
            Path("/x/lean-src/v/prefix/bin")
            if kind == "source"
            else Path.home() / ".elan" / "toolchains" / "t" / "bin"
        )
        return mathlib.Toolchain(kind=kind, bin_dir=bin_dir, tree_manifest_sha256=None)

    def common_head(self) -> list[str]:
        return [
            "bwrap",
            "--unshare-all",
            "--new-session",
            "--die-with-parent",
            "--clearenv",
            "--proc",
            "/proc",
            "--dev",
            "/dev",
            "--tmpfs",
            "/tmp",  # nosec B108: a new tmpfs inside bwrap's private mount namespace, not a host /tmp path
            "--symlink",
            "usr/lib64",
            "/lib64",
            "--symlink",
            "usr/lib",
            "/lib",
            "--symlink",
            "usr/bin",
            "/bin",
            "--ro-bind",
            "/usr",
            "/usr",
            "--ro-bind",
            "/etc/ld.so.cache",
            "/etc/ld.so.cache",
            "--ro-bind",
            "/etc/alternatives",
            "/etc/alternatives",
            "--ro-bind",
            "/x/lean-src/v/prefix",
            "/x/lean-src/v/prefix",
            "--bind",
            "/w/home",
            "/home/builder",
            "--bind",
            "/w/tree",
            "/w/tree",
            "--chdir",
            "/w/tree",
            "--setenv",
            "PATH",
            "/x/lean-src/v/prefix/bin:/usr/bin:/bin",
            "--setenv",
            "LANG",
            "C.UTF-8",
            "--setenv",
            "HOME",
            "/home/builder",
        ]

    def argv(self, step: str, kind: str = "source", ci: bool = True) -> list[str]:
        return mathlib.bwrap_argv(
            mathlib.SandboxStep(step, self.TREE, self.CMD),
            self.tc(kind),
            self.HOME,
            ci=ci,
        )

    def test_build_whole_list(self) -> None:
        want = [*self.common_head(), "--setenv", "CI", "true", "--", "lake", "build"]
        self.assertEqual(self.argv("build"), want)
        self.assertEqual(self.argv("retry"), want)

    def test_fetch_whole_list(self) -> None:
        head = self.common_head()
        want = [
            *head[:4],
            "--share-net",
            *head[4:],
            "--setenv",
            "CI",
            "true",
            "--ro-bind",
            "/etc/ssl",
            "/etc/ssl",
            "--ro-bind",
            "/etc/resolv.conf",
            "/etc/resolv.conf",
            "--",
            "lake",
            "build",
        ]
        self.assertEqual(self.argv("fetch"), want)

    def test_ci_false_omits_ci(self) -> None:
        got = self.argv("build", ci=False)
        self.assertNotIn("CI", got)
        self.assertEqual(got, [*self.common_head(), "--", "lake", "build"])

    def test_default_sets_ci_true(self) -> None:
        got = mathlib.bwrap_argv(
            mathlib.SandboxStep("build", self.TREE, self.CMD), self.tc(), self.HOME
        )
        i = got.index("CI")
        self.assertEqual(got[i - 1 : i + 2], ["--setenv", "CI", "true"])

    def test_new_session_follows_unshare_all(self) -> None:
        for step in ("build", "retry", "fetch"):
            got = self.argv(step)
            self.assertEqual(got[got.index("--unshare-all") + 1], "--new-session")

    def test_refuses_home_and_cache_paths(self) -> None:
        home = Path.home()
        bad = [
            home,
            home / ".cache" / "mathlib",
            home / ".cache" / "mathlib" / "x",
            home / ".cache" / "lake",
            home / ".cache" / "lake" / "x" / "y",
            home / ".cache",
            home.parent,
            Path("/"),
        ]
        for path in bad:
            with self.subTest(path=path):
                with self.assertRaises(ValueError):
                    mathlib.bwrap_argv(
                        mathlib.SandboxStep("build", path, self.CMD),
                        self.tc(),
                        self.HOME,
                    )
                with self.assertRaises(ValueError):
                    mathlib.bwrap_argv(
                        mathlib.SandboxStep("build", self.TREE, self.CMD),
                        self.tc(),
                        path,
                    )

    def test_dotdot_and_symlink_into_cache_are_refused(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            tmp = Path(raw)
            cache = Path.home() / ".cache" / "mathlib"
            link = tmp / "link"
            link.symlink_to(cache)
            sneaky = [
                cache.parent / "other" / ".." / "mathlib" / "x",
                link,
                link / "sub",
            ]
            home_link = tmp / "homelink"
            home_link.symlink_to(Path.home())
            sneaky.append(home_link)
            for path in sneaky:
                with self.subTest(path=path):
                    with self.assertRaises(ValueError):
                        mathlib.bwrap_argv(
                            mathlib.SandboxStep("build", path, self.CMD),
                            self.tc(),
                            self.HOME,
                        )
                    with self.assertRaises(ValueError):
                        mathlib.bwrap_argv(
                            mathlib.SandboxStep("build", self.TREE, self.CMD),
                            self.tc(),
                            path,
                        )

    def test_symlinked_home_resolves_before_comparison(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            fake_home = Path(raw) / "h"
            real = Path(raw) / "real"
            (real / ".cache" / "mathlib").mkdir(parents=True)
            fake_home.symlink_to(real)
            with mock.patch.object(Path, "home", return_value=fake_home):
                for path in (real, real / ".cache" / "mathlib" / "x"):
                    with self.subTest(path=path), self.assertRaises(ValueError):
                        mathlib.bwrap_argv(
                            mathlib.SandboxStep("build", path, self.CMD),
                            self.tc(),
                            self.HOME,
                        )

    def test_home_refused_when_cache_is_an_external_symlink(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            base = Path(raw).resolve()
            outside = base / "outside"
            (outside / "mathlib").mkdir(parents=True)
            fake_home = base / "h"
            fake_home.mkdir()
            (fake_home / ".cache").symlink_to(outside)
            link_home = base / "homelink"
            link_home.symlink_to(fake_home)
            with mock.patch.object(Path, "home", return_value=fake_home):
                for path in (fake_home, link_home, base):
                    for slot in ("home", "tree"):
                        args = (
                            (path, self.TREE) if slot == "home" else (self.HOME, path)
                        )
                        with (
                            self.subTest(path=path, slot=slot),
                            self.assertRaises(ValueError) as ctx,
                        ):
                            mathlib.bwrap_argv(
                                mathlib.SandboxStep("build", args[1], self.CMD),
                                self.tc(),
                                args[0],
                            )
                        self.assertIn(
                            "is or contains the user's home directory",
                            str(ctx.exception),
                        )
                for path in (
                    fake_home / ".cache" / "mathlib" / "x",
                    outside / "mathlib",
                    fake_home / ".cache" / "mathlib",
                ):
                    with self.subTest(path=path), self.assertRaises(ValueError):
                        mathlib.bwrap_argv(
                            mathlib.SandboxStep("build", path, self.CMD),
                            self.tc(),
                            self.HOME,
                        )

    def test_binds_the_resolved_paths(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            base = Path(raw).resolve()
            real_tree = base / "real-tree"
            real_home = base / "real-home"
            real_tree.mkdir()
            real_home.mkdir()
            (base / "t").symlink_to(real_tree)
            (base / "h").symlink_to(real_home)
            got = mathlib.bwrap_argv(
                mathlib.SandboxStep("build", base / "t", self.CMD),
                self.tc(),
                base / "h",
            )
        self.assertIn(str(real_tree), got)
        self.assertIn(str(real_home), got)
        self.assertNotIn(str(base / "t"), got)
        self.assertNotIn(str(base / "h"), got)
        self.assertEqual(got[got.index("--chdir") + 1], str(real_tree))

    def test_accepts_sibling_of_cache_paths(self) -> None:
        tree = Path.home() / ".cache" / "mathlib-src"
        got = mathlib.bwrap_argv(
            mathlib.SandboxStep("build", tree, self.CMD), self.tc(), self.HOME
        )
        self.assertIn(str(tree), got)

    def test_only_fetch_has_network_items(self) -> None:
        for step in ("build", "retry"):
            got = self.argv(step)
            for item in ("--share-net", "/etc/ssl", "/etc/resolv.conf"):
                self.assertNotIn(item, got)

    def test_unknown_step(self) -> None:
        with self.assertRaises(ValueError):
            self.argv("deploy")

    def test_no_host_cache_bind(self) -> None:
        banned = [Path.home() / ".cache" / "mathlib", Path.home() / ".cache" / "lake"]
        for step in ("build", "retry", "fetch"):
            for kind in ("source", "release"):
                got = self.argv(step, kind)
                for i, arg in enumerate(got):
                    if arg in ("--bind", "--ro-bind"):
                        src = Path(got[i + 1])
                        for ban in banned:
                            self.assertFalse(
                                src == ban or ban in src.parents, (step, src)
                            )

    def test_elan_bound_only_for_release(self) -> None:
        def sources(argv: list[str]) -> list[str]:
            return [
                argv[i + 1] for i, a in enumerate(argv) if a in ("--bind", "--ro-bind")
            ]

        elan = str(Path.home() / ".elan")
        self.assertTrue(
            any(s.startswith(elan) for s in sources(self.argv("build", "release")))
        )
        self.assertFalse(
            any(".elan" in s for s in sources(self.argv("build", "source")))
        )

    def test_release_binds_the_prefix_above_bin(self) -> None:
        prefix = str(Path.home() / ".elan" / "toolchains" / "t")
        got = self.argv("build", "release")
        self.assertEqual(got[got.index(prefix) + 1], prefix)


class ParseLeanCommandsTests(unittest.TestCase):
    """R3: module commands come out of the `lake build -v` log, in order; the rest is ignored."""

    LAKEFILE = "trace: .> LEAN_PATH=/w/.lake/packages/Cli/.lake/build/lib/lean /x/bin/lean /w/lakefile.lean -R /w -o /w/.lake/lakefile.olean\n"

    def log(self, *lines: str) -> str:
        return "".join(lines)

    def test_two_real_commands_in_log_order(self) -> None:
        log = self.log(
            "info: starting\n",
            LOG_BEAL,
            "[1/2] Built Foo\n",
            self.LAKEFILE,
            LOG_WALK,
            "done\n",
        )
        got = mathlib.parse_lean_commands(log)
        self.assertEqual(
            [c.module for c in got],
            [
                "Batteries.Tactic.OpenPrivate",
                "Mathlib.Combinatorics.SimpleGraph.Walk.Operations",
            ],
        )
        walk = got[1]
        self.assertTrue(
            walk.lean_path.startswith("/w/.lake/packages/Cli/.lake/build/lib/lean:")
        )
        self.assertNotIn(" ", walk.lean_path)
        self.assertTrue(walk.argv[0].endswith("/bin/lean"))
        self.assertEqual(walk.argv[-1], "--json")
        self.assertIn("--setup", walk.argv)
        self.assertNotIn("LEAN_PATH", " ".join(walk.argv))

    def test_lakefile_elaboration_line_is_ignored(self) -> None:
        self.assertEqual(mathlib.parse_lean_commands(self.LAKEFILE), [])

    def test_unrelated_text_is_ignored(self) -> None:
        self.assertEqual(
            mathlib.parse_lean_commands("trace: .> git fetch\nwarning: x\n\n"), []
        )
        self.assertEqual(mathlib.parse_lean_commands(""), [])

    def test_unparseable_setup_line_raises_naming_the_line(self) -> None:
        head = "trace: .> LEAN_PATH=/a /x/bin/lean f.lean"
        for tail in (
            " --setup",
            " --setup /w/.lake/build/ir/Foo.json --json",
            " --setup /w/other/Foo.setup.json --json",
            " --setup /w/.lake/build/ir/.setup.json --json",
        ):
            line = head + tail
            with self.subTest(tail=tail), self.assertRaises(mathlib.BuildError) as ctx:
                mathlib.parse_lean_commands("ok\n" + line + "\nmore\n")
            self.assertIn(line, str(ctx.exception))

    def test_backslash_and_quote_survive_verbatim(self) -> None:
        line = (
            "trace: .> LEAN_PATH=/a\\b:/c\"d /x/bin/lean f's.lean "
            "--setup /w/p'q\\r/.lake/build/ir/Foo/Bar.setup.json --json\n"
        )
        (cmd,) = mathlib.parse_lean_commands(line)
        self.assertEqual(cmd.lean_path, '/a\\b:/c"d')
        self.assertEqual(cmd.module, "Foo.Bar")
        self.assertEqual(
            cmd.argv,
            (
                "/x/bin/lean",
                "f's.lean",
                "--setup",
                "/w/p'q\\r/.lake/build/ir/Foo/Bar.setup.json",
                "--json",
            ),
        )

    def test_double_space_is_kept_as_an_empty_word(self) -> None:
        line = (
            "trace: .> LEAN_PATH=/a /x/bin/lean  f.lean --setup "
            "/w/.lake/build/ir/Foo.setup.json --json\n"
        )
        (cmd,) = mathlib.parse_lean_commands(line)
        self.assertEqual(cmd.argv[:3], ("/x/bin/lean", "", "f.lean"))

    def test_module_anchors_on_last_lake_build_ir(self) -> None:
        line = (
            "trace: .> LEAN_PATH=/a /x/bin/lean f.lean --setup "
            "/w/.lake/build/ir/tree/.lake/build/ir/Foo/Baz.setup.json --json\n"
        )
        (cmd,) = mathlib.parse_lean_commands(line)
        self.assertEqual(cmd.module, "Foo.Baz")


class BwrapExtraEnvTests(unittest.TestCase):
    TC = mathlib.Toolchain(
        kind="source",
        bin_dir=Path("/x/lean-src/v/prefix/bin"),
        tree_manifest_sha256=None,
    )

    def argv(self, **kw):
        step = mathlib.SandboxStep(
            "retry", Path("/w/tree"), ("lean", "a.lean"), kw.get("extra_env")
        )
        return mathlib.bwrap_argv(step, self.TC, Path("/w/home"))

    def test_lean_path_is_set_inside_the_sandbox(self) -> None:
        got = self.argv(extra_env={"LEAN_PATH": "/a:/b"})
        index = got.index("LEAN_PATH")
        self.assertEqual(got[index - 1 : index + 2], ["--setenv", "LEAN_PATH", "/a:/b"])

    def test_default_has_no_lean_path(self) -> None:
        self.assertNotIn("LEAN_PATH", self.argv())

    def test_any_other_variable_is_refused(self) -> None:
        with self.assertRaises(ValueError):
            self.argv(extra_env={"PATH": "/evil"})


class ParameterObjectTests(unittest.TestCase):
    def test_sandbox_step_is_frozen(self) -> None:
        step = mathlib.SandboxStep("build", Path("/w/tree"), ("lake", "build"))
        with self.assertRaises(dataclasses.FrozenInstanceError):
            step.name = "fetch"  # type: ignore[misc]

    def test_build_request_is_frozen(self) -> None:
        request = mathlib.BuildRequest("fam", Path("/r"), Path("/c"), Path("/e"))
        with self.assertRaises(dataclasses.FrozenInstanceError):
            request.family = "other"  # type: ignore[misc]


class ModuleOfKeyTests(unittest.TestCase):
    def test_lib_and_ir_keys_map_to_the_module(self) -> None:
        for key in (
            "mathlib/lib/lean/A/B/C.olean",
            "mathlib/lib/lean/A/B/C.ilean",
            "mathlib/lib/lean/A/B/C.olean.server",
            "mathlib/ir/A/B/C.c",
        ):
            self.assertEqual(mathlib.module_of_key(key), "A.B.C", key)

    def test_top_level_module(self) -> None:
        self.assertEqual(mathlib.module_of_key("p/lib/lean/Mathlib.olean"), "Mathlib")

    def test_other_keys_map_to_none(self) -> None:
        for key in (
            "p/lib/libfoo.a",
            "p/other/A.olean",
            "p",
            "p/ir/",
            "p/ir",
            "p/lib/lean",
            "p/lib/lean//A.olean",
            "p/lib/lean/.x",
        ):
            self.assertIsNone(mathlib.module_of_key(key), key)


class MachineTests(TempCase):
    """`_machine` reads the cpu model from a cpuinfo path and always reports the platform."""

    def test_model_name_line_gives_the_cpu(self) -> None:
        cpuinfo = self.root / "cpuinfo"
        cpuinfo.write_text("processor\t: 0\nmodel name\t: Fancy CPU 9000\nflags\t: x\n")
        got = mathlib._machine(cpuinfo)
        self.assertEqual(got["cpu"], "Fancy CPU 9000")
        self.assertEqual(got["platform"], platform.platform())

    def test_no_model_name_line_gives_an_empty_cpu(self) -> None:
        cpuinfo = self.root / "cpuinfo"
        cpuinfo.write_text("processor\t: 0\nflags\t: x\n")
        got = mathlib._machine(cpuinfo)
        self.assertEqual(got["cpu"], "")
        self.assertEqual(got["platform"], platform.platform())

    def test_a_missing_cpuinfo_gives_an_empty_cpu(self) -> None:
        got = mathlib._machine(self.root / "absent")
        self.assertEqual(got["cpu"], "")
        self.assertEqual(got["platform"], platform.platform())


REV = "a" * 40
TS = "leanprover/lean4:v4.34.1"


def mod_files(pkg: str, module: str, tag: str) -> dict[str, bytes]:
    rel = module.replace(".", "/")
    return {
        f"{pkg}/lib/lean/{rel}.olean": f"olean-{tag}".encode(),
        f"{pkg}/ir/{rel}.c": f"c-{tag}".encode(),
    }


def write_files(tree: Path, files: Mapping[str, bytes | Path]) -> None:
    """Write each key's file under `tree`; a Path value makes the key a symlink to it."""
    for key, data in files.items():
        pkg, _, rest = key.partition("/")
        build = tree / ".lake" / "packages" / pkg / ".lake" / "build"
        if isinstance(data, Path):
            (build / rest).parent.mkdir(parents=True, exist_ok=True)
            (build / rest).symlink_to(data)
        else:
            put(build, rest, data)


FAIL_TEXT = "".join(f"line {n}\n" for n in range(40))


class FakeRunner:
    """Stands in for git, lake, lean and bwrap: nothing real runs."""

    def __init__(self) -> None:
        self.calls: list[tuple[list[str], Path | None, dict[str, str] | None]] = []
        self.modules: dict[str, str] = {}  # module -> package, in log order
        self.first: dict[str, bytes] = {}
        self.cache: dict[str, bytes] = {}
        self.attempts: dict[str, list[tuple[int, Mapping[str, bytes | Path]]]] = {}
        self.fail: set[str] = set()
        self.fail_text = ""  # written to the log of a failing step, when not empty
        self.manifest = mathlib_manifest(manifest_entry("batteries"))
        self.retry_log: list[tuple[str, int, list[str], dict[str, bool]]] = []
        self.trees: list[Path] = []
        self.fetch_toolchains: list[tuple[str, bytes | None]] = []
        self.retry_hook: Callable[[str, Path], None] | None = None
        self.call_hook: Callable[[list[str]], None] | None = None
        self.homes: list[
            tuple[str, Path, list[str]]
        ] = []  # step, home, entries at call

    def add(self, module: str, first: str, cache: str, pkg: str = "batteries") -> None:
        self.modules[module] = pkg
        self.first.update(mod_files(pkg, module, first))
        self.cache.update(mod_files(pkg, module, cache))

    @staticmethod
    def tree_of(argv: list[str]) -> Path:
        return Path(argv[argv.index("--chdir") + 1])

    def run(self, argv, *, cwd=None, env=None, log=None) -> int:
        argv = list(argv)
        self.calls.append((argv, cwd, None if env is None else dict(env)))
        if self.call_hook is not None:
            self.call_hook(argv)
        if argv[0] == "bwrap":
            home = Path(argv[argv.index("/home/builder") - 1])
            step = (
                "fetch"
                if "--share-net" in argv
                else ("build" if "--setup" not in argv else "retry")
            )
            self.homes.append((step, home, sorted(p.name for p in home.iterdir())))
        rc = self.dispatch(argv, log)
        if rc != 0 and log is not None and self.fail_text:
            log.write_text(self.fail_text, encoding="utf-8")
        return rc

    def dispatch(self, argv: list[str], log: Path | None) -> int:
        if argv[0] == "git":
            return self.git(argv)
        if "--share-net" in argv:
            return self.fetch(argv)
        if "build" in argv[argv.index("--") :][:3]:
            return self.build(argv, log)
        return self.retry(argv)

    def git(self, argv: list[str]) -> int:
        if "clone" in argv:
            url, dest = argv[-2], Path(argv[-1])
            is_mathlib = url == mathlib.MATHLIB_URL
            if ("clone-mathlib" if is_mathlib else "clone-pkg") in self.fail:
                return 128
            dest.mkdir(parents=True)
            if is_mathlib:
                (dest / "lake-manifest.json").write_bytes(self.manifest)
            return 0
        return 1 if "checkout" in self.fail else 0

    def build(self, argv: list[str], log: Path | None) -> int:
        tree = self.tree_of(argv)
        self.trees.append(tree)
        if "build" in self.fail:
            return 1
        write_files(tree, self.first)
        assert log is not None
        lines = []
        for module, pkg in self.modules.items():
            rel = module.replace(".", "/")
            ir = f"{tree}/.lake/packages/{pkg}/.lake/build/ir/{rel}"
            lines.append(
                f"trace: .> LEAN_PATH=/lp:/lq /t/bin/lean /s/{rel}.lean -o /o.olean "
                f"--setup {ir}.setup.json --json\n"
            )
        log.write_text("".join(lines), encoding="utf-8")
        return 0

    def fetch(self, argv: list[str]) -> int:
        tree = self.tree_of(argv)
        src = tree.parent / "src" / "lean-toolchain"
        self.fetch_toolchains.append(
            (
                tree.name,
                (tree / "lean-toolchain").read_bytes()
                if (tree / "lean-toolchain").is_file()
                else None,
            )
        )
        self.fetch_toolchains.append(
            ("src", src.read_bytes() if src.is_file() else None)
        )
        if "fetch" in self.fail:
            return 1
        write_files(self.tree_of(argv), self.cache)
        return 0

    def retry(self, argv: list[str]) -> int:
        tree = self.tree_of(argv)
        setup = argv[argv.index("--setup") + 1]
        module = mathlib._module_of(setup)
        assert module is not None
        n = 1 + sum(1 for entry in self.retry_log if entry[0] == module)
        seen = {
            key: (
                tree
                / ".lake/packages"
                / key.split("/", 1)[0]
                / ".lake/build"
                / key.split("/", 1)[1]
            ).exists()
            for key in self.first
            if mathlib.module_of_key(key) == module
        }
        if self.retry_hook is not None:
            self.retry_hook(module, tree)
        plan = self.attempts[module]
        rc, files = plan[min(n, len(plan)) - 1]
        write_files(tree, files)
        lean_path = argv[argv.index("LEAN_PATH") + 1] if "LEAN_PATH" in argv else ""
        self.retry_log.append((module, n, [lean_path], seen))
        return rc

    def git_argvs(self) -> list[list[str]]:
        return [argv for argv, _, _ in self.calls if argv[0] == "git"]


class BuilderCase(TempCase):
    def setUp(self) -> None:
        super().setUp()
        self.repo = self.root / "repo"
        self.cache_root = self.root / "cache"
        self.elan = self.root / "elan"
        (self.repo / "audits" / "fam").mkdir(parents=True)
        shutil.copy(TOOLS, self.repo / "audits" / "tools.json")
        shutil.copytree(TOOLS.parent / "patches", self.repo / "audits" / "patches")
        self.write_audit({"toolchain": TS, "mathlib_rev": REV})
        self.src_root = self.cache_root / "audit-tools" / "mathlib-src"

    def write_audit(self, doc: dict[str, object]) -> None:
        (self.repo / "audits" / "fam" / "audit.json").write_text(json.dumps(doc))

    def build(self, fake: FakeRunner, *, ci: bool = True, family: str = "fam"):
        out, err = io.StringIO(), io.StringIO()
        request = mathlib.BuildRequest(
            family, self.repo, self.cache_root, self.elan, ci=ci
        )
        code = mathlib.build(request, runner=fake, out=out, err=err)
        return code, out.getvalue(), err.getvalue()

    def published(self, name: str) -> dict:
        return json.loads((self.src_root / REV / name).read_text())

    def scratch_dirs(self) -> list[str]:
        return sorted(p.name for p in self.src_root.glob(".scratch-*"))


class BuildHappyPathTests(BuilderCase):
    def fake(self) -> FakeRunner:
        fake = FakeRunner()
        fake.add("Batteries.Tactic.Foo", "same", "same")
        fake.add("Batteries.Bar", "same2", "same2")
        return fake

    def test_publishes_both_records_and_prints_the_pin(self) -> None:
        code, out, err = self.build(self.fake())
        self.assertEqual((code, err), (0, ""))
        manifest_path = self.src_root / REV / "MANIFEST.json"
        digest = sha(manifest_path.read_bytes())
        self.assertIn(
            f'"mathlib": {{"{REV}": {{"toolchain": "{TS}", "manifest_sha256": "{digest}"}}}}',
            out,
        )
        self.assertTrue((self.src_root / REV / "BUILD.json").is_file())
        self.assertEqual(self.scratch_dirs(), [])
        self.assertEqual(
            sorted(p.name for p in (self.src_root / REV).iterdir()),
            ["BUILD.json", "MANIFEST.json"],
        )

    def test_lean_toolchain_in_src_and_cache_at_the_fetch_step(self) -> None:
        fake = self.fake()
        self.build(fake)
        want = f"{TS}\n".encode()
        self.assertEqual(fake.fetch_toolchains, [("cache", want), ("src", want)])

    def test_manifest_holds_source_hashes_and_packages(self) -> None:
        fake = self.fake()
        self.build(fake)
        doc = self.published("MANIFEST.json")
        want = {k: sha(v) for k, v in fake.first.items()}
        self.assertEqual(dict(doc["files"]), want)
        self.assertEqual(doc["rev"], REV)
        self.assertEqual(doc["toolchain"], TS)
        self.assertEqual(
            doc["packages"],
            [
                {"name": "batteries", "commit": PKG_REV},
                {"name": "mathlib", "commit": REV},
            ],
        )

    def test_provenance_manifest_carries_the_source_hash_not_the_cache_hash(
        self,
    ) -> None:
        fake = FakeRunner()
        fake.add("Batteries.Foo", "src", "cac")
        passing = mathlib.Comparison(differing=[], one_sided=[], problems=[])
        with mock.patch.object(mathlib, "compare", return_value=passing):
            code, _, _ = self.build(fake)
        self.assertEqual(code, 0)
        files = dict(self.published("MANIFEST.json")["files"])
        for key, data in fake.first.items():
            self.assertEqual(files[key], sha(data))
            self.assertNotEqual(files[key], sha(fake.cache[key]))

    def test_first_build_sha_equals_manifest_list_without_retry(self) -> None:
        self.build(self.fake())
        files = dict(self.published("MANIFEST.json")["files"])
        build = self.published("BUILD.json")
        self.assertEqual(build["first_build_sha256"], mathlib.list_sha256(files))
        self.assertEqual(build["retried"], {})
        self.assertIn("machine", build)
        self.assertTrue(set(build["timings"]) >= {"build", "fetch_cache"})

    def test_rerun_replaces_both_records(self) -> None:
        stale = self.src_root / REV
        stale.mkdir(parents=True)
        (stale / "MANIFEST.json").write_text("stale")
        (stale / "BUILD.json").write_text("stale")
        code, _, _ = self.build(self.fake())
        self.assertEqual(code, 0)
        self.assertEqual(self.published("MANIFEST.json")["rev"], REV)
        self.assertIn("machine", self.published("BUILD.json"))

    def test_sandbox_and_git_environment(self) -> None:
        fake = self.fake()
        self.build(fake)
        for _, _, env in fake.calls:
            assert env is not None
            self.assertNotIn("GIT_DIR", env)
            self.assertEqual(env["GIT_CONFIG_GLOBAL"], "/dev/null")
        steps = [argv for argv, _, _ in fake.calls if argv[0] == "bwrap"]
        self.assertEqual(len(steps), 2)
        self.assertNotIn("--share-net", steps[0])
        self.assertIn("--share-net", steps[1])
        self.assertEqual(steps[0][-5:], ["lake", "build", "-v", "Mathlib", "cache"])
        self.assertEqual(steps[1][-4:], ["lake", "exe", "cache", "get"])
        self.assertEqual(len(fake.trees), 1)
        self.assertTrue(str(fake.trees[0]).endswith("/src"))

    def test_every_clone_has_double_dash_before_the_url(self) -> None:
        fake = self.fake()
        self.build(fake)
        clones = [a for a in fake.git_argvs() if "clone" in a]
        self.assertEqual(len(clones), 2)
        for argv in clones:
            self.assertEqual(argv[argv.index("--") + 1], argv[-2])
            self.assertTrue(argv[-2].startswith("https://"))
        for argv in fake.git_argvs():
            self.assertIn("--", argv)

    def test_ci_unset_control_run_publishes_nothing(self) -> None:
        fake = self.fake()
        code, out, _ = self.build(fake, ci=False)
        self.assertEqual(code, 0)
        self.assertIn("control run: CI unset, nothing published", out)
        self.assertNotIn('"mathlib"', out)
        self.assertFalse((self.src_root / REV).exists())
        for argv, _, _ in fake.calls:
            if argv[0] == "bwrap":
                self.assertNotIn("CI", argv)
        self.assertEqual(self.scratch_dirs(), [])


class BuildControlAndPublishTests(BuilderCase):
    def fake(self) -> FakeRunner:
        fake = FakeRunner()
        fake.add("Batteries.Foo", "same", "same")
        return fake

    def test_control_line_is_printed_when_the_run_fails(self) -> None:
        fake = self.fake()
        fake.fail.add("build")
        code, out, _ = self.build(fake, ci=False)
        self.assertEqual(code, 1)
        self.assertIn("control run: CI unset, nothing published", out)
        self.assertFalse((self.src_root / REV).exists())

    def test_control_line_is_printed_on_a_usage_error(self) -> None:
        self.write_audit({"toolchain": TS})
        _, out, _ = self.build(self.fake(), ci=False)
        self.assertIn("control run: CI unset, nothing published", out)

    def test_normal_run_has_no_control_line(self) -> None:
        _, out, _ = self.build(self.fake())
        self.assertNotIn("control run", out)

    def test_publish_replaces_after_both_temps_are_written(self) -> None:
        calls: list[tuple[str, str]] = []
        real = os.replace

        def spy(src, dst):
            calls.append((Path(src).name, Path(dst).name))
            self.assertTrue((self.src_root / REV / "BUILD.json.tmp").exists())
            return real(src, dst)

        with mock.patch.object(mathlib.os, "replace", spy):
            self.assertEqual(self.build(self.fake())[0], 0)
        self.assertEqual(
            calls,
            [("MANIFEST.json.tmp", "MANIFEST.json"), ("BUILD.json.tmp", "BUILD.json")],
        )

    def test_failure_writing_build_json_leaves_the_directory_unchanged(self) -> None:
        dest = self.src_root / REV
        dest.mkdir(parents=True)
        (dest / "MANIFEST.json").write_text("old manifest")
        (dest / "BUILD.json").write_text("old build")
        (dest / "BUILD.json.tmp").mkdir()  # makes writing BUILD.json.tmp fail
        before = sorted(p.name for p in dest.iterdir())
        code, _, err = self.build(self.fake())
        self.assertEqual(code, 1)
        self.assertIn("BUILD.json.tmp", err)
        self.assertEqual(sorted(p.name for p in dest.iterdir()), before)
        self.assertEqual((dest / "MANIFEST.json").read_text(), "old manifest")
        self.assertEqual((dest / "BUILD.json").read_text(), "old build")

    def test_lock_is_held_while_the_steps_run(self) -> None:
        fake = self.fake()
        seen: list[bool] = []

        def probe(_argv: list[str]) -> None:
            with (self.src_root / ".lock").open("a") as handle:
                try:
                    fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    seen.append(True)
                else:
                    seen.append(False)

        fake.call_hook = probe
        self.assertEqual(self.build(fake)[0], 0)
        self.assertTrue(seen)
        self.assertTrue(all(seen))

    def test_manifest_bytes_do_not_depend_on_the_retry_or_the_machine(self) -> None:
        plain = self.fake()
        retried = FakeRunner()
        retried.add("Batteries.Foo", "other", "same")
        retried.attempts["Batteries.Foo"] = [
            (0, mod_files("batteries", "Batteries.Foo", "wrong")),
            (0, mod_files("batteries", "Batteries.Foo", "same")),
        ]
        blobs = []
        for name, fake in (("a", plain), ("b", retried)):
            self.cache_root = self.root / f"cache-{name}"
            self.src_root = self.cache_root / "audit-tools" / "mathlib-src"
            with mock.patch.object(mathlib, "_machine", return_value={"cpu": name}):
                self.assertEqual(self.build(fake)[0], 0)
            blobs.append((self.src_root / REV / "MANIFEST.json").read_bytes())
            self.assertEqual(self.published("BUILD.json")["machine"], {"cpu": name})
        self.assertEqual(blobs[0], blobs[1])


class BuildHomeAndErrorTests(BuilderCase):
    def fake(self) -> FakeRunner:
        fake = FakeRunner()
        fake.add("B.One", "first", "cache")
        fake.attempts["B.One"] = [
            (0, mod_files("batteries", "B.One", "wrong")),
            (0, mod_files("batteries", "B.One", "cache")),
        ]
        return fake

    def test_every_step_gets_its_own_fresh_empty_home(self) -> None:
        fake = self.fake()
        self.assertEqual(self.build(fake)[0], 0)
        steps = [step for step, _, _ in fake.homes]
        self.assertEqual(steps, ["build", "fetch", "retry", "retry"])
        homes = [home for _, home, _ in fake.homes]
        self.assertEqual(len(set(homes)), 4)
        for _, _, entries in fake.homes:
            self.assertEqual(entries, [])
        fetch_home = homes[1]
        for argv, _, _ in fake.calls:
            if argv[0] == "bwrap" and "--share-net" not in argv:
                self.assertNotIn(str(fetch_home), argv)

    def test_refused_host_path_is_2(self) -> None:
        with mock.patch.object(
            mathlib, "_refuse_host_path", side_effect=ValueError("no home")
        ):
            code, _, err = self.build(self.fake())
        self.assertEqual(code, 2)
        self.assertIn("no home", err)

    def test_cache_copy_failure_is_3(self) -> None:
        with mock.patch.object(
            mathlib.shutil, "copytree", side_effect=OSError("disk full")
        ):
            code, _, err = self.build(self.fake())
        self.assertEqual(code, 3)
        self.assertIn("disk full", err)

    def test_other_oserror_is_1_with_a_message(self) -> None:
        with mock.patch.object(
            mathlib, "compared_set", side_effect=OSError("io error")
        ):
            code, _, err = self.build(self.fake())
        self.assertEqual(code, 1)
        self.assertIn("io error", err)
        self.assertEqual(self.scratch_dirs(), [])

    def test_family_must_be_a_plain_name(self) -> None:
        for family in ("../x", "A", "-x", "a/b", ""):
            fake = self.fake()
            code, _, err = self.build(fake, family=family)
            self.assertEqual(code, 2, family)
            self.assertIn("family", err)
            self.assertEqual(fake.calls, [])


class BuildFailureTests(BuilderCase):
    def fake(self) -> FakeRunner:
        fake = FakeRunner()
        fake.add("Batteries.Foo", "same", "same")
        return fake

    def check_nothing_published(self) -> None:
        self.assertFalse((self.src_root / REV).exists())
        self.assertEqual(self.scratch_dirs(), [])

    def test_mathlib_clone_failure_is_3(self) -> None:
        fake = self.fake()
        fake.fail.add("clone-mathlib")
        code, _, err = self.build(fake)
        self.assertEqual(code, 3)
        self.assertIn("clone", err)
        self.check_nothing_published()

    def test_package_clone_failure_is_3(self) -> None:
        fake = self.fake()
        fake.fail.add("clone-pkg")
        self.assertEqual(self.build(fake)[0], 3)
        self.check_nothing_published()

    def test_checkout_failure_is_3(self) -> None:
        fake = self.fake()
        fake.fail.add("checkout")
        self.assertEqual(self.build(fake)[0], 3)

    def test_build_failure_is_1(self) -> None:
        fake = self.fake()
        fake.fail.add("build")
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertIn("build", err)
        self.check_nothing_published()

    def test_fetch_failure_is_3(self) -> None:
        fake = self.fake()
        fake.fail.add("fetch")
        self.assertEqual(self.build(fake)[0], 3)
        self.check_nothing_published()

    def check_log_kept(self, name: str, err: str) -> None:
        (failed,) = self.src_root.glob(f"failed-{REV}-*")
        kept = failed / name
        self.assertEqual(kept.read_text(), FAIL_TEXT)
        self.assertIn(str(kept), err)
        self.assertEqual(self.scratch_dirs(), [])

    def failing(self, kind: str) -> FakeRunner:
        fake = self.fake()
        fake.fail.add(kind)
        fake.fail_text = FAIL_TEXT
        return fake

    def test_build_failure_keeps_the_whole_log(self) -> None:
        code, _, err = self.build(self.failing("build"))
        self.assertEqual(code, 1)
        self.check_log_kept("build.log", err)

    def test_fetch_failure_keeps_the_whole_log(self) -> None:
        code, _, err = self.build(self.failing("fetch"))
        self.assertEqual(code, 3)
        self.check_log_kept("cache.log", err)

    def test_clone_failure_keeps_the_whole_log(self) -> None:
        code, _, err = self.build(self.failing("clone-mathlib"))
        self.assertEqual(code, 3)
        self.check_log_kept("mathlib-clone.log", err)

    def test_control_run_failure_keeps_the_log_too(self) -> None:
        code, _, err = self.build(self.failing("build"), ci=False)
        self.assertEqual(code, 1)
        self.check_log_kept("build.log", err)

    def test_unkeepable_log_still_reports_the_step_code(self) -> None:
        with mock.patch.object(mathlib.shutil, "copyfile", side_effect=OSError("full")):
            code, _, err = self.build(self.failing("build"))
        self.assertEqual(code, 1)
        self.assertIn("lake build failed", err)
        self.assertIn("full log not kept: full", err)
        self.assertEqual(self.scratch_dirs(), [])

    def test_bad_mathlib_rev_is_2(self) -> None:
        self.write_audit({"toolchain": TS, "mathlib_rev": "ABC"})
        fake = self.fake()
        code, _, err = self.build(fake)
        self.assertEqual(code, 2)
        self.assertIn("mathlib_rev", err)
        self.assertEqual(fake.calls, [])

    def test_missing_fields_and_family_are_2(self) -> None:
        self.write_audit({"toolchain": TS})
        self.assertEqual(self.build(self.fake())[0], 2)
        self.write_audit({"mathlib_rev": REV})
        self.assertEqual(self.build(self.fake())[0], 2)
        self.assertEqual(self.build(self.fake(), family="nope")[0], 2)

    def test_audit_json_that_is_not_an_object_or_not_json_is_2(self) -> None:
        for text in ("[]", "{"):
            self.write_audit({})
            (self.repo / "audits" / "fam" / "audit.json").write_text(text)
            fake = self.fake()
            code, _, err = self.build(fake)
            with self.subTest(text=text):
                self.assertEqual(code, 2)
                self.assertIn("audit.json", err)
                self.assertEqual(fake.calls, [])

    def test_unpinned_package_is_2_before_build(self) -> None:
        fake = self.fake()
        fake.manifest = mathlib_manifest(manifest_entry("batteries", rev="main"))
        code, _, _ = self.build(fake)
        self.assertEqual(code, 2)
        self.assertFalse(any(a[0] == "bwrap" for a, _, _ in fake.calls))

    def test_lock_held_is_2_naming_the_lock(self) -> None:
        self.src_root.mkdir(parents=True)
        lock = self.src_root / ".lock"
        with lock.open("w") as handle:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            code, _, err = self.build(self.fake())
        self.assertEqual(code, 2)
        self.assertIn(str(lock), err)

    def test_stale_scratch_is_swept_and_other_entries_kept(self) -> None:
        stale = self.src_root / ".scratch-1"
        put(stale, "src/x", b"1")
        (self.src_root / ".scratch-2").write_text("file")
        keep = self.src_root / "keep-me"
        put(keep, "f")
        other = self.src_root / "failed-old"
        put(other, "f")
        self.assertEqual(self.build(self.fake())[0], 0)
        self.assertFalse(stale.exists())
        self.assertFalse((self.src_root / ".scratch-2").exists())
        self.assertTrue(keep.is_dir() and other.is_dir())

    def test_selecting_a_toolchain_that_fails_is_2(self) -> None:
        self.write_audit({"toolchain": "leanprover/lean4:v9.9.9", "mathlib_rev": REV})
        self.assertEqual(self.build(self.fake())[0], 2)

    def test_comparison_problems_are_1(self) -> None:
        fake = self.fake()
        fake.cache.update(mod_files("batteries", "Batteries.Extra", "x"))
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertIn("present on one side only", err)
        self.check_nothing_published()

    def test_differing_key_without_a_module_is_1(self) -> None:
        fake = self.fake()
        fake.first["batteries/lib/libfoo.a"] = b"1"
        fake.cache["batteries/lib/libfoo.a"] = b"2"
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertIn("libfoo.a", err)

    def test_differing_module_without_a_lean_command_is_1(self) -> None:
        fake = FakeRunner()
        fake.add("Batteries.Foo", "a", "b")
        fake.modules.clear()
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertIn("Batteries.Foo", err)


class BuildRetryTests(BuilderCase):
    def differing(self, *modules: str) -> FakeRunner:
        fake = FakeRunner()
        for module in modules:
            fake.add(module, "first", "cache")
        return fake

    def good(self, fake: FakeRunner, module: str):
        return (
            0,
            {k: v for k, v in fake.cache.items() if mathlib.module_of_key(k) == module},
        )

    def bad(self, module: str, tag: str):
        return (0, mod_files("batteries", module, tag))

    def test_match_on_second_attempt_is_recorded_in_build_only(self) -> None:
        fake = self.differing("B.One")
        fake.attempts["B.One"] = [self.bad("B.One", "wrong"), self.good(fake, "B.One")]
        code, _, _ = self.build(fake)
        self.assertEqual(code, 0)
        self.assertEqual(self.published("BUILD.json")["retried"], {"B.One": 2})
        files = dict(self.published("MANIFEST.json")["files"])
        for key, data in fake.cache.items():
            self.assertEqual(files[key], sha(data))
        self.assertNotIn("retried", json.dumps(self.published("MANIFEST.json")))
        first = {k: sha(v) for k, v in fake.first.items()}
        self.assertEqual(
            self.published("BUILD.json")["first_build_sha256"],
            mathlib.list_sha256(first),
        )

    def test_retry_uses_the_logged_lean_path_and_argv(self) -> None:
        fake = self.differing("B.One")
        fake.attempts["B.One"] = [self.good(fake, "B.One")]
        self.build(fake)
        argv = next(a for a, _, _ in fake.calls if "--setup" in a)
        self.assertEqual(argv[argv.index("LEAN_PATH") + 1], "/lp:/lq")
        self.assertEqual(argv[argv.index("--") + 1], "/t/bin/lean")
        self.assertNotIn("--share-net", argv)

    def test_exactly_twenty_attempts_then_failed_dir_and_exit_1(self) -> None:
        fake = self.differing("B.One")
        fake.attempts["B.One"] = [self.bad("B.One", "wrong")]
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertEqual(len(fake.retry_log), 20)
        self.assertIn("B.One", err)
        for key, data in mod_files("batteries", "B.One", "wrong").items():
            self.assertIn(key, err)
            self.assertIn(sha(data), err)
            self.assertIn(sha(fake.cache[key]), err)
        (failed,) = self.src_root.glob(f"failed-{REV}-*")
        self.assertRegex(failed.name, rf"^failed-{REV}-\d{{8}}T\d{{6}}Z$")
        module_dir = failed / "B.One"
        self.assertEqual(
            sorted(p.name for p in module_dir.iterdir() if p.name != "cache"),
            sorted(str(n) for n in range(1, 21)),
        )
        key = "batteries/lib/lean/B/One.olean"
        self.assertEqual((module_dir / "7" / key).read_bytes(), b"olean-wrong")
        self.assertEqual((module_dir / "cache" / key).read_bytes(), b"olean-cache")
        self.assertFalse((self.src_root / REV).exists())
        self.assertEqual(self.scratch_dirs(), [])

    def test_failed_exit_does_not_stop_the_other_module(self) -> None:
        fake = self.differing("B.One", "B.Two")
        fake.attempts["B.One"] = [self.bad("B.One", "wrong")]
        fake.attempts["B.Two"] = [self.good(fake, "B.Two")]
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertEqual(sum(1 for e in fake.retry_log if e[0] == "B.One"), 20)
        self.assertEqual(sum(1 for e in fake.retry_log if e[0] == "B.Two"), 1)
        self.assertIn("B.One", err)
        self.assertNotIn("B.Two:", err)

    def test_nonzero_lean_exit_fails_the_module_at_once(self) -> None:
        fake = self.differing("B.One", "B.Two")
        fake.attempts["B.One"] = [(3, self.good(fake, "B.One")[1])]
        fake.attempts["B.Two"] = [self.good(fake, "B.Two")]
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertEqual(sum(1 for e in fake.retry_log if e[0] == "B.One"), 1)
        self.assertEqual(sum(1 for e in fake.retry_log if e[0] == "B.Two"), 1)
        self.assertIn("B.One", err)
        self.assertIn("exit 3", err)
        self.assertFalse((self.src_root / REV).exists())

    def test_attempt_leaving_a_cache_file_unwritten_fails_the_module_at_once(
        self,
    ) -> None:
        fake = self.differing("B.One")
        partial = {k: v for k, v in fake.cache.items() if k.endswith(".olean")}
        fake.attempts["B.One"] = [(0, partial), self.good(fake, "B.One")]
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertEqual(len(fake.retry_log), 1)
        self.assertIn("batteries/ir/B/One.c", err)
        self.assertNotIn("batteries/lib/lean/B/One.olean", err)

    def test_a_crash_after_a_wrong_attempt_keeps_attempts_and_cache(self) -> None:
        fake = self.differing("B.One")
        only_c = {k: v for k, v in fake.cache.items() if k.endswith(".c")}
        fake.attempts["B.One"] = [self.bad("B.One", "wrong"), (1, only_c)]
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertEqual(len(fake.retry_log), 2)
        (failed,) = self.src_root.glob(f"failed-{REV}-*")
        module_dir = failed / "B.One"
        self.assertEqual(
            sorted(p.name for p in module_dir.iterdir()), ["1", "2", "cache"]
        )
        key = "batteries/lib/lean/B/One.olean"
        self.assertEqual((module_dir / "1" / key).read_bytes(), b"olean-wrong")
        self.assertFalse((module_dir / "2" / key).exists())
        self.assertEqual((module_dir / "cache" / key).read_bytes(), b"olean-cache")
        self.assertIn("B.One", err)

    def test_a_symlink_at_a_key_is_a_hard_error_for_the_module(self) -> None:
        fake = self.differing("B.One", "B.Two")
        real = self.root / "outside.olean"
        real.write_bytes(b"olean-cache")
        files: dict[str, bytes | Path] = dict(mod_files("batteries", "B.One", "cache"))
        files["batteries/lib/lean/B/One.olean"] = real
        fake.attempts["B.One"] = [(0, files)]
        fake.attempts["B.Two"] = [self.good(fake, "B.Two")]
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertEqual(sum(1 for e in fake.retry_log if e[0] == "B.One"), 1)
        self.assertEqual(sum(1 for e in fake.retry_log if e[0] == "B.Two"), 1)
        self.assertIn("symlink", err)
        self.assertIn("batteries/lib/lean/B/One.olean", err)

    def test_a_symlinked_directory_on_the_way_is_a_hard_error(self) -> None:
        fake = self.differing("B.One")
        outside = self.root / "outside-ir"
        put(outside, "B/One.c", b"c-cache")
        fake.attempts["B.One"] = [self.good(fake, "B.One")]

        def link_ir(_module: str, tree: Path) -> None:
            ir = tree / ".lake/packages/batteries/.lake/build/ir"
            shutil.rmtree(ir)
            ir.symlink_to(outside)

        fake.retry_hook = link_ir
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertIn("symlink", err)

    def two_in_one_package(self) -> FakeRunner:
        fake = self.differing("B.One", "B.Two")
        fake.attempts["B.One"] = [self.good(fake, "B.One")]
        fake.attempts["B.Two"] = [self.good(fake, "B.Two")]
        return fake

    def test_a_shared_directory_swapped_for_a_link_stops_the_whole_phase(self) -> None:
        fake = self.two_in_one_package()
        outside = self.root / "outside-ir"
        sentinel = put(outside, "B/Two.c", b"sentinel")

        def link_ir(module: str, tree: Path) -> None:
            ir = tree / ".lake/packages/batteries/.lake/build/ir"
            shutil.rmtree(ir)
            ir.symlink_to(outside)

        fake.retry_hook = link_ir
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertEqual([e[0] for e in fake.retry_log], ["B.One"])
        self.assertEqual(sentinel.read_bytes(), b"sentinel")
        self.assertIn("symlink", err)
        self.assertIn(".lake/packages/batteries/.lake/build/ir", err)
        self.assertNotIn("module B.Two", err)
        self.assertTrue(list(self.src_root.glob(f"failed-{REV}-*")))
        self.assertFalse((self.src_root / REV).exists())

    def test_the_packages_directory_swapped_for_a_link_stops_the_whole_phase(
        self,
    ) -> None:
        fake = self.two_in_one_package()
        moved = self.root / "moved-packages"
        done: list[bool] = []

        def link_packages(module: str, tree: Path) -> None:
            if not done:
                done.append(True)
                packages = tree / ".lake" / "packages"
                shutil.move(packages, moved)
                packages.symlink_to(moved)

        fake.retry_hook = link_packages
        sentinel = moved / "batteries/.lake/build/ir/B/Two.c"
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertEqual([e[0] for e in fake.retry_log], ["B.One"])
        self.assertTrue(sentinel.is_file())
        self.assertIn("symlink", err)
        self.assertIn(".lake/packages", err)
        self.assertNotIn("module B.Two", err)

    def test_the_src_lake_directory_swapped_for_a_link_is_refused(self) -> None:
        fake = self.two_in_one_package()
        moved = self.root / "moved-lake"
        done: list[bool] = []

        def link_lake(module: str, tree: Path) -> None:
            if not done:
                done.append(True)
                shutil.move(tree / ".lake", moved)
                (tree / ".lake").symlink_to(moved)

        fake.retry_hook = link_lake
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertEqual([e[0] for e in fake.retry_log], ["B.One"])
        self.assertIn("symlink", err)
        self.assertNotIn("module B.Two", err)

    def test_a_fatal_refusal_skips_a_module_of_another_package(self) -> None:
        fake = FakeRunner()
        fake.manifest = mathlib_manifest(
            manifest_entry("batteries"), manifest_entry("Cli")
        )
        fake.add("B.One", "first", "cache")
        fake.add("C.Two", "first", "cache", pkg="Cli")
        fake.attempts["B.One"] = [self.good(fake, "B.One")]
        fake.attempts["C.Two"] = [self.good(fake, "C.Two")]
        outside = self.root / "outside-ir"
        put(outside, "B/One.c", b"sentinel")

        def link_ir(module: str, tree: Path) -> None:
            ir = tree / ".lake/packages/batteries/.lake/build/ir"
            shutil.rmtree(ir)
            ir.symlink_to(outside)

        fake.retry_hook = link_ir
        code, _, err = self.build(fake)
        self.assertEqual(code, 1)
        self.assertEqual([e[0] for e in fake.retry_log], ["B.One"])
        self.assertIn("symlink", err)
        self.assertNotIn("module C.Two", err)

    def test_hash_and_copy_refuse_a_symlink(self) -> None:
        target = put(self.root, "t", b"x")
        link = self.root / "l"
        link.symlink_to(target)
        with self.assertRaises(OSError):
            mathlib._hash_nofollow(link)
        with self.assertRaises(OSError):
            mathlib._copy_nofollow(link, self.root / "copy")
        self.assertEqual(mathlib._hash_nofollow(target), sha(b"x"))

    def test_files_are_deleted_before_each_attempt(self) -> None:
        fake = self.differing("B.One")
        fake.attempts["B.One"] = [self.bad("B.One", "w"), self.good(fake, "B.One")]
        self.build(fake)
        self.assertEqual(len(fake.retry_log), 2)
        for _, _, _, seen in fake.retry_log:
            self.assertEqual(set(seen.values()), {False})

    def test_retry_order_follows_the_log_and_only_differing_modules_run(self) -> None:
        fake = FakeRunner()
        fake.add("B.Late", "first", "cache")
        fake.add("B.Same", "s", "s")
        fake.add("B.Early", "first", "cache")
        # log order is insertion order: Late, Same, Early
        fake.attempts["B.Late"] = [self.good(fake, "B.Late")]
        fake.attempts["B.Early"] = [self.good(fake, "B.Early")]
        self.assertEqual(self.build(fake)[0], 0)
        self.assertEqual([e[0] for e in fake.retry_log], ["B.Late", "B.Early"])

    def test_kept_attempt_files_are_in_src_when_the_next_module_runs(self) -> None:
        fake = self.differing("B.One", "B.Two")
        fake.attempts["B.One"] = [self.good(fake, "B.One")]
        seen: dict[str, bool] = {}

        def spying(module: str, tree: Path) -> None:
            if module == "B.Two":
                kept = (
                    tree / ".lake/packages/batteries/.lake/build/lib/lean/B/One.olean"
                )
                seen["one"] = kept.read_bytes() == b"olean-cache"

        fake.retry_hook = spying
        fake.attempts["B.Two"] = [self.good(fake, "B.Two")]
        self.assertEqual(self.build(fake)[0], 0)
        self.assertEqual(seen, {"one": True})


@contextlib.contextmanager
def pipe_on_stdin():
    """Make fd 0 a pipe for the duration, so a child that inherited it would not see /dev/null."""
    read_end, write_end = os.pipe()
    saved = os.dup(0)
    os.dup2(read_end, 0)
    try:
        yield
    finally:
        os.dup2(saved, 0)
        for fd in (saved, read_end, write_end):
            os.close(fd)


class SubprocessRunnerTests(TempCase):
    def test_returns_exit_code_and_writes_the_log(self) -> None:
        log = self.root / "out.log"
        rc = mathlib.SubprocessRunner().run(
            ["sh", "-c", "echo out; echo err >&2; exit 3"], log=log
        )
        self.assertEqual(rc, 3)
        self.assertEqual(sorted(log.read_text().split()), ["err", "out"])

    def test_stdin_is_devnull_and_env_is_used(self) -> None:
        rc = mathlib.SubprocessRunner().run(
            ["sh", "-c", 'cat >/dev/null; [ "$V" = 1 ]'],
            env={"V": "1", "PATH": os.environ["PATH"]},
        )
        self.assertEqual(rc, 0)

    def test_stdin_is_dev_null_even_when_ours_is_a_pipe(self) -> None:
        check = ["sh", "-c", '[ "$(readlink /proc/self/fd/0)" = /dev/null ]']
        with pipe_on_stdin():
            self.assertEqual(mathlib.SubprocessRunner().run(check), 0)
            log = self.root / "o.log"
            self.assertEqual(mathlib.SubprocessRunner().run(check, log=log), 0)

    def test_no_log_discards_output(self) -> None:
        self.assertEqual(mathlib.SubprocessRunner().run(["sh", "-c", "echo hi"]), 0)

    def test_cwd(self) -> None:
        rc = mathlib.SubprocessRunner().run(
            ["sh", "-c", f'[ "$(pwd -P)" = "{self.root.resolve()}" ]'], cwd=self.root
        )
        self.assertEqual(rc, 0)


class MainTests(BuilderCase):
    def run_main(self, argv: list[str]):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = mathlib.main(argv)
        return code, out.getvalue(), err.getvalue()

    def test_unknown_family_is_2_on_stderr(self) -> None:
        with mock.patch.object(mathlib, "REPO_ROOT", self.repo):
            code, _, err = self.run_main(
                [
                    "--family",
                    "nope",
                    "--cache-root",
                    str(self.cache_root),
                    "--elan-root",
                    str(self.elan),
                ]
            )
        self.assertEqual(code, 2)
        self.assertIn("nope", err)

    def test_family_is_required(self) -> None:
        with (
            contextlib.redirect_stderr(io.StringIO()),
            self.assertRaises(SystemExit) as ctx,
        ):
            mathlib.main([])
        self.assertEqual(ctx.exception.code, 2)

    def test_control_flag_reaches_build(self) -> None:
        with (
            mock.patch.object(mathlib, "build", return_value=0) as build,
            mock.patch.object(mathlib, "REPO_ROOT", self.repo),
        ):
            code, _, _ = self.run_main(["--family", "fam", "--control-ci-unset"])
        self.assertEqual(code, 0)
        request = build.call_args.args[0]
        self.assertIs(request.ci, False)
        self.assertEqual(request.cache_root, Path.home() / ".cache" / "math-proofs")
        self.assertEqual(request.elan_root, Path.home() / ".elan")


class MakeTargetTests(unittest.TestCase):
    def test_phony_and_missing_family_exits_2(self) -> None:
        text = (REPO_ROOT / "Makefile").read_text(encoding="utf-8")
        self.assertRegex(text.splitlines()[4], r"\baudit-mathlib\b")
        done = subprocess.run(
            ["make", "-s", "-C", str(REPO_ROOT), "audit-mathlib", "FAMILY="],
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
            check=False,
        )
        self.assertEqual(done.returncode, 2)
        self.assertIn("FAMILY=<family> is required", done.stderr)

    def test_make_refuses_a_family_that_is_not_a_plain_name(self) -> None:
        for family in ("../x", "A", "a b"):
            done = subprocess.run(
                [
                    "make",
                    "-s",
                    "-C",
                    str(REPO_ROOT),
                    "audit-mathlib",
                    f"FAMILY={family}",
                ],
                capture_output=True,
                text=True,
                stdin=subprocess.DEVNULL,
                check=False,
            )
            self.assertEqual(done.returncode, 2, family)
            self.assertIn("FAMILY must match", done.stderr)


MATHLIB_PINS = {
    "d13f23b723b8a846827a245b89c10fc7d3f11612": {
        "toolchain": "leanprover/lean4:v4.34.1",
        "manifest_sha256": "8ede903ad4897d6227a45040efb0cabce7576e6d88e6cae1ca66fa2177d0b3d8",
    },
    "fc4f59e577feb1a4956671bc04ac18aaaf8cd842": {
        "toolchain": "leanprover/lean4:v4.36.0",
        "manifest_sha256": "7c2fd00ee95c8b36d60daf89dfa5d67edf9a8128b372604c536d29c4957596f3",
    },
}


class MathlibPinTests(unittest.TestCase):
    """audits/tools.json pins the measured manifest of each audited Mathlib rev (R11)."""

    def test_tools_json_holds_exactly_the_two_pins(self) -> None:
        tools = json.loads(TOOLS.read_text(encoding="utf-8"))
        self.assertEqual(tools["mathlib"], MATHLIB_PINS)

    def test_pins_match_the_audit_families(self) -> None:
        tools = json.loads(TOOLS.read_text(encoding="utf-8"))
        used = set()
        for path in sorted((REPO_ROOT / "audits").glob("*/audit.json")):
            audit = json.loads(path.read_text(encoding="utf-8"))
            rev, family = audit["mathlib_rev"], path.parent.name
            self.assertIn(rev, tools["mathlib"], family)
            self.assertEqual(
                tools["mathlib"][rev]["toolchain"], audit["toolchain"], family
            )
            used.add(rev)
        self.assertEqual(used, set(tools["mathlib"]))


class ImportTests(unittest.TestCase):
    def test_only_standard_library_and_audit_toolchain(self) -> None:
        tree = ast.parse(SCRIPT.read_text(encoding="utf-8"))
        names = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                names.update(a.name.split(".")[0] for a in node.names)
            elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                names.add(node.module.split(".")[0])
        self.assertTrue(names)
        for name in names:
            self.assertTrue(
                name in sys.stdlib_module_names or name == "audit_toolchain", name
            )


if __name__ == "__main__":
    unittest.main()
