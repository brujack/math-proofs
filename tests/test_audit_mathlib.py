"""Tests of scripts/audit_mathlib.py, the pure core of the Mathlib-from-source comparison:
the compared set, the comparison, the toolchain choice and the manifest (spec
2026-12-22-mathlib-from-source-design, R1, R4, R6, R10). The module is imported by path."""

import ast
import hashlib
import importlib.util
import json
import os
import shutil
import sys
import tempfile
import unittest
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
