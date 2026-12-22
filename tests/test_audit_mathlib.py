"""Tests of scripts/audit_mathlib.py, the pure core of the Mathlib-from-source comparison:
the compared set, the comparison, the toolchain choice, the manifest, the generated root
project, the sandbox argv and the build-log parsing (spec 2026-12-22-mathlib-from-source-design,
R1 to R6, R10). The module is imported by path."""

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
        got = mathlib.read_packages(
            mathlib_manifest(manifest_entry("b1"), manifest_entry("a1", "c" * 40))
        )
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
                    mathlib.read_packages(
                        mathlib_manifest(
                            manifest_entry("good"), manifest_entry("bad", rev)
                        )
                    )
                self.assertIn("bad", str(ctx.exception))

    def test_malformed_input_is_usage_error(self) -> None:
        for raw in (b"{", b"[]", b'{"packages": 3}', b'{"packages": [3]}', b"\xff"):
            with self.subTest(raw=raw), self.assertRaises(mathlib.UsageError):
                mathlib.read_packages(raw)

    def test_missing_field_is_usage_error(self) -> None:
        for field in ("name", "url", "rev"):
            entry = manifest_entry("p")
            del entry[field]
            with self.subTest(field=field), self.assertRaises(mathlib.UsageError):
                mathlib.read_packages(mathlib_manifest(entry))

    def test_non_string_name_or_url_is_usage_error(self) -> None:
        for field in ("name", "url"):
            entry = manifest_entry("p")
            entry[field] = 3
            with self.subTest(field=field), self.assertRaises(mathlib.UsageError):
                mathlib.read_packages(mathlib_manifest(entry))

    def test_defaults_when_optional_fields_absent(self) -> None:
        entry = manifest_entry("p")
        for key in ("scope", "inputRev"):
            del entry[key]
        (got,) = mathlib.read_packages(mathlib_manifest(entry))
        self.assertEqual((got.scope, got.input_rev), ("", PKG_REV))

    def test_absent_config_file_is_refused(self) -> None:
        entry = manifest_entry("p")
        del entry["configFile"]
        with self.assertRaises(mathlib.UsageError) as ctx:
            mathlib.read_packages(mathlib_manifest(entry))
        self.assertIn("p", str(ctx.exception))


class ReadPackagesRulesTests(unittest.TestCase):
    """R2: every accepted field fails closed, naming the package."""

    def refuse(self, entry: dict[str, object], needle: str) -> None:
        with self.assertRaises(mathlib.UsageError) as ctx:
            mathlib.read_packages(mathlib_manifest(manifest_entry("ok"), entry))
        self.assertIn(needle, str(ctx.exception))

    def test_type_must_be_git(self) -> None:
        for value in ("path", None, 3):
            entry = manifest_entry("p")
            entry["type"] = value
            with self.subTest(value=value):
                self.refuse(entry, "p")
        entry = manifest_entry("p")
        del entry["type"]
        self.refuse(entry, "p")

    def test_name_pattern(self) -> None:
        for name in ("", "-a", "a b", "a/b", "a.b", "a\n", "é", "../x"):
            entry = manifest_entry("p")
            entry["name"] = name
            with self.subTest(name=name):
                self.refuse(entry, "#1")

    def test_name_valid_forms(self) -> None:
        got = mathlib.read_packages(
            mathlib_manifest(manifest_entry("_a-B9"), manifest_entry("9x"))
        )
        self.assertEqual([p.name for p in got], ["_a-B9", "9x"])

    def test_name_unique(self) -> None:
        with self.assertRaises(mathlib.UsageError) as ctx:
            mathlib.read_packages(
                mathlib_manifest(manifest_entry("dup"), manifest_entry("dup"))
            )
        self.assertIn("dup", str(ctx.exception))

    def test_name_not_mathlib(self) -> None:
        with self.assertRaises(mathlib.UsageError) as ctx:
            mathlib.read_packages(mathlib_manifest(manifest_entry("mathlib")))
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
            entry = manifest_entry("p")
            entry["url"] = url
            with self.subTest(url=url):
                self.refuse(entry, "p")

    def test_config_file_allow_list(self) -> None:
        for value in ("lakefile", "../lakefile.lean", "lakefile.json", "", 3):
            entry = manifest_entry("p")
            entry["configFile"] = value
            with self.subTest(value=value):
                self.refuse(entry, "p")
        entry = manifest_entry("p")
        entry["configFile"] = "lakefile.lean"
        (_, got) = mathlib.read_packages(mathlib_manifest(manifest_entry("ok"), entry))
        self.assertEqual(got.config_file, "lakefile.lean")

    def test_scope_must_be_string_when_present(self) -> None:
        entry = manifest_entry("p")
        entry["scope"] = 3
        self.refuse(entry, "p")

    def test_input_rev_must_be_string_when_present(self) -> None:
        entry = manifest_entry("p")
        entry["inputRev"] = 3
        self.refuse(entry, "p")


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
                    dest, rev, mathlib_doc.packages, version=mathlib_doc.version
                )
                got = json.loads((dest / "lake-manifest.json").read_bytes())
                want = json.loads((self.FIXTURES / f"{stem}.root.json").read_bytes())
                self.assertIs(got["fixedToolchain"], False)
                self.assertEqual(got, want)


class WriteRootTests(TempCase):
    """R3: the generated root project requires Mathlib at the rev and pins every package."""

    def setUp(self) -> None:
        super().setUp()
        self.packages = mathlib.read_packages(
            mathlib_manifest(
                manifest_entry("batteries"), manifest_entry("Cli", "d" * 40)
            )
        )
        self.dest = self.root / "root"
        self.dest.mkdir()
        mathlib.write_root(self.dest, REV, self.packages)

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
        mathlib.write_root(other, REV, self.packages, version="1.2.0")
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
                mathlib.write_root(empty, rev, self.packages)
            self.assertEqual(list(empty.iterdir()), [])

    def test_write_is_deterministic(self) -> None:
        other = self.root / "other"
        other.mkdir()
        mathlib.write_root(other, REV, self.packages)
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
            },
        )
        self.assertIn("GIT_DIR", base)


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
            "/tmp",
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
            step, self.tc(kind), self.TREE, self.HOME, self.CMD, ci=ci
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
        got = mathlib.bwrap_argv("build", self.tc(), self.TREE, self.HOME, self.CMD)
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
                    mathlib.bwrap_argv("build", self.tc(), path, self.HOME, self.CMD)
                with self.assertRaises(ValueError):
                    mathlib.bwrap_argv("build", self.tc(), self.TREE, path, self.CMD)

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
                            "build", self.tc(), path, self.HOME, self.CMD
                        )
                    with self.assertRaises(ValueError):
                        mathlib.bwrap_argv(
                            "build", self.tc(), self.TREE, path, self.CMD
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
                            "build", self.tc(), path, self.HOME, self.CMD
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
                                "build", self.tc(), args[1], args[0], self.CMD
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
                            "build", self.tc(), path, self.HOME, self.CMD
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
                "build", self.tc(), base / "t", base / "h", self.CMD
            )
        self.assertIn(str(real_tree), got)
        self.assertIn(str(real_home), got)
        self.assertNotIn(str(base / "t"), got)
        self.assertNotIn(str(base / "h"), got)
        self.assertEqual(got[got.index("--chdir") + 1], str(real_tree))

    def test_accepts_sibling_of_cache_paths(self) -> None:
        tree = Path.home() / ".cache" / "mathlib-src"
        got = mathlib.bwrap_argv("build", self.tc(), tree, self.HOME, self.CMD)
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
