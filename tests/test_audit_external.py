"""Tests of scripts/audit_external.py, Task 1: reviewed inputs and config loading (R22, R24).

The script is imported by path. No Lean, bwrap or network is involved.
"""

import ast
import contextlib
import copy
import dataclasses
import hashlib
import importlib.util
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = REPO_ROOT / "scripts"
SCRIPT = SCRIPTS / "audit_external.py"
AUDIT_JSON = REPO_ROOT / "audits" / "beal-385" / "audit.json"
TOOLS_JSON = REPO_ROOT / "audits" / "tools.json"

spec = importlib.util.spec_from_file_location("audit_external", SCRIPT)
assert spec is not None and spec.loader is not None
audit_external = importlib.util.module_from_spec(spec)
sys.modules["audit_external"] = audit_external
spec.loader.exec_module(audit_external)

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


class ConfigCase(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.dir = Path(self._tmp.name)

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
        self.assertIsNone(cfg.expected_dupskips)
        self.assertEqual(cfg.comparators[0].theorem_names, ("A.thm",))
        self.assertEqual(cfg.comparators[0].config_sha256, H1)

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
                self.assertIn(key, str(ctx.exception))

    def test_each_required_comparator_key_is_enforced(self) -> None:
        for key in comparator():
            if key.startswith("reference_"):
                continue
            with self.subTest(key=key):
                data = full_config()
                del data["comparators"][0][key]
                with self.assertRaises(audit_external.ConfigError) as ctx:
                    self.load(data)
                self.assertIn(key, str(ctx.exception))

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
        self.assertIsNone(cfg.expected_dupskips)

    def test_targets_files_exist_for_each_comparator(self) -> None:
        cfg = audit_external.load_config(AUDIT_JSON)
        for cmp in cfg.comparators:
            with self.subTest(cmp=cmp.name):
                self.assertTrue((REPO_ROOT / cmp.targets).is_file())

    def test_tools_json_pins_patch_by_sha256(self) -> None:
        tools = audit_external.load_tools(TOOLS_JSON, "leanprover/lean4:v4.34.1")
        l4l = tools["lean4lean"]
        self.assertEqual(l4l["commit"], "0048ed71e784ecb5344de3c056cc415e8564f016")
        patch = REPO_ROOT / l4l["patch"]
        self.assertEqual(
            l4l["patch_sha256"], hashlib.sha256(patch.read_bytes()).hexdigest()
        )
        text = patch.read_text(encoding="utf-8")
        self.assertNotIn("lean-toolchain", text)
        touched = [ln for ln in text.splitlines() if ln.startswith("diff --git")]
        self.assertEqual(
            touched, ["diff --git a/Lean4Lean/Replay.lean b/Lean4Lean/Replay.lean"]
        )

    def test_committed_inputs_carry_no_home_path(self) -> None:
        for path in (
            AUDIT_JSON,
            TOOLS_JSON,
            REPO_ROOT / "audits" / "patches" / "lean4lean-dupskip.patch",
        ):
            with self.subTest(path=path.name):
                self.assertNotIn("/home/", path.read_text(encoding="utf-8"))


class LoadToolsTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.path = Path(self._tmp.name) / "tools.json"

    def test_unknown_toolchain_refused(self) -> None:
        self.path.write_text(json.dumps({"tc": {}}), encoding="utf-8")
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_tools(self.path, "other")

    def test_known_toolchain_returned(self) -> None:
        data = {"tc": {"lean4export": {"url": "u", "commit": "c"}}}
        self.path.write_text(json.dumps(data), encoding="utf-8")
        self.assertEqual(audit_external.load_tools(self.path, "tc"), data["tc"])

    def test_unreadable_and_non_object_refused(self) -> None:
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_tools(self.path, "tc")
        self.path.write_text("[]", encoding="utf-8")
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_tools(self.path, "tc")
        self.path.write_text(json.dumps({"tc": []}), encoding="utf-8")
        with self.assertRaises(audit_external.ConfigError):
            audit_external.load_tools(self.path, "tc")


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

    def test_main_returns_0_on_valid_config(self) -> None:
        rc, _ = self.run_main(["--config", str(AUDIT_JSON)])
        self.assertEqual(rc, 0)

    def test_main_partial_flag_accepts_partial_config(self) -> None:
        data = copy.deepcopy(full_config())
        data["comparators"][0]["config_sha256"] = PLACEHOLDER
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "audit.json"
            path.write_text(json.dumps(data), encoding="utf-8")
            self.assertEqual(self.run_main(["--config", str(path)])[0], 2)
            self.assertEqual(self.run_main(["--config", str(path), "--partial"])[0], 0)


class StdlibOnlyTests(unittest.TestCase):
    """R24: both scripts import only the Python standard library."""

    def imported_roots(self, path: Path) -> set[str]:
        roots: set[str] = set()
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if isinstance(node, ast.Import):
                roots.update(a.name.split(".")[0] for a in node.names)
            elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                roots.add(node.module.split(".")[0])
        return roots

    def test_scripts_import_only_stdlib(self) -> None:
        for name in ("audit_external.py", "render_audit_site.py"):
            path = SCRIPTS / name
            if not path.exists():
                continue  # the renderer arrives in Task 12
            with self.subTest(script=name):
                self.assertLessEqual(
                    self.imported_roots(path), set(sys.stdlib_module_names)
                )


if __name__ == "__main__":
    unittest.main()
