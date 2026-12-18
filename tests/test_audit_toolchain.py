"""Tests of scripts/audit_toolchain.py: the source and builder pins (R1, R2, R16) and the
pinned Dockerfile (N5). The module is imported by path; no docker, git or network."""

import copy
import hashlib
import importlib.util
import json
import re
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT = REPO_ROOT / "scripts" / "audit_toolchain.py"
TOOLS = REPO_ROOT / "audits" / "tools.json"
DOCKERFILE = REPO_ROOT / "audits" / "toolchain" / "Dockerfile"
_spec = importlib.util.spec_from_file_location("audit_toolchain", SCRIPT)
assert _spec is not None and _spec.loader is not None
toolchain = importlib.util.module_from_spec(_spec)
sys.modules["audit_toolchain"] = toolchain
_spec.loader.exec_module(toolchain)

V433 = "leanprover/lean4:v4.33.0"
V434 = "leanprover/lean4:v4.34.1"
V436 = "leanprover/lean4:v4.36.0"
IMAGE = "ubuntu:26.04@sha256:a8417def3fc37c2d8cf513fe69ef871d415a45a27847779fae461c5047710edd"
CADICAL = toolchain.External(
    "https://github.com/arminbiere/cadical",
    "3ff42f04384489916f017acd6d5e7cbfa7257be7",
    "rel-2.1.2",
)


def sample() -> dict[str, Any]:
    return {
        "builder": {
            "image": IMAGE,
            "dockerfile_sha256": "c" * 64,
            "leantar": {"url": "https://example.com/leangz", "commit": "d" * 40},
            "con-leche": {"url": "https://example.com/cl", "commit": "e" * 40},
        },
        "tc": {
            "source": {
                "url": "https://github.com/leanprover/lean4",
                "commit": "a" * 40,
                "targets": ["nanoda"],
                "externals": {
                    "cadical": {
                        "url": "https://example.com/c",
                        "commit": "b" * 40,
                        "tag": "v1",
                    },
                    "nanoda": {"url": "https://example.com/n", "commit": "f" * 40},
                },
                "manifest_sha256": "1" * 64,
            }
        },
    }


class ElanNameTests(unittest.TestCase):
    def test_matches_elan_directory_naming(self) -> None:
        self.assertEqual(
            toolchain.elan_name("leanprover/lean4:v4.34.1"),
            "leanprover--lean4---v4.34.1",
        )


class RealToolsTests(unittest.TestCase):
    def test_v433_pins(self) -> None:
        pins = toolchain.load_source_pins(TOOLS, V433)
        self.assertEqual(pins.url, "https://github.com/leanprover/lean4")
        self.assertEqual(pins.commit, "d8b18978322de05a8f3dba51ef03cf5461676c17")
        self.assertEqual(pins.targets, ())
        self.assertIsNone(pins.manifest_sha256)
        self.assertEqual(pins.externals["cadical"], CADICAL)
        self.assertEqual(
            pins.externals["mimalloc"],
            toolchain.External(
                "https://github.com/microsoft/mimalloc",
                "94036de6fe20bfd8a73d4a6d142fcf532ea604d9",
                "v2.2.3",
            ),
        )
        self.assertEqual(set(pins.externals), {"cadical", "mimalloc"})

    def test_v434_pins(self) -> None:
        pins = toolchain.load_source_pins(TOOLS, V434)
        self.assertEqual(pins.commit, "5045d0056413266e57c625dcd7c365b10e377c52")
        self.assertEqual(pins.targets, ())
        self.assertEqual(pins.externals["cadical"], CADICAL)
        self.assertEqual(
            pins.externals["mimalloc"].commit,
            "1f06f694972279bbc7ec72902e8570f5784d0fc9",
        )
        self.assertEqual(pins.externals["mimalloc"].tag, "v3.4.4")
        self.assertEqual(set(pins.externals), {"cadical", "mimalloc"})

    def test_v436_pins(self) -> None:
        pins = toolchain.load_source_pins(TOOLS, V436)
        self.assertEqual(pins.commit, "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9")
        self.assertEqual(pins.targets, ("leanchecker-paranoid", "nanoda", "con-ron"))
        self.assertEqual(pins.externals["cadical"], CADICAL)
        self.assertEqual(
            pins.externals["mimalloc"].commit,
            "acf2fdd329f9dc2a7ffe3f12a133fe7175e39378",
        )
        self.assertEqual(pins.externals["mimalloc"].tag, "v3.4.5")
        self.assertEqual(
            pins.externals["nanoda"],
            toolchain.External(
                "https://github.com/ammkrn/nanoda_lib",
                "4c544ed4099c8227f07d5de77ad1e69fb0740a27",
                None,
            ),
        )
        self.assertEqual(
            pins.externals["con-ron"],
            toolchain.External(
                "https://github.com/leanprover/con-ron",
                "cb54c9a4e5f604a678b0230f96b8358b9fd73c82",
                None,
            ),
        )
        self.assertEqual(
            set(pins.externals), {"cadical", "mimalloc", "nanoda", "con-ron"}
        )

    def test_builder_pins(self) -> None:
        builder = toolchain.load_builder(TOOLS)
        self.assertEqual(builder.image, IMAGE)
        self.assertEqual(
            builder.leantar,
            toolchain.External(
                "https://github.com/digama0/leangz",
                "46485d0eca748ed2d2678e70d59949bbc602f32c",
                None,
            ),
        )
        self.assertEqual(
            builder.con_leche,
            toolchain.External(
                "https://github.com/leanprover/con-leche",
                "b46cb0e6138d975e657857526839a3c7d8a1df20",
                None,
            ),
        )

    def test_dockerfile_hash_is_pinned(self) -> None:
        digest = hashlib.sha256(DOCKERFILE.read_bytes()).hexdigest()
        self.assertEqual(toolchain.load_builder(TOOLS).dockerfile_sha256, digest)

    def test_dockerfile_from_line_is_the_image_and_names_no_elan(self) -> None:
        lines = DOCKERFILE.read_text(encoding="utf-8").splitlines()
        froms = [ln for ln in lines if ln.startswith("FROM ")]
        self.assertEqual(froms, [f"FROM {toolchain.load_builder(TOOLS).image}"])
        self.assertFalse([ln for ln in lines if "elan" in ln.lower()])
        text = "\n".join(lines)
        self.assertRegex(text, r"apt-get install -y --no-install-recommends\b")
        self.assertIn("ENV CC=gcc CXX=g++", lines)
        packages = [
            "cmake",
            "gcc",
            "g++",
            "make",
            "libgmp-dev",
            "libuv1-dev",
            "libssl-dev",
            "pkgconf",
            "git",
            "cargo",
            "rustc",
            "python3",
            "patchelf",
            "ca-certificates",
        ]
        for package in packages:
            self.assertRegex(text, rf"(?<![\w-]){re.escape(package)}(?![\w-])")


class LoaderTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.path = Path(self._tmp.name) / "tools.json"

    def write(self, data: Any) -> None:
        self.path.write_text(json.dumps(data), encoding="utf-8")

    def source(self, data: dict[str, Any]) -> Any:
        self.write(data)
        return toolchain.load_source_pins(self.path, "tc")

    def builder(self, data: dict[str, Any]) -> Any:
        self.write(data)
        return toolchain.load_builder(self.path)

    def refused(self, call: Any, data: Any, *needles: str) -> None:
        self.write(data)
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            call()
        for needle in needles:
            self.assertIn(needle, str(ctx.exception))

    def source_refused(self, data: Any, *needles: str) -> None:
        self.refused(
            lambda: toolchain.load_source_pins(self.path, "tc"), data, *needles
        )

    def builder_refused(self, data: Any, *needles: str) -> None:
        self.refused(lambda: toolchain.load_builder(self.path), data, *needles)

    def test_valid_source_round_trips(self) -> None:
        pins = self.source(sample())
        self.assertEqual(pins.commit, "a" * 40)
        self.assertEqual(pins.targets, ("nanoda",))
        self.assertEqual(pins.manifest_sha256, "1" * 64)
        self.assertEqual(pins.externals["cadical"].tag, "v1")
        self.assertIsNone(pins.externals["nanoda"].tag)
        self.assertIsInstance(hash(pins.externals["cadical"]), int)

    def test_manifest_is_optional(self) -> None:
        data = sample()
        del data["tc"]["source"]["manifest_sha256"]
        self.assertIsNone(self.source(data).manifest_sha256)

    def test_valid_builder_round_trips(self) -> None:
        builder = self.builder(sample())
        self.assertEqual(builder.image, IMAGE)
        self.assertEqual(builder.dockerfile_sha256, "c" * 64)
        self.assertEqual(builder.leantar.commit, "d" * 40)
        self.assertEqual(builder.con_leche.commit, "e" * 40)

    def test_unreadable_and_non_object_files_refused(self) -> None:
        with self.assertRaises(toolchain.ToolchainError):
            toolchain.load_source_pins(self.path, "tc")
        with self.assertRaises(toolchain.ToolchainError):
            toolchain.load_builder(self.path)
        for text in ("[]", "{"):
            self.path.write_text(text, encoding="utf-8")
            with (
                self.subTest(text=text),
                self.assertRaises(toolchain.ToolchainError),
            ):
                toolchain.load_source_pins(self.path, "tc")

    def test_duplicate_keys_refused_naming_the_key(self) -> None:
        entry = json.dumps(sample()["tc"])
        dup_source = entry.replace('"targets"', '"targets": [], "targets"', 1)
        texts = {
            "toolchain": f'{{"tc": {entry}, "tc": {entry}}}',
            "source": f'{{"tc": {dup_source}}}',
        }
        for name, text in texts.items():
            self.path.write_text(text, encoding="utf-8")
            with self.subTest(name=name):
                with self.assertRaises(toolchain.ToolchainError) as ctx:
                    toolchain.load_source_pins(self.path, "tc")
                self.assertIn("duplicate key", str(ctx.exception))

    def test_bad_external_names_refused(self) -> None:
        for name in ("", "../../x", "a/b", "-x", "a b"):
            data = sample()
            data["tc"]["source"]["externals"][name] = {
                "url": "https://example.com/c",
                "commit": "b" * 40,
            }
            with self.subTest(name=name):
                self.source_refused(data, "tools.json: tc: source.externals")

    def test_unknown_toolchain_and_missing_source_refused(self) -> None:
        self.source_refused({}, "tools.json: tc: source")
        self.source_refused({"tc": []}, "tools.json: tc: source")
        self.source_refused({"tc": {}}, "tools.json: tc: source")
        self.source_refused({"tc": {"source": []}}, "tools.json: tc: source")

    def test_missing_source_fields_refused(self) -> None:
        for field in ("url", "commit", "targets", "externals"):
            data = sample()
            del data["tc"]["source"][field]
            with self.subTest(field=field):
                self.source_refused(data, f"tools.json: tc: source.{field}")

    def test_unknown_source_key_refused(self) -> None:
        data = sample()
        data["tc"]["source"]["extra"] = 1
        self.source_refused(data, "tools.json: tc: source.extra")

    def test_bad_source_values_refused(self) -> None:
        cases: list[tuple[str, Any]] = [
            ("url", "http://example.com/x"),
            ("url", 1),
            ("commit", "a" * 39),
            ("commit", "A" * 40),
            ("targets", "nanoda"),
            ("targets", [""]),
            ("targets", ["--eval=$(shell id)"]),
            ("targets", ["-x"]),
            ("targets", ["a/b"]),
            ("targets", ["a b"]),
            ("targets", [1]),
            ("manifest_sha256", "z" * 64),
            ("manifest_sha256", "1" * 63),
            ("externals", []),
        ]
        for field, bad in cases:
            data = sample()
            data["tc"]["source"][field] = bad
            with self.subTest(field=field, bad=bad):
                self.source_refused(data, f"tools.json: tc: source.{field}")

    def test_bad_external_refused(self) -> None:
        cases: list[tuple[str, Any]] = [
            ("url", "git://example.com/c"),
            ("commit", "b" * 41),
            ("tag", ""),
            ("tag", "-x; rm\n"),
            ("tag", "-x"),
            ("tag", "a/b"),
            ("tag", 1),
            ("extra", "x"),
        ]
        for key, bad in cases:
            data = sample()
            data["tc"]["source"]["externals"]["cadical"][key] = bad
            with self.subTest(key=key, bad=bad):
                self.source_refused(data, "tools.json: tc: source.externals.cadical")
        data = sample()
        data["tc"]["source"]["externals"]["cadical"] = []
        self.source_refused(data, "tools.json: tc: source.externals.cadical")
        data = sample()
        del data["tc"]["source"]["externals"]["cadical"]["commit"]
        self.source_refused(data, "source.externals.cadical.commit")

    def test_missing_builder_refused(self) -> None:
        self.builder_refused({}, "tools.json: builder")
        self.builder_refused({"builder": []}, "tools.json: builder")

    def test_missing_and_unknown_builder_fields_refused(self) -> None:
        for field in ("image", "dockerfile_sha256", "leantar", "con-leche"):
            data = sample()
            del data["builder"][field]
            with self.subTest(field=field):
                self.builder_refused(data, f"tools.json: builder: {field}")
        data = sample()
        data["builder"]["extra"] = 1
        self.builder_refused(data, "tools.json: builder: extra")

    def test_bad_builder_values_refused(self) -> None:
        cases: list[tuple[str, Any]] = [
            ("image", "ubuntu:26.04"),
            ("image", "ubuntu:26.04@sha256:" + "a" * 63),
            ("image", "ubuntu 26.04@sha256:" + "a" * 64),
            ("image", 1),
            ("dockerfile_sha256", "c" * 63),
            ("dockerfile_sha256", "C" * 64),
            ("leantar", []),
            ("con-leche", {"url": "https://example.com/x"}),
        ]
        for field, bad in cases:
            data = sample()
            data["builder"][field] = bad
            with self.subTest(field=field, bad=bad):
                self.builder_refused(data, f"tools.json: builder: {field}")

    def test_builder_tool_rejects_tag_and_bad_commit(self) -> None:
        data = copy.deepcopy(sample())
        data["builder"]["leantar"]["tag"] = "v1"
        self.builder_refused(data, "tools.json: builder: leantar")
        data = sample()
        data["builder"]["leantar"]["commit"] = "d" * 39
        self.builder_refused(data, "tools.json: builder: leantar.commit")


if __name__ == "__main__":
    unittest.main()
