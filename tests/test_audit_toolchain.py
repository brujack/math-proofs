"""Tests of scripts/audit_toolchain.py: the source and builder pins (R1, R2, R16), the
pinned Dockerfile (N5) and the build preflight, clones and docker argvs (R3, R4). The
module is imported by path; docker and git over the network are fakes on PATH."""

import copy
import dataclasses
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT = REPO_ROOT / "scripts" / "audit_toolchain.py"
TOOLS = REPO_ROOT / "audits" / "tools.json"
DOCKERFILE = REPO_ROOT / "audits" / "toolchain" / "Dockerfile"
sys.path.insert(0, str(SCRIPT.parent))
_spec = importlib.util.spec_from_file_location("audit_toolchain", SCRIPT)
assert _spec is not None and _spec.loader is not None
toolchain = importlib.util.module_from_spec(_spec)
sys.modules["audit_toolchain"] = toolchain
_spec.loader.exec_module(toolchain)

audit_external = importlib.import_module("audit_external")
V433 = "leanprover/lean4:v4.33.0"
V434 = "leanprover/lean4:v4.34.1"
V436 = "leanprover/lean4:v4.36.0"
IMAGE = "ubuntu:26.04@sha256:59ece4bf6b7ecc5850550e13c2703fd252715fa4b0108bddb402651f68274c4c"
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
                "stage": 1,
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
    def test_every_source_toolchain_in_the_real_tools_json_loads(self) -> None:
        data = json.loads(TOOLS.read_text(encoding="utf-8"))
        names = [
            key
            for key, entry in data.items()
            if key.startswith("leanprover/lean4:")
            and isinstance(entry, dict)
            and "source" in entry
        ]
        self.assertTrue(names)
        for name in names:
            with self.subTest(toolchain=name):
                pins = toolchain.load_source_pins(TOOLS, name)
                self.assertEqual(
                    pins.lean_patch is not None, "lean_patch" in data[name]["source"]
                )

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


FAKE_GIT = """#!/bin/sh
printf '%s\\n' "$*" >> "$FAKE_GIT_LOG"
if [ "$1" = ls-remote ]; then
  f="$FAKE_GIT_DIR/$(basename "$2")"
  if [ -f "$f" ]; then cat "$f"; fi
  exit 0
fi
exit 1
"""
DOCKERFILE_TEXT = b"FROM ubuntu\n"
CADICAL_SHA = "b" * 40
MIMALLOC_SHA = "c" * 40
EPOCH = 1700000000


def write_tree(tree: Path, files: dict[str, bytes], **provenance: Any) -> None:
    """A tree with a MANIFEST.json in the one format verify_tree reads.

    It carries the provenance keys of a build without a lean_patch unless a keyword
    overrides them.
    """
    for rel, data in files.items():
        (tree / rel).parent.mkdir(parents=True, exist_ok=True)
        (tree / rel).write_bytes(data)
    manifest = {
        "root": "prefix",
        "files": {r: hashlib.sha256(d).hexdigest() for r, d in files.items()},
        "lean_patch_sha256": None,
        "source_date_epoch": 0,
        **provenance,
    }
    (tree / "MANIFEST.json").write_text(json.dumps(manifest), encoding="utf-8")


V433_PATCH = b"a v4.33.0-only patch\n"
V433_PATCH_SHA = hashlib.sha256(V433_PATCH).hexdigest()
V433_PATCH_PATH = "audits/patches/lean4-v433.patch"


def write_v433_tree(tree: Path, files: dict[str, bytes], **provenance: Any) -> None:
    """A v4.33.0 tree as built with the fixture's V433 lean_patch (V436 has none)."""
    provenance.setdefault("lean_patch_sha256", V433_PATCH_SHA)
    write_tree(tree, files, **provenance)


def tools_doc(toolchain: str) -> dict[str, Any]:
    ext = {
        "cadical": {
            "url": "https://example.com/cadical",
            "commit": CADICAL_SHA,
            "tag": "v1",
        },
        "mimalloc": {
            "url": "https://example.com/mimalloc",
            "commit": MIMALLOC_SHA,
            "tag": "v2",
        },
    }
    entry: dict[str, Any] = {
        "source": {
            "url": "https://example.com/lean4",
            "commit": "a" * 40,
            "stage": 1,
            "targets": [],
            "externals": ext,
        }
    }
    if toolchain == V436:
        entry["source"]["targets"] = ["nanoda"]
        ext["nanoda"] = {"url": "https://example.com/nanoda_lib", "commit": "f" * 40}
    else:
        entry["lean4export"] = {
            "url": "https://example.com/lean4export",
            "commit": "9" * 40,
        }
    builder = sample()["builder"]
    builder["dockerfile_sha256"] = hashlib.sha256(DOCKERFILE_TEXT).hexdigest()
    doc: dict[str, Any] = {"builder": builder, toolchain: entry}
    if toolchain == V436:
        # a v4.36.0 build re-reads the v4.33.0 pins to check that tree's provenance
        doc[V433] = {"source": json.loads(json.dumps(entry["source"]))}
        doc[V433]["source"]["targets"] = []
        del doc[V433]["source"]["externals"]["nanoda"]
        # only v4.33.0 is patched, so a check against v4.36.0's pins would be wrong
        doc[V433]["source"]["lean_patch"] = {
            "path": V433_PATCH_PATH,
            "sha256": V433_PATCH_SHA,
        }
    return doc


class HostCase(unittest.TestCase):
    """A temp world: tools.json, a Dockerfile, a cache root, and a fake git on PATH."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.audits = self.tmp / "audits"
        (self.audits / "toolchain").mkdir(parents=True)
        (self.audits / "toolchain" / "Dockerfile").write_bytes(DOCKERFILE_TEXT)
        self.tools = self.audits / "tools.json"
        self.cache = self.tmp / "cache"
        self.cache.mkdir()
        self.elan = self.tmp / "elan"
        self.fake = self.tmp / "fake"
        (self.fake / "remote").mkdir(parents=True)
        git = self.fake / "git"
        git.write_text(FAKE_GIT, encoding="utf-8")
        git.chmod(git.stat().st_mode | stat.S_IXUSR)
        self.log = self.fake / "git.log"
        self.log.write_text("", encoding="utf-8")
        env = {
            "PATH": f"{self.fake}{os.pathsep}{os.environ['PATH']}",
            "HOME": str(self.tmp / "home"),
            "FAKE_GIT_DIR": str(self.fake / "remote"),
            "FAKE_GIT_LOG": str(self.log),
        }
        patcher = mock.patch.dict(os.environ, env)
        patcher.start()
        self.addCleanup(patcher.stop)

    def remote(self, project: str, text: str) -> None:
        (self.fake / "remote" / project).write_text(text, encoding="utf-8")

    def tags_ok(self) -> None:
        self.remote("cadical", f"{CADICAL_SHA}\trefs/tags/v1\n")
        self.remote("mimalloc", f"{MIMALLOC_SHA}\trefs/tags/v2\n")

    def write_tools(self, doc: dict[str, Any]) -> None:
        patch = self.tmp / V433_PATCH_PATH
        patch.parent.mkdir(parents=True, exist_ok=True)
        patch.write_bytes(V433_PATCH)
        self.tools.write_text(json.dumps(doc), encoding="utf-8")

    def git_calls(self) -> list[str]:
        return self.log.read_text(encoding="utf-8").splitlines()

    def plan(self, tc: str = V434) -> Any:
        self.write_tools(tools_doc(tc))
        self.tags_ok()
        return toolchain.preflight(
            tc, self.tools, self.cache, audit_external.toolchain_git, self.elan
        )

    def refused(self, tc: str, message: str) -> None:
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.preflight(
                tc, self.tools, self.cache, audit_external.toolchain_git, self.elan
            )
        self.assertIn(message, str(ctx.exception))


class TagCommitTests(unittest.TestCase):
    def run_tag(self, out: str) -> str:
        calls: list[list[str]] = []

        def runner(argv: list[str]) -> str:
            calls.append(argv)
            return out

        sha = toolchain.tag_commit("https://example.com/proj", "v1", runner)
        self.assertEqual(
            calls,
            [
                [
                    "git",
                    "ls-remote",
                    "https://example.com/proj",
                    "refs/tags/v1",
                    "refs/tags/v1^{}",
                ]
            ],
        )
        return sha

    def test_lightweight_tag_uses_the_plain_line(self) -> None:
        self.assertEqual(self.run_tag(f"{'1' * 40}\trefs/tags/v1\n"), "1" * 40)

    def test_annotated_tag_prefers_the_peeled_line_in_either_order(self) -> None:
        plain = f"{'2' * 40}\trefs/tags/v1\n"
        peeled = f"{'3' * 40}\trefs/tags/v1^{{}}\n"
        for out in (plain + peeled, peeled + plain):
            with self.subTest(out=out):
                self.assertEqual(self.run_tag(out), "3" * 40)

    def test_not_found_names_the_project_and_tag(self) -> None:
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.tag_commit(
                "https://example.com/proj", "v1", lambda _argv: "", "cadical"
            )
        self.assertEqual(str(ctx.exception), "cadical: tag v1 not found")

    def test_project_defaults_to_the_url_name(self) -> None:
        with self.assertRaisesRegex(
            toolchain.ToolchainError, "^proj: tag v1 not found$"
        ):
            toolchain.tag_commit("https://example.com/proj/", "v1", lambda _argv: "")

    def test_other_refs_and_non_commits_are_not_the_tag(self) -> None:
        other = f"{'4' * 40}\trefs/tags/v10\n"
        with self.assertRaisesRegex(toolchain.ToolchainError, "not found"):
            self.run_tag(other)
        with self.assertRaisesRegex(toolchain.ToolchainError, "not a commit"):
            self.run_tag("zz\trefs/tags/v1\n")


class SourceStageTests(unittest.TestCase):
    """R1 and R3: `stage` on every source entry, the stage-2 parity keys."""

    DIGEST = "dd99754c56e33dc1502ab428ac06ccd7e2e9b4e29b4a8ff1cd769b4d8eee5562"

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.path = Path(self._tmp.name) / "tools.json"

    def source(self, data: dict[str, Any]) -> Any:
        self.path.write_text(json.dumps(data), encoding="utf-8")
        return toolchain.load_source_pins(self.path, "tc")

    def source_refused(self, data: dict[str, Any], needle: str) -> None:
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            self.source(data)
        self.assertIn(needle, str(ctx.exception))

    def stage2(self) -> dict[str, Any]:
        data = sample()
        src = data["tc"]["source"]
        src["stage"] = 2
        src["release_lib_sha256"] = self.DIGEST
        src["parity_allow"] = ["Leanc.ilean", "Leanc.olean"]
        return data

    def test_real_tools_json_stages_and_parity_keys(self) -> None:
        pins = {n: toolchain.load_source_pins(TOOLS, n) for n in (V433, V434, V436)}
        self.assertEqual([pins[n].stage for n in (V433, V434, V436)], [1, 1, 2])
        for name in (V433, V434):
            self.assertIsNone(pins[name].release_lib_sha256)
            self.assertIsNone(pins[name].parity_allow)
        self.assertEqual(pins[V436].release_lib_sha256, self.DIGEST)
        self.assertEqual(pins[V436].parity_allow, ("Leanc.ilean", "Leanc.olean"))

    def test_valid_stage_one_and_two_round_trip(self) -> None:
        one = self.source(sample())
        self.assertEqual(one.stage, 1)
        self.assertIsNone(one.release_lib_sha256)
        self.assertIsNone(one.parity_allow)
        two = self.source(self.stage2())
        self.assertEqual(two.stage, 2)
        self.assertEqual(two.release_lib_sha256, self.DIGEST)
        self.assertEqual(two.parity_allow, ("Leanc.ilean", "Leanc.olean"))

    def test_stage_has_no_default(self) -> None:
        fields: dict[str, Any] = {
            "url": "https://example.com/l",
            "commit": "a" * 40,
            "targets": (),
            "externals": {},
            "manifest_sha256": None,
        }
        with self.assertRaises(TypeError):
            toolchain.SourcePins(**fields)

    def test_duplicate_parity_allow_refused(self) -> None:
        data = self.stage2()
        data["tc"]["source"]["parity_allow"] = ["Leanc.olean", "Leanc.olean"]
        self.source_refused(data, "parity_allow has a duplicate entry")

    def test_empty_parity_allow_is_valid(self) -> None:
        data = self.stage2()
        data["tc"]["source"]["parity_allow"] = []
        self.assertEqual(self.source(data).parity_allow, ())

    def test_missing_stage_refused(self) -> None:
        data = sample()
        del data["tc"]["source"]["stage"]
        self.source_refused(data, "stage is missing")

    def test_bad_stage_values_refused(self) -> None:
        for bad in (3, 0, True, False, "2", 2.0, None):
            data = sample()
            data["tc"]["source"]["stage"] = bad
            with self.subTest(stage=bad):
                self.source_refused(data, "stage must be the integer 1 or 2")

    def test_stage_two_missing_either_key_refused(self) -> None:
        for key in ("release_lib_sha256", "parity_allow"):
            data = self.stage2()
            del data["tc"]["source"][key]
            with self.subTest(key=key):
                self.source_refused(data, f"{key} is missing")

    def test_stage_one_carrying_either_key_refused(self) -> None:
        for key, value in (
            ("release_lib_sha256", self.DIGEST),
            ("parity_allow", []),
        ):
            data = sample()
            data["tc"]["source"][key] = value
            with self.subTest(key=key):
                self.source_refused(data, f"{key} is only for a stage 2 entry")

    def test_bad_digest_refused(self) -> None:
        for bad in ("A" * 64, "a" * 63, "a" * 65, "g" * 64, 5, None):
            data = self.stage2()
            data["tc"]["source"]["release_lib_sha256"] = bad
            with self.subTest(digest=bad):
                self.source_refused(data, "release_lib_sha256 must be 64 lowercase hex")

    def test_parity_allow_not_a_list_refused(self) -> None:
        for bad in ("Leanc.olean", {"a": 1}, None, 3):
            data = self.stage2()
            data["tc"]["source"]["parity_allow"] = bad
            with self.subTest(value=bad):
                self.source_refused(data, "parity_allow must be a list")

    def test_bad_parity_allow_paths_refused(self) -> None:
        bad_paths = (
            "/abs/Leanc.olean",
            "../Leanc.olean",
            "a/../b.olean",
            "a/*.olean",
            "a?.olean",
            "a[1].olean",
            "Leanc.txt",
            "Leanc.olean.bak",
            "Leanc",
            "",
            5,
        )
        for bad in bad_paths:
            data = self.stage2()
            data["tc"]["source"]["parity_allow"] = ["Leanc.ilean", bad]
            with self.subTest(path=bad):
                self.source_refused(
                    data,
                    f"parity_allow: {bad!r} is not a relative path of a lib/lean artifact",
                )

    def test_all_six_suffixes_accepted(self) -> None:
        names = [
            f"X{s}"
            for s in (
                ".olean",
                ".olean.private",
                ".olean.server",
                ".ilean",
                ".ir",
                ".sig",
            )
        ]
        data = self.stage2()
        data["tc"]["source"]["parity_allow"] = names
        self.assertEqual(self.source(data).parity_allow, tuple(names))


class LeanPatchLoaderTests(unittest.TestCase):
    PATH = "audits/patches/lean4-x.patch"

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        (self.repo / "audits" / "patches").mkdir(parents=True)
        self.tools = self.repo / "audits" / "tools.json"
        self.body = b"patch body\n"
        (self.repo / self.PATH).write_bytes(self.body)
        self.digest = hashlib.sha256(self.body).hexdigest()

    def source(self, data: dict[str, Any]) -> Any:
        self.tools.write_text(json.dumps(data), encoding="utf-8")
        return toolchain.load_source_pins(self.tools, "tc")

    def source_refused(self, data: Any, *needles: str) -> None:
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            self.source(data)
        for needle in needles:
            self.assertIn(needle, str(ctx.exception))

    def with_patch(self, **patch: Any) -> dict[str, Any]:
        data = sample()
        data["tc"]["source"]["lean_patch"] = {
            "path": self.PATH,
            "sha256": self.digest,
            **patch,
        }
        return data

    def test_no_lean_patch_loads_as_none(self) -> None:
        self.assertIsNone(self.source(sample()).lean_patch)

    def test_lean_patch_round_trips(self) -> None:
        pins = self.source(self.with_patch())
        self.assertEqual(pins.lean_patch, toolchain.LeanPatch(self.PATH, self.digest))

    def test_bad_paths_are_refused(self) -> None:
        for bad in (
            "audits/patches/../x.patch",
            "x.patch",
            "audits/patches/x.diff",
            "audits/patches/x.patch",
            "audits/patches/lean4.patch",
            "audits/patches/lean4lean-x.patch",
        ):
            with self.subTest(bad=bad):
                self.source_refused(self.with_patch(path=bad), "lean_patch", "path")

    def test_bad_sha256_is_refused(self) -> None:
        for bad in ("A" * 64, "1" * 63, 5):
            with self.subTest(bad=bad):
                self.source_refused(self.with_patch(sha256=bad), "lean_patch", "sha256")

    def test_extra_and_missing_keys_are_refused(self) -> None:
        self.source_refused(self.with_patch(extra="x"), "extra: unknown key")
        data = self.with_patch()
        del data["tc"]["source"]["lean_patch"]["sha256"]
        self.source_refused(data, "sha256 is missing")
        data = self.with_patch()
        data["tc"]["source"]["lean_patch"] = "x"
        self.source_refused(data, "lean_patch", "not an object")

    def test_missing_file_is_refused(self) -> None:
        (self.repo / self.PATH).unlink()
        self.source_refused(self.with_patch(), "lean_patch", self.PATH)

    def test_symlinked_patch_is_refused(self) -> None:
        real = self.repo / "audits" / "patches" / "real.patch"
        (self.repo / self.PATH).rename(real)
        (self.repo / self.PATH).symlink_to(real)
        self.source_refused(self.with_patch(), "lean_patch", self.PATH)

    def test_changed_file_is_refused(self) -> None:
        (self.repo / self.PATH).write_bytes(b"other\n")
        self.source_refused(
            self.with_patch(), f"lean_patch: sha256 differs from {self.PATH}"
        )


def _manifest(**provenance: Any) -> Any:
    return toolchain.Manifest(root="prefix", files={}, provenance=provenance)


def _pins(patch_sha: str | None) -> Any:
    patch = (
        toolchain.LeanPatch("audits/patches/lean4-x.patch", patch_sha)
        if patch_sha
        else None
    )
    return toolchain.SourcePins(
        url="https://example.com/l",
        commit="a" * 40,
        targets=(),
        externals={},
        manifest_sha256=None,
        lean_patch=patch,
        stage=1,
    )


class ProvenanceProblemTests(unittest.TestCase):
    def test_matching_patch_and_integer_epoch_is_clean(self) -> None:
        manifest = _manifest(lean_patch_sha256="2" * 64, source_date_epoch=1)
        self.assertIsNone(toolchain.provenance_problem(manifest, _pins("2" * 64)))

    def test_null_with_no_patch_is_clean(self) -> None:
        manifest = _manifest(lean_patch_sha256=None, source_date_epoch=0)
        self.assertIsNone(toolchain.provenance_problem(manifest, _pins(None)))

    def test_missing_key_is_refused(self) -> None:
        self.assertEqual(
            toolchain.provenance_problem(_manifest(source_date_epoch=1), _pins(None)),
            "manifest has no lean_patch_sha256",
        )

    def test_differing_hash_is_refused(self) -> None:
        manifest = _manifest(lean_patch_sha256="3" * 64, source_date_epoch=1)
        self.assertEqual(
            toolchain.provenance_problem(manifest, _pins("2" * 64)),
            f'manifest lean_patch_sha256 "{"3" * 64}" differs from audits/tools.json "{"2" * 64}"',
        )

    def test_patch_pinned_but_manifest_null_is_refused(self) -> None:
        manifest = _manifest(lean_patch_sha256=None, source_date_epoch=1)
        self.assertIn(
            "differs from audits/tools.json",
            toolchain.provenance_problem(manifest, _pins("2" * 64)) or "",
        )

    def test_manifest_patch_with_no_pin_is_refused(self) -> None:
        manifest = _manifest(lean_patch_sha256="3" * 64, source_date_epoch=1)
        self.assertIn(
            "differs from audits/tools.json null",
            toolchain.provenance_problem(manifest, _pins(None)) or "",
        )

    def test_epoch_must_be_a_real_integer(self) -> None:
        want = "manifest source_date_epoch is missing or not an integer"
        for epoch in (True, False, "1", 1.0, None):
            with self.subTest(epoch=epoch):
                manifest = _manifest(lean_patch_sha256=None, source_date_epoch=epoch)
                self.assertEqual(
                    toolchain.provenance_problem(manifest, _pins(None)), want
                )
        self.assertEqual(
            toolchain.provenance_problem(
                _manifest(lean_patch_sha256=None), _pins(None)
            ),
            want,
        )

    def test_read_manifest_keeps_exactly_the_provenance_keys_present(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tree = Path(tmp)
            write_tree(tree, {"prefix/bin/lean": b"x"}, source_date_epoch=7)
            self.assertEqual(
                toolchain.read_manifest(tree).provenance,
                {"lean_patch_sha256": None, "source_date_epoch": 7},
            )
            doc = json.loads((tree / "MANIFEST.json").read_text(encoding="utf-8"))
            del doc["lean_patch_sha256"]
            (tree / "MANIFEST.json").write_text(json.dumps(doc), encoding="utf-8")
            self.assertEqual(
                toolchain.read_manifest(tree).provenance, {"source_date_epoch": 7}
            )


class PinReasonProvenanceTests(HostCase):
    """audit_external._pin_reason refuses a pinned tree whose provenance differs (R7)."""

    def pinned_reason(self, **provenance: Any) -> str | None:
        doc = tools_doc(V434)
        self.write_tools(doc)
        tree = toolchain.tree_dir(self.cache, V434)
        write_tree(tree, {"prefix/bin/lean": b"x"}, **provenance)
        manifest = json.loads((tree / "MANIFEST.json").read_text(encoding="utf-8"))
        manifest["commits"] = toolchain.expected_commits(self.tools, V434)
        (tree / "MANIFEST.json").write_text(json.dumps(manifest), encoding="utf-8")
        # the pin is the altered manifest's own hash, so only provenance can refuse it
        doc[V434]["source"]["manifest_sha256"] = toolchain.file_sha256(
            tree / "MANIFEST.json"
        )
        self.write_tools(doc)
        reason, found = audit_external._pin_reason(self.tools, V434, tree)
        self.assertEqual(found is None, reason is not None)
        return reason

    REPIN = (
        "; the pinned manifest disagrees with audits/tools.json: rebuild with "
        f"make audit-toolchain TOOLCHAIN={V434} and re-pin source.manifest_sha256"
    )

    def test_matching_provenance_is_accepted(self) -> None:
        self.assertIsNone(self.pinned_reason())

    def test_a_different_patch_hash_is_refused(self) -> None:
        reason = self.pinned_reason(lean_patch_sha256="4" * 64)
        self.assertIn(f'manifest lean_patch_sha256 "{"4" * 64}" differs', reason or "")
        self.assertTrue((reason or "").endswith(self.REPIN), reason)

    def test_a_bad_epoch_is_refused(self) -> None:
        reason = self.pinned_reason(source_date_epoch="0")
        self.assertIn("source_date_epoch is missing or not an integer", reason or "")
        self.assertTrue((reason or "").endswith(self.REPIN), reason)


class PreflightTests(HostCase):
    def test_unpinned_toolchain_refused_before_any_git_call(self) -> None:
        self.write_tools({"builder": tools_doc(V434)["builder"]})
        self.refused(V434, "source is missing")
        self.assertEqual(self.git_calls(), [])

    def test_moved_tag_refused_before_any_clone_or_dockerfile_check(self) -> None:
        self.write_tools(tools_doc(V434))
        self.remote("cadical", f"{'0' * 40}\trefs/tags/v1\n")
        self.remote("mimalloc", f"{MIMALLOC_SHA}\trefs/tags/v2\n")
        (self.audits / "toolchain" / "Dockerfile").write_bytes(b"changed")
        self.refused(
            V434,
            f"cadical: tag v1 now names {'0' * 40}, pinned {CADICAL_SHA}: update the reviewed pin",
        )
        calls = self.git_calls()
        self.assertTrue(calls)
        self.assertTrue(all(c.startswith("ls-remote ") for c in calls), calls)

    def test_lightweight_tag_accepted(self) -> None:
        plan = self.plan()
        self.assertEqual(plan.version, "4.34.1")

    def test_annotated_tag_peeled_line_accepted(self) -> None:
        self.write_tools(tools_doc(V434))
        self.remote(
            "cadical", f"{'7' * 40}\trefs/tags/v1\n{CADICAL_SHA}\trefs/tags/v1^{{}}\n"
        )
        self.remote("mimalloc", f"{MIMALLOC_SHA}\trefs/tags/v2\n")
        toolchain.preflight(
            V434, self.tools, self.cache, audit_external.toolchain_git, self.elan
        )

    def test_missing_tag_refused(self) -> None:
        self.write_tools(tools_doc(V434))
        self.remote("mimalloc", f"{MIMALLOC_SHA}\trefs/tags/v2\n")
        self.refused(V434, "cadical: tag v1 not found")

    def test_dockerfile_hash_mismatch_refused(self) -> None:
        self.write_tools(tools_doc(V434))
        self.tags_ok()
        (self.audits / "toolchain" / "Dockerfile").write_bytes(b"FROM other\n")
        self.refused(V434, "Dockerfile: sha256 is ")

    def test_toolchain_name_must_be_a_release_tag(self) -> None:
        doc = tools_doc(V434)
        doc["leanprover/lean4:nightly"] = doc[V434]
        self.write_tools(doc)
        self.refused(
            "leanprover/lean4:nightly", "not a leanprover/lean4:vX.Y.Z release tag"
        )

    def test_v434_clones_lean4export_not_con_leche(self) -> None:
        plan = self.plan(V434)
        names = [c.name for c in plan.clones]
        self.assertEqual(
            names, ["lean4", "cadical", "mimalloc", "leangz", "lean4export"]
        )
        pins = {c.name: c.commit for c in plan.clones}
        self.assertEqual(pins["lean4"], "a" * 40)
        self.assertEqual(pins["leangz"], "d" * 40)
        self.assertEqual(pins["lean4export"], "9" * 40)
        self.assertIsNone(plan.v4330_root)

    def test_v436_without_v433_tree_refused_with_remedy(self) -> None:
        self.write_tools(tools_doc(V436))
        self.tags_ok()
        self.refused(V436, f"make audit-toolchain TOOLCHAIN={V433}")

    def test_v436_with_clean_v433_tree(self) -> None:
        tree = toolchain.tree_dir(self.cache, V433)
        write_v433_tree(tree, {"prefix/bin/lean": b"lean", "prefix/lib/x": b"x"})
        plan = self.plan(V436)
        self.assertEqual(plan.v4330_root, tree / "prefix")
        self.assertEqual(
            [c.name for c in plan.clones],
            ["lean4", "cadical", "mimalloc", "nanoda", "leangz", "con-leche"],
        )

    def test_v436_with_changed_v433_tree_refused_with_remedy(self) -> None:
        tree = toolchain.tree_dir(self.cache, V433)
        write_v433_tree(tree, {"prefix/bin/lean": b"lean"})
        (tree / "prefix/bin/lean").write_bytes(b"leaN")
        self.write_tools(tools_doc(V436))
        self.tags_ok()
        self.refused(V436, "prefix/bin/lean: changed")
        self.refused(V436, f"make audit-toolchain TOOLCHAIN={V433}")

    def test_v436_with_v433_tree_missing_the_patch_key_refused_with_remedy(
        self,
    ) -> None:
        tree = toolchain.tree_dir(self.cache, V433)
        write_v433_tree(tree, {"prefix/bin/lean": b"lean"})
        doc = json.loads((tree / "MANIFEST.json").read_text(encoding="utf-8"))
        del doc["lean_patch_sha256"]
        (tree / "MANIFEST.json").write_text(json.dumps(doc), encoding="utf-8")
        self.write_tools(tools_doc(V436))
        self.tags_ok()
        self.refused(V436, "manifest has no lean_patch_sha256")
        self.refused(V436, f"make audit-toolchain TOOLCHAIN={V433}")

    def test_v436_accepts_the_v433_trees_own_patch_hash(self) -> None:
        tree = toolchain.tree_dir(self.cache, V433)
        write_tree(tree, {"prefix/bin/lean": b"lean"}, lean_patch_sha256=V433_PATCH_SHA)
        self.assertEqual(self.plan(V436).v4330_root, tree / "prefix")

    def test_v436_refuses_a_v433_tree_built_without_the_v433_patch(self) -> None:
        write_tree(
            toolchain.tree_dir(self.cache, V433),
            {"prefix/bin/lean": b"lean"},
            lean_patch_sha256=None,
        )
        self.write_tools(tools_doc(V436))
        self.tags_ok()
        self.refused(
            V436, f"differs from audits/tools.json {json.dumps(V433_PATCH_SHA)}"
        )
        self.refused(V436, f"make audit-toolchain TOOLCHAIN={V433}")

    def test_v436_with_v433_tree_of_another_patch_refused_with_remedy(self) -> None:
        write_v433_tree(
            toolchain.tree_dir(self.cache, V433),
            {"prefix/bin/lean": b"lean"},
            lean_patch_sha256="4" * 64,
        )
        self.write_tools(tools_doc(V436))
        self.tags_ok()
        self.refused(V436, f'manifest lean_patch_sha256 "{"4" * 64}" differs')
        self.refused(V436, f"make audit-toolchain TOOLCHAIN={V433}")

    def test_v436_with_v433_tree_of_a_bad_epoch_refused(self) -> None:
        write_v433_tree(
            toolchain.tree_dir(self.cache, V433),
            {"prefix/bin/lean": b"lean"},
            source_date_epoch=True,
        )
        self.write_tools(tools_doc(V436))
        self.tags_ok()
        self.refused(V436, "manifest source_date_epoch is missing or not an integer")

    def test_v436_tree_without_bin_refused(self) -> None:
        write_v433_tree(toolchain.tree_dir(self.cache, V433), {"prefix/lib/x": b"x"})
        self.write_tools(tools_doc(V436))
        self.tags_ok()
        self.refused(V436, "has no bin/")

    def test_missing_lean4export_pin_refused_before_any_network_call(self) -> None:
        doc = tools_doc(V434)
        del doc[V434]["lean4export"]
        self.write_tools(doc)
        self.tags_ok()
        self.refused(V434, "lean4export")
        self.assertEqual(self.git_calls(), [])

    def test_unsafe_url_refused_before_any_network_call(self) -> None:
        for bad in ("a;b", "a#b", 'a"b', "a\\b"):
            with self.subTest(bad=bad):
                doc = tools_doc(V434)
                doc[V434]["source"]["externals"]["cadical"]["url"] = (
                    f"https://example.com/{bad}"
                )
                self.write_tools(doc)
                self.refused(
                    V434, "cadical: url has a character unsafe in a git config value"
                )
                self.assertEqual(self.git_calls(), [])

    def test_clone_name_clash_refused(self) -> None:
        doc = tools_doc(V434)
        doc[V434]["source"]["externals"]["leangz"] = {
            "url": "https://example.com/leangz",
            "commit": "5" * 40,
        }
        self.write_tools(doc)
        self.tags_ok()
        self.refused(V434, "two clones are named leangz")


class LinkManifestTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tree = Path(tmp.name) / "tree"
        write_tree(self.tree, {"prefix/lib/a.so.1.0": b"a", "prefix/lib/z": b"z"})
        (self.tree / "prefix/lib/a.so.1").symlink_to("a.so.1.0")
        (self.tree / "prefix/lib/a.so").symlink_to("a.so.1")
        (self.tree / "prefix/dir").symlink_to("lib")
        self.links = {
            "prefix/lib/a.so.1": "a.so.1.0",
            "prefix/lib/a.so": "a.so.1",
            "prefix/dir": "lib",
        }
        self.write()

    def write(self, **changes: Any) -> None:
        doc = json.loads((self.tree / "MANIFEST.json").read_text(encoding="utf-8"))
        doc["links"] = self.links
        doc.update(changes)
        (self.tree / "MANIFEST.json").write_text(json.dumps(doc), encoding="utf-8")

    def test_exactly_the_listed_links_verify_including_a_chain_and_a_directory(
        self,
    ) -> None:
        self.assertIsNone(toolchain.verify_tree(self.tree))
        self.assertEqual(toolchain.read_manifest(self.tree).links, self.links)

    def test_unlisted_link_is_refused(self) -> None:
        (self.tree / "prefix/lib/new").symlink_to("z")
        self.assertEqual(
            toolchain.verify_tree(self.tree), "prefix/lib/new: is a symlink"
        )

    def test_unlisted_directory_link_is_refused(self) -> None:
        del self.links["prefix/dir"]
        self.write()
        self.assertEqual(toolchain.verify_tree(self.tree), "prefix/dir: is a symlink")

    def test_changed_target_is_refused_naming_both(self) -> None:
        (self.tree / "prefix/lib/a.so.1").unlink()
        (self.tree / "prefix/lib/a.so.1").symlink_to("z")
        self.assertEqual(
            toolchain.verify_tree(self.tree),
            "prefix/lib/a.so.1: link target is z, manifest a.so.1.0",
        )

    def test_a_file_where_a_link_is_listed_is_refused(self) -> None:
        (self.tree / "prefix/lib/a.so").unlink()
        (self.tree / "prefix/lib/a.so").write_bytes(b"x")
        self.assertEqual(
            toolchain.verify_tree(self.tree), "prefix/lib/a.so: is not a symlink"
        )

    def test_a_link_where_a_file_is_listed_is_refused(self) -> None:
        (self.tree / "prefix/lib/z").unlink()
        (self.tree / "prefix/lib/z").symlink_to("a.so.1.0")
        self.assertEqual(toolchain.verify_tree(self.tree), "prefix/lib/z: is a symlink")

    def test_an_equivalent_spelling_of_the_target_is_refused(self) -> None:
        (self.tree / "prefix/lib/d").mkdir()
        (self.tree / "prefix/lib/x").symlink_to("z")
        self.links = {**self.links, "prefix/lib/x": "z"}
        self.write()
        self.assertIsNone(toolchain.verify_tree(self.tree))
        for spelling in ("./z", "d/../z", "z/", "../lib/z"):
            (self.tree / "prefix/lib/x").unlink()
            (self.tree / "prefix/lib/x").symlink_to(spelling)
            with self.subTest(spelling=spelling):
                self.assertEqual(
                    toolchain.verify_tree(self.tree),
                    f"prefix/lib/x: link target is {spelling}, manifest z",
                )

    def test_a_missing_link_is_refused(self) -> None:
        (self.tree / "prefix/lib/a.so").unlink()
        self.assertEqual(toolchain.verify_tree(self.tree), "prefix/lib/a.so: missing")

    def test_bad_links_sections_are_refused_by_the_reader(self) -> None:
        cases: list[Any] = [
            [],
            {"": "x"},
            {"/abs": "x"},
            {"../x": "x"},
            {"MANIFEST.json": "x"},
            {"prefix/lib/z": "x"},
            {"prefix/l": ""},
            {"prefix/l": "/abs"},
            {"prefix/l": "a\x00b"},
            {"prefix/l": 1},
        ]
        for bad in cases:
            self.links = bad
            self.write()
            with self.subTest(bad=bad):
                self.assertRaises(
                    toolchain.ToolchainError, toolchain.read_manifest, self.tree
                )

    def test_a_manifest_without_links_reads_as_no_links(self) -> None:
        doc = json.loads((self.tree / "MANIFEST.json").read_text(encoding="utf-8"))
        del doc["links"]
        (self.tree / "MANIFEST.json").write_text(json.dumps(doc), encoding="utf-8")
        self.assertEqual(toolchain.read_manifest(self.tree).links, {})


class LinkResolutionTests(unittest.TestCase):
    """Links are judged on disk: a lexically fine chain must still resolve inside the root."""

    ROOT = "prefix/root"

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.tree = self.tmp / "tree"
        (self.tree / self.ROOT / "lib").mkdir(parents=True)
        (self.tree / self.ROOT / "lib/libz.so.1.2.11").write_bytes(b"z")
        (self.tree / "prefix/other").write_bytes(b"outside the root")
        self.root = self.tree / self.ROOT

    def links(self, links: dict[str, str]) -> None:
        for rel, target in links.items():
            (self.root / rel).symlink_to(target)

    def manifest(self) -> dict[str, str]:
        """Write the manifest a faithful build would write, but without write_manifest's
        refusals, so verify_tree is tested on its own."""
        files: dict[str, str] = {}
        links: dict[str, str] = {}
        for here, dirs, names in os.walk(self.tree / "prefix"):
            for name in [*dirs, *names]:
                path = Path(here) / name
                rel = str(path.relative_to(self.tree))
                if path.is_symlink():
                    links[rel] = os.readlink(path)
                elif path.is_file():
                    files[rel] = hashlib.sha256(path.read_bytes()).hexdigest()
        doc = {"root": self.ROOT, "files": files, "links": links}
        (self.tree / "MANIFEST.json").write_text(json.dumps(doc), encoding="utf-8")
        return links

    def verify(self) -> str | None:
        self.manifest()
        return toolchain.verify_tree(self.tree)

    def test_legitimate_chains_and_directory_links_verify(self) -> None:
        self.links(
            {
                "lib/libz.so": "libz.so.1",
                "lib/libz.so.1": "libz.so.1.2.11",
                "here": ".",
                "sibling": "lib",
                "lib/up-and-down": "../lib/libz.so.1.2.11",
            }
        )
        self.assertIsNone(self.verify())

    def test_the_reviewers_chain_is_refused_by_verify_tree(self) -> None:
        deep = "/".join(["b"] * 12 + [".."] * 12) + "/etc/passwd"
        self.links({"b": ".", "up": "b/..", "a": deep, "viaup": "up/other"})
        problem = self.verify()
        self.assertIsNotNone(problem)
        self.assertRegex(problem or "", r"link target .* leaves the tree")

    def test_each_escaping_link_is_refused_by_verify_tree(self) -> None:
        deep = "/".join(["b"] * 12 + [".."] * 12) + "/etc/passwd"
        for name, target in (("up", "b/.."), ("a", deep)):
            self.links({"b": ".", name: target})
            with self.subTest(name=name):
                self.assertIn(f"{self.ROOT}/{name}: link target", self.verify() or "")
                self.assertIn("leaves the tree", self.verify() or "")
            for victim in self.root.iterdir():
                if victim.is_symlink():
                    victim.unlink()

    def test_a_dangling_link_is_refused(self) -> None:
        self.links({"gone": "lib/missing"})
        self.assertIn("root/gone: link target lib/missing", self.verify() or "")

    def test_a_link_loop_is_refused(self) -> None:
        self.links({"loop-a": "loop-b", "loop-b": "loop-a"})
        self.assertIn("link target", self.verify() or "")

    def test_the_reviewers_chain_is_refused_by_write_manifest(self) -> None:
        deep = "/".join(["b"] * 12 + [".."] * 12) + "/etc/passwd"
        (self.tree / "prefix/other").unlink()
        for name, target in (("up", "b/.."), ("a", deep)):
            self.links({"b": ".", name: target})
            with self.subTest(name=name):
                with self.assertRaises(toolchain.ToolchainError) as ctx:
                    toolchain.write_manifest(
                        self.tree,
                        self.ROOT,
                        *self.facts_and_plan(),
                        toolchain.Provenance(EPOCH, None),
                    )
                self.assertRegex(str(ctx.exception), "link target .* leaves the tree")
            for victim in self.root.iterdir():
                if victim.is_symlink():
                    victim.unlink()

    def facts_and_plan(self) -> tuple[dict[str, Any], Any]:
        plan = toolchain.Plan(
            toolchain=V434,
            version="4.34.1",
            source=toolchain.SourcePins(
                "https://example.com/lean4", "a" * 40, (), {}, None, stage=1
            ),
            builder=toolchain.load_builder(TOOLS),
            clones=(),
            dockerfile=DOCKERFILE,
            v4330_root=None,
        )
        facts = {
            "root": self.ROOT,
            "githash": "a" * 40,
            "version": "version 4.34.1",
            "checkouts": {},
            "cargo_locks": {},
            "packages_sha256": "2" * 64,
        }
        return facts, plan

    def test_write_manifest_accepts_the_legitimate_chain(self) -> None:
        self.links({"lib/libz.so": "libz.so.1", "lib/libz.so.1": "libz.so.1.2.11"})
        self.links({"here": ".", "sibling": "lib"})
        (self.tree / "prefix/other").unlink()
        toolchain.write_manifest(
            self.tree,
            self.ROOT,
            *self.facts_and_plan(),
            toolchain.Provenance(EPOCH, None),
        )
        self.assertIsNone(toolchain.verify_tree(self.tree))


class VerifyTreeTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tree = Path(tmp.name) / "tree"
        write_tree(self.tree, {"prefix/bin/lean": b"lean", "prefix/lib/a.so": b"a"})

    def test_clean_tree(self) -> None:
        self.assertIsNone(toolchain.verify_tree(self.tree))

    def test_changed_byte(self) -> None:
        (self.tree / "prefix/lib/a.so").write_bytes(b"b")
        problem = toolchain.verify_tree(self.tree)
        self.assertIsNotNone(problem)
        self.assertIn("prefix/lib/a.so: changed", problem or "")

    def test_missing_file(self) -> None:
        (self.tree / "prefix/lib/a.so").unlink()
        self.assertEqual(toolchain.verify_tree(self.tree), "prefix/lib/a.so: missing")

    def test_extra_file(self) -> None:
        (self.tree / "prefix/lib/extra").write_bytes(b"x")
        self.assertEqual(
            toolchain.verify_tree(self.tree), "prefix/lib/extra: is not in the manifest"
        )

    def test_symlinked_file_even_if_listed_target_exists(self) -> None:
        (self.tree / "prefix/lib/link").symlink_to("a.so")
        self.assertEqual(
            toolchain.verify_tree(self.tree), "prefix/lib/link: is a symlink"
        )

    def test_symlinked_directory(self) -> None:
        shutil.rmtree(self.tree / "prefix/lib")
        outside = self.tree.parent / "outside"
        outside.mkdir()
        (outside / "a.so").write_bytes(b"a")
        (self.tree / "prefix/lib").symlink_to(outside)
        self.assertEqual(toolchain.verify_tree(self.tree), "prefix/lib: is a symlink")

    def test_symlink_replacing_a_listed_file(self) -> None:
        (self.tree / "prefix/lib/a.so").unlink()
        (self.tree / "prefix/lib/a.so").symlink_to("../bin/lean")
        self.assertEqual(
            toolchain.verify_tree(self.tree), "prefix/lib/a.so: is a symlink"
        )

    def test_missing_manifest(self) -> None:
        (self.tree / "MANIFEST.json").unlink()
        self.assertIn(
            "MANIFEST.json: cannot read", toolchain.verify_tree(self.tree) or ""
        )

    def write_manifest(self, data: Any) -> None:
        (self.tree / "MANIFEST.json").write_text(json.dumps(data), encoding="utf-8")

    def manifest_refused(self, data: Any, message: str) -> None:
        self.write_manifest(data)
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.read_manifest(self.tree)
        self.assertEqual(str(ctx.exception), f"tree/MANIFEST.json: {message}")
        self.assertEqual(
            toolchain.verify_tree(self.tree), f"tree/MANIFEST.json: {message}"
        )

    def test_bad_file_keys_refused_one_by_one(self) -> None:
        for key in (
            "../x",
            "/etc/x",
            "a/../b",
            "MANIFEST.json",
            "a\x00b",
            "",
            "a//b",
            "./x",
            "a/",
            "a/./b",
        ):
            with self.subTest(key=key):
                self.manifest_refused(
                    {"root": "prefix", "files": {key: "a" * 64}},
                    f"files: {key!r} is not a plain relative path",
                )

    def test_bad_roots_refused_one_by_one(self) -> None:
        for root in ("/abs", "../x", "a/../b", "a\x00b", "", "./p", "p/", 3, None):
            with self.subTest(root=root):
                self.manifest_refused(
                    {"root": root, "files": {}},
                    "root is missing or not a relative path",
                )

    def test_bad_manifest_shapes_refused(self) -> None:
        self.manifest_refused([], "root is missing or not a relative path")
        self.manifest_refused(
            {"root": "prefix", "files": []}, "files is missing or not an object"
        )
        self.manifest_refused(
            {"root": "prefix", "files": {"prefix/x": "A" * 64}},
            "files: prefix/x: sha256 is not 64 lowercase hex",
        )
        self.manifest_refused(
            {"root": "prefix", "files": {"prefix/x": 3}},
            "files: prefix/x: sha256 is not 64 lowercase hex",
        )

    def test_unreadable_directory_hides_nothing(self) -> None:
        hidden = self.tree / "prefix" / "hidden"
        hidden.mkdir()
        (hidden / "evil").write_bytes(b"e")
        hidden.chmod(0o300)
        self.addCleanup(hidden.chmod, 0o700)
        problem = toolchain.verify_tree(self.tree)
        self.assertIsNotNone(problem)
        self.assertRegex(problem or "", r"^prefix/hidden: cannot be listed: ")

    def test_unreadable_listed_file_is_a_difference_not_an_exception(self) -> None:
        path = self.tree / "prefix/lib/a.so"
        path.chmod(0)
        self.addCleanup(path.chmod, 0o600)
        problem = toolchain.verify_tree(self.tree)
        self.assertRegex(problem or "", r"^prefix/lib/a\.so: cannot be read: ")

    def test_fifo_is_not_a_regular_file(self) -> None:
        os.mkfifo(self.tree / "prefix/fifo")
        self.assertEqual(
            toolchain.verify_tree(self.tree), "prefix/fifo: is not a regular file"
        )

    def test_listed_directory_is_not_a_regular_file(self) -> None:
        manifest = toolchain.read_manifest(self.tree)
        files = {**manifest.files, "prefix/lib": "a" * 64}
        self.write_manifest({"root": "prefix", "files": files})
        self.assertEqual(
            toolchain.verify_tree(self.tree), "prefix/lib: is not a regular file"
        )

    def hash_within_seconds(self, path: Path) -> str:
        """hash_regular on a daemon thread: a dropped O_NONBLOCK fails here, not hangs."""
        outcome: list[BaseException | str] = []

        def target() -> None:
            try:
                outcome.append(toolchain.hash_regular(path))
            except OSError as exc:
                outcome.append(exc)

        worker = threading.Thread(target=target, daemon=True)
        worker.start()
        worker.join(5)
        self.assertFalse(worker.is_alive(), f"hash_regular({path.name}) blocked")
        result = outcome[0]
        if isinstance(result, BaseException):
            raise result
        return result

    def test_hashing_refuses_a_symlink_and_a_fifo_without_blocking(self) -> None:
        link = self.tree / "link"
        link.symlink_to("prefix/lib/a.so")
        os.mkfifo(self.tree / "fifo")
        for name in ("link", "fifo"):
            with self.subTest(name=name), self.assertRaises(OSError):
                self.hash_within_seconds(self.tree / name)
        self.assertEqual(
            self.hash_within_seconds(self.tree / "prefix/lib/a.so"),
            hashlib.sha256(b"a").hexdigest(),
        )

    def test_read_manifest_ignores_extra_keys(self) -> None:
        data = {"root": "prefix", "files": {}, "image": "x"}
        (self.tree / "MANIFEST.json").write_text(json.dumps(data), encoding="utf-8")
        manifest = toolchain.read_manifest(self.tree)
        self.assertEqual((manifest.root, manifest.files), ("prefix", {}))


REAL_GIT = shutil.which("git") or "git"
REAL_PATH = os.environ["PATH"]


def git(cwd: Path, *args: str) -> str:
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update({"GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_NOSYSTEM": "1"})
    base = [
        REAL_GIT,
        "-c",
        "user.name=t",
        "-c",
        "user.email=t@t",
        "-c",
        "commit.gpgsign=false",
    ]
    done = subprocess.run(
        [*base, *args], cwd=cwd, env=env, check=True, capture_output=True, text=True
    )
    return done.stdout.strip()


class CloneTests(HostCase):
    def test_clone_all_clones_each_name_at_its_pin(self) -> None:
        plan = self.plan(V434)
        clones = []
        for name in (c.name for c in plan.clones):
            repo = self.tmp / "upstream" / name
            repo.mkdir(parents=True)
            git(repo, "init", "-q")
            (repo / "f").write_text(name, encoding="utf-8")
            git(repo, "add", "f")
            git(repo, "commit", "-q", "-m", "first")
            first = git(repo, "rev-parse", "HEAD")
            (repo / "f").write_text(name + "2", encoding="utf-8")
            git(repo, "commit", "-q", "-am", "second")
            clones.append(toolchain.Clone(name, f"file://{repo}", first))
        plan = dataclasses.replace(plan, clones=tuple(clones))
        work = self.tmp / "work"
        with mock.patch.dict(os.environ, {"PATH": REAL_PATH}):
            toolchain.clone_all(plan, work, audit_external.toolchain_clone)
        self.assertEqual(
            sorted(p.name for p in (work / "in").iterdir()),
            sorted(c.name for c in clones),
        )
        for clone in clones:
            dest = work / "in" / clone.name
            with self.subTest(name=clone.name):
                self.assertEqual(git(dest, "rev-parse", "HEAD"), clone.commit)
                self.assertEqual(git(dest, "config", "remote.origin.url"), clone.url)

    def test_clone_all_calls_the_clone_function_once_per_clone_in_work_in(self) -> None:
        plan = self.plan(V434)
        seen: list[tuple[str, Path, str]] = []
        work = self.tmp / "w"
        toolchain.clone_all(plan, work, lambda u, d, c: seen.append((u, d, c)))
        self.assertEqual(
            seen, [(c.url, work / "in" / c.name, c.commit) for c in plan.clones]
        )

    def test_clone_failure_is_a_setup_error(self) -> None:
        plan = self.plan(V434)
        plan = dataclasses.replace(
            plan, clones=(toolchain.Clone("lean4", "file:///nonexistent/x", "a" * 40),)
        )
        with self.assertRaises(audit_external.SetupError):
            toolchain.clone_all(plan, self.tmp / "w2", audit_external.toolchain_clone)


class FullCloneTests(HostCase):
    def make_upstream(self) -> tuple[Path, str, str]:
        repo = Path(tempfile.mkdtemp(dir=self.tmp))
        git(repo, "init", "-q")
        git(repo, "config", "uploadpack.allowFilter", "true")
        (repo / "f").write_text("1", encoding="utf-8")
        git(repo, "add", "f")
        git(repo, "commit", "-q", "-m", "first")
        first = git(repo, "rev-parse", "HEAD")
        (repo / "f").write_text("2", encoding="utf-8")
        git(repo, "commit", "-q", "-am", "second")
        return repo, first, git(repo, "rev-parse", "HEAD")

    def test_toolchain_clones_are_full_and_reclonable_offline(self) -> None:
        repo, first, _ = self.make_upstream()
        dest = self.tmp / "host" / "cadical"
        with mock.patch.dict(os.environ, {"PATH": REAL_PATH}):
            audit_external.toolchain_clone(f"file://{repo}", dest, first)
            again = self.tmp / "again"
            subprocess.run(
                [REAL_GIT, "clone", "-q", f"file://{dest}", str(again)],
                check=True,
                capture_output=True,
                env={
                    "PATH": REAL_PATH,
                    "HOME": str(self.tmp),
                    "GIT_ALLOW_PROTOCOL": "file",
                    "GIT_CONFIG_GLOBAL": "/dev/null",
                },
            )
        self.assertEqual(git(again, "show", "-s", "--format=%H", first), first)
        self.assertEqual(git(again, "cat-file", "-t", f"{first}:f"), "blob")

    def clone_argvs(self, **kwargs: bool) -> list[list[str]]:
        repo, first, _ = self.make_upstream()
        seen: list[list[str]] = []
        real = audit_external._outside

        def spy(argv: list[str], **kw: Any) -> Any:
            seen.append(list(argv))
            return real(argv, **kw)

        with (
            mock.patch.dict(os.environ, {"PATH": REAL_PATH}),
            mock.patch.object(audit_external, "_outside", spy),
        ):
            audit_external._clone_at(
                f"file://{repo}",
                Path(tempfile.mkdtemp(dir=self.tmp)) / "dest",
                first,
                **kwargs,
            )
        return [a for a in seen if "clone" in a]

    def test_clone_at_is_blobless_by_default_and_full_on_request(self) -> None:
        self.assertIn("--filter=blob:none", self.clone_argvs()[0])
        self.assertNotIn("--filter=blob:none", self.clone_argvs(blobless=False)[0])


class ArgvTests(HostCase):
    def setUp(self) -> None:
        super().setUp()
        self.plan_v434 = self.plan(V434)
        self.work = Path("/w")

    @staticmethod
    def values(argv: list[str], flag: str) -> list[str]:
        return [argv[i + 1] for i, a in enumerate(argv[:-1]) if a == flag]

    def test_build_argv_is_offline_with_job_and_cargo_read_only(self) -> None:
        argv = toolchain.build_argv(self.plan_v434, self.work, None, EPOCH)
        self.assertEqual(argv[:3], ["docker", "run", "--rm"])
        self.assertEqual(argv[argv.index("--network") + 1], "none")
        self.assertIn("CARGO_NET_OFFLINE=true", self.values(argv, "-e"))
        mounts = self.values(argv, "-v")
        self.assertEqual([m for m in mounts if not m.endswith(":ro")], ["/w/rw:/work"])
        self.assertIn("/w/in:/in:ro", mounts)
        self.assertIn("/w/job:/job:ro", mounts)
        self.assertIn("/w/cargo:/cargo:ro", mounts)
        driver = SCRIPT.parent / "audit_toolchain_inner.py"
        self.assertIn(f"{driver}:/driver/inner.py:ro", mounts)
        self.assertEqual(argv[argv.index("--user") + 1], f"{os.getuid()}:{os.getgid()}")
        self.assertEqual(
            argv[-4:], ["python3", "/driver/inner.py", "build", "/job/job.json"]
        )
        self.assertEqual(argv[-5], toolchain.image_tag(self.plan_v434.builder))

    def test_build_run_carries_the_source_date_epoch_and_fetch_does_not(self) -> None:
        build = self.values(
            toolchain.build_argv(self.plan_v434, self.work, None, EPOCH), "-e"
        )
        self.assertIn(f"SOURCE_DATE_EPOCH={EPOCH}", build)
        fetch = self.values(toolchain.fetch_argv(self.plan_v434, self.work), "-e")
        self.assertFalse([e for e in fetch if e.startswith("SOURCE_DATE_EPOCH")])

    def test_environment_per_run(self) -> None:
        build = self.values(
            toolchain.build_argv(self.plan_v434, self.work, None, EPOCH), "-e"
        )
        fetch = self.values(toolchain.fetch_argv(self.plan_v434, self.work), "-e")
        for env, extra in (
            (build, ("HOME=/work/home", "CARGO_HOME=/work/cargo")),
            (fetch, ("HOME=/tmp/home", "CARGO_HOME=/cargo")),
        ):
            for want in (
                "GIT_CONFIG_GLOBAL=/job/gitconfig",
                "GIT_ALLOW_PROTOCOL=file",
                *extra,
            ):
                with self.subTest(want=want):
                    self.assertIn(want, env)

    def test_fetch_argv_has_network_and_only_the_cargo_mount_writable(self) -> None:
        argv = toolchain.fetch_argv(self.plan_v434, self.work)
        self.assertNotIn("--network", argv)
        self.assertNotIn("CARGO_NET_OFFLINE=true", argv)
        self.assertEqual(
            argv[-4:], ["python3", "/driver/inner.py", "fetch", "/job/job.json"]
        )
        mounts = self.values(argv, "-v")
        self.assertEqual(
            [m for m in mounts if not m.endswith(":ro")], ["/w/cargo:/cargo"]
        )
        self.assertIn("/w/job:/job:ro", mounts)
        self.assertFalse([m for m in mounts if ":/work" in m])

    def test_v4330_root_is_mounted_read_only_in_the_build(self) -> None:
        argv = toolchain.build_argv(self.plan_v434, self.work, Path("/t/prefix"), EPOCH)
        self.assertIn("/t/prefix:/v4330:ro", self.values(argv, "-v"))
        self.assertFalse(
            any(
                "/v4330" in m
                for m in self.values(
                    toolchain.build_argv(self.plan_v434, self.work, None, EPOCH), "-v"
                )
            )
        )

    def test_image_argv_tags_by_dockerfile_hash(self) -> None:
        builder = self.plan_v434.builder
        argv = toolchain.image_argv(builder, Path("/d"))
        tag = f"math-proofs-audit-toolchain:{builder.dockerfile_sha256[:12]}"
        self.assertEqual(
            argv, ["docker", "build", "-t", tag, "-f", "/d/Dockerfile", "/d"]
        )

    def test_gitconfig_has_one_instead_of_per_clone(self) -> None:
        plan = self.plan(V434)
        text = toolchain.git_config(plan, self.work_dir())
        self.assertEqual(text.count("insteadOf"), len(plan.clones))
        for clone in plan.clones:
            self.assertIn(
                f'[url "file:///in/{clone.name}"]\n\tinsteadOf = {clone.url}\n', text
            )
        written = (self.work_dir() / "job" / "gitconfig").read_text(encoding="utf-8")
        self.assertEqual(written, text)

    def test_git_config_refuses_unsafe_urls(self) -> None:
        plan = self.plan(V434)
        for bad in ("a;b", "a#b", 'a"b', "a\\b", "a b"):
            with self.subTest(bad=bad):
                clone = toolchain.Clone("cadical", f"https://x/{bad}", "a" * 40)
                broken = dataclasses.replace(plan, clones=(clone,))
                with self.assertRaisesRegex(
                    toolchain.ToolchainError, "^cadical: url has"
                ):
                    toolchain.git_config(broken, self.work_dir())

    def work_dir(self) -> Path:
        return self.tmp / "work"

    def test_job_json_matches_the_drivers_keys(self) -> None:
        plan = self.plan(V434)
        toolchain.write_job(plan, self.work_dir(), 7, False)
        job = json.loads(
            (self.work_dir() / "job" / "job.json").read_text(encoding="utf-8")
        )
        self.assertEqual(
            job,
            {
                "toolchain": V434,
                "version": "4.34.1",
                "commit": "a" * 40,
                "targets": [],
                "jobs": 7,
                "lean_patch": None,
                "stage": 1,
                "externals": {"cadical": CADICAL_SHA, "mimalloc": MIMALLOC_SHA},
            },
        )
        self.assertTrue((self.work_dir() / "rw" / "home").is_dir())
        self.assertTrue((self.work_dir() / "cargo").is_dir())


class PlatformTests(unittest.TestCase):
    def test_x86_64_passes_with_surrounding_whitespace(self) -> None:
        toolchain.check_platform(lambda: (0, "x86_64\n"))

    def test_an_unreachable_daemon_names_the_exit_code(self) -> None:
        with self.assertRaisesRegex(
            toolchain.ToolchainError,
            r"^cannot reach the Docker daemon \(docker info exited 1\)$",
        ):
            toolchain.check_platform(lambda: (1, "x86_64\n"))

    def test_a_timed_out_probe_is_refused_as_unreachable(self) -> None:
        def hangs() -> tuple[int, str]:
            raise subprocess.TimeoutExpired(["docker", "info"], 30)

        with self.assertRaisesRegex(
            toolchain.ToolchainError,
            r"^cannot reach the Docker daemon \(docker info timed out\)$",
        ):
            toolchain.check_platform(hangs)

    def test_empty_output_is_refused_as_not_x86_64(self) -> None:
        with self.assertRaisesRegex(toolchain.ToolchainError, "linux/amd64 only"):
            toolchain.check_platform(lambda: (0, "\n"))

    def test_another_architecture_is_refused_naming_it(self) -> None:
        with self.assertRaisesRegex(
            toolchain.ToolchainError,
            r"^linux/amd64 only \(the Docker daemon reports aarch64\); "
            r"build on an x86_64 Linux host, not under emulation$",
        ):
            toolchain.check_platform(lambda: (0, "aarch64\n"))


class StageLeanPatchTests(HostCase):
    def patched_plan(self) -> Any:
        plan = self.plan(V434)
        pin = toolchain.LeanPatch(V433_PATCH_PATH, V433_PATCH_SHA)
        return dataclasses.replace(
            plan, source=dataclasses.replace(plan.source, lean_patch=pin)
        )

    def test_no_pin_stages_nothing_and_returns_none(self) -> None:
        work = self.tmp / "work"
        self.assertIsNone(toolchain.stage_lean_patch(self.plan(V434), self.tools, work))
        self.assertFalse((work / "job" / "lean.patch").exists())

    def test_a_pinned_patch_is_copied_byte_for_byte(self) -> None:
        work = self.tmp / "work"
        got = toolchain.stage_lean_patch(self.patched_plan(), self.tools, work)
        self.assertEqual(got, V433_PATCH_SHA)
        self.assertEqual((work / "job" / "lean.patch").read_bytes(), V433_PATCH)

    def test_a_changed_patch_is_refused_with_the_loaders_message(self) -> None:
        plan = self.patched_plan()
        (self.tmp / V433_PATCH_PATH).write_bytes(b"edited\n")
        work = self.tmp / "work"
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.stage_lean_patch(plan, self.tools, work)
        self.assertIn(
            f"lean_patch: sha256 differs from {V433_PATCH_PATH}", str(ctx.exception)
        )
        self.assertFalse((work / "job" / "lean.patch").exists())

    def test_a_rewrite_between_check_and_copy_cannot_change_the_staged_bytes(
        self,
    ) -> None:
        plan = self.patched_plan()
        path = self.tmp / V433_PATCH_PATH
        real = toolchain.read_regular
        reads: list[Path] = []

        def swap_after(target: Path) -> bytes:
            reads.append(target)
            found = real(target)
            path.write_bytes(b"swapped in after the check\n")
            return found

        work = self.tmp / "work"
        with mock.patch.object(toolchain, "read_regular", swap_after):
            toolchain.stage_lean_patch(plan, self.tools, work)
        self.assertEqual(len(reads), 1)
        self.assertEqual((work / "job" / "lean.patch").read_bytes(), V433_PATCH)

    def test_staging_returns_the_digest_of_the_bytes_it_wrote(self) -> None:
        work = self.tmp / "work"
        got = toolchain.stage_lean_patch(self.patched_plan(), self.tools, work)
        staged = (work / "job" / "lean.patch").read_bytes()
        self.assertEqual(got, hashlib.sha256(staged).hexdigest())

    def test_a_symlinked_patch_is_refused(self) -> None:
        plan = self.patched_plan()
        path = self.tmp / V433_PATCH_PATH
        real = self.tmp / "real.patch"
        real.write_bytes(V433_PATCH)
        path.unlink()
        path.symlink_to(real)
        with self.assertRaises(toolchain.ToolchainError):
            toolchain.stage_lean_patch(plan, self.tools, self.tmp / "work")

    def test_a_missing_patch_is_refused(self) -> None:
        plan = self.patched_plan()
        (self.tmp / V433_PATCH_PATH).unlink()
        with self.assertRaisesRegex(toolchain.ToolchainError, "cannot be read"):
            toolchain.stage_lean_patch(plan, self.tools, self.tmp / "work")

    def test_job_json_names_the_staged_patch(self) -> None:
        plan = self.patched_plan()
        toolchain.write_job(plan, self.tmp / "work", 2, True)
        job = json.loads((self.tmp / "work/job/job.json").read_text(encoding="utf-8"))
        self.assertEqual(job["lean_patch"], "/job/lean.patch")


class ReadRegularTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def test_returns_the_bytes_of_a_regular_file(self) -> None:
        (self.tmp / "f").write_bytes(b"abc")
        self.assertEqual(toolchain.read_regular(self.tmp / "f"), b"abc")

    def test_refuses_a_symlink_and_a_directory(self) -> None:
        (self.tmp / "f").write_bytes(b"abc")
        (self.tmp / "l").symlink_to(self.tmp / "f")
        (self.tmp / "d").mkdir()
        for name in ("l", "d"):
            with self.subTest(name=name), self.assertRaises(OSError):
                toolchain.read_regular(self.tmp / name)


class SourceDateEpochTests(unittest.TestCase):
    def epoch(self, out: str) -> int:
        calls: list[list[str]] = []

        def runner(argv: list[str]) -> str:
            calls.append(argv)
            return out

        got = toolchain.source_date_epoch(Path("/w"), "a" * 40, runner)
        self.assertEqual(
            calls,
            [["git", "-C", "/w/in/lean4", "log", "-1", "--format=%ct", "a" * 40]],
        )
        return got

    def test_a_decimal_integer_is_returned(self) -> None:
        self.assertEqual(self.epoch("1700000000\n"), 1700000000)

    def test_zero_is_accepted(self) -> None:
        self.assertEqual(self.epoch("0\n"), 0)

    def test_anything_else_is_refused(self) -> None:
        for bad in ("", "abc\n", "-5\n", "1.5\n", "12 34\n", "\u0663\n"):
            with (
                self.subTest(bad=bad),
                self.assertRaisesRegex(
                    toolchain.ToolchainError, "not a decimal integer"
                ),
            ):
                self.epoch(bad)


def good_facts(plan: Any, root: str = "prefix") -> dict[str, Any]:
    """The facts.json a faithful build writes for `plan` (the driver's keys)."""
    return {
        "root": root,
        "githash": plan.source.commit,
        "version": f"Lean (version {plan.version}, x86_64-linux-gnu, commit x, Release)",
        "checkouts": {c.url: [c.commit] for c in plan.clones},
        "cargo_locks": {"src/leangz/Cargo.lock": "1" * 64},
        "lean_patch_sha256": None,
        "packages_sha256": "2" * 64,
    }


class CheckFactsTests(HostCase):
    def refused_with(
        self,
        plan: Any,
        facts: dict[str, Any],
        *needles: str,
        staged: str | None = None,
    ) -> None:
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.check_facts(plan, facts, staged)
        for needle in needles:
            self.assertIn(needle, str(ctx.exception))

    def test_faithful_facts_pass_for_every_toolchain(self) -> None:
        for tc in (V434, V436):
            if tc == V436:
                (self.cache / "audit-tools").mkdir(exist_ok=True)
                self.make_v433_tree()
            with self.subTest(tc=tc):
                plan = self.plan(tc)
                toolchain.check_facts(plan, good_facts(plan), None)

    def make_v433_tree(self) -> None:
        tree = toolchain.tree_dir(self.cache, V433)
        (tree / "prefix/bin").mkdir(parents=True)
        write_v433_tree(tree, {"prefix/bin/lean": b"x"})

    def test_external_at_another_commit_names_it_and_both_values(self) -> None:
        plan = self.plan()
        facts = good_facts(plan)
        facts["checkouts"]["https://example.com/cadical"] = ["e" * 40]
        self.refused_with(plan, facts, "cadical", "e" * 40, CADICAL_SHA)

    def test_any_listed_commit_must_equal_the_pin(self) -> None:
        plan = self.plan()
        facts = good_facts(plan)
        facts["checkouts"]["https://example.com/lean4"] = ["a" * 40, "d" * 40]
        self.refused_with(plan, facts, "lean", "d" * 40)

    def test_missing_checkout_is_refused_for_every_clone(self) -> None:
        plan = self.plan()
        for clone in plan.clones:
            facts = good_facts(plan)
            del facts["checkouts"][clone.url]
            with self.subTest(clone=clone.name):
                self.refused_with(plan, facts, clone.name, clone.commit)

    def test_empty_commit_list_is_a_missing_checkout(self) -> None:
        plan = self.plan()
        facts = good_facts(plan)
        facts["checkouts"]["https://example.com/cadical"] = []
        self.refused_with(plan, facts, "cadical")

    def test_githash_must_equal_the_source_commit(self) -> None:
        plan = self.plan()
        facts = good_facts(plan)
        facts["githash"] = "0" * 40
        self.refused_with(plan, facts, "lean", "0" * 40, "a" * 40)

    def test_version_must_name_the_toolchain_version(self) -> None:
        plan = self.plan()
        for text in (
            "Lean (version 4.34.2, x)",
            "Lean (version 4.3.1, x)",
            "Lean (version 4.34.10, x)",
            "Lean (version 4.34.1-rc1, x)",
            "Lean (version 4.34.1-pre, x)",
            "Lean (version 4.34.1.1, x)",
            "nothing",
        ):
            facts = good_facts(plan)
            facts["version"] = text
            with self.subTest(text=text):
                self.refused_with(plan, facts, "lean", text, "4.34.1")

    def test_a_matching_patch_digest_passes(self) -> None:
        plan = self.plan()
        facts = good_facts(plan)
        facts["lean_patch_sha256"] = "5" * 64
        toolchain.check_facts(plan, facts, "5" * 64)

    def test_a_different_patch_digest_is_refused_with_both_values(self) -> None:
        plan = self.plan()
        facts = good_facts(plan)
        facts["lean_patch_sha256"] = "6" * 64
        self.refused_with(
            plan,
            facts,
            f'facts: lean_patch_sha256 "{"6" * 64}" differs from the staged patch "{"5" * 64}"',
            staged="5" * 64,
        )

    def test_a_patch_reported_when_none_was_staged_is_refused(self) -> None:
        plan = self.plan()
        facts = good_facts(plan)
        facts["lean_patch_sha256"] = "6" * 64
        self.refused_with(
            plan,
            facts,
            f'lean_patch_sha256 "{"6" * 64}" differs from the staged patch null',
        )

    def test_no_patch_reported_when_one_was_staged_is_refused(self) -> None:
        plan = self.plan()
        self.refused_with(
            plan,
            good_facts(plan),
            f'lean_patch_sha256 null differs from the staged patch "{"5" * 64}"',
            staged="5" * 64,
        )

    def test_a_missing_patch_key_is_refused_even_when_none_was_staged(self) -> None:
        plan = self.plan()
        facts = good_facts(plan)
        del facts["lean_patch_sha256"]
        self.refused_with(plan, facts, "lean_patch_sha256")

    def test_malformed_facts_are_refused_not_raised_as_key_errors(self) -> None:
        plan = self.plan()
        for key in ("githash", "version", "checkouts"):
            facts = good_facts(plan)
            del facts[key]
            with self.subTest(key=key):
                self.refused_with(plan, facts, key)
        facts = good_facts(plan)
        facts["checkouts"] = []
        self.refused_with(plan, facts, "checkouts")


class JobStageTests(HostCase):
    """The job file carries the plan's stage; a stage-1 manifest never does."""

    def job_for(self, stage: int) -> dict[str, Any]:
        plan = self.plan(V434)
        plan = dataclasses.replace(
            plan, source=dataclasses.replace(plan.source, stage=stage)
        )
        work = self.tmp / f"work{stage}"
        toolchain.write_job(plan, work, 3, False)
        return json.loads((work / "job" / "job.json").read_text(encoding="utf-8"))

    def test_write_job_carries_the_plans_stage(self) -> None:
        self.assertEqual(self.job_for(1)["stage"], 1)
        self.assertEqual(self.job_for(2)["stage"], 2)

    def test_stage1_manifest_has_exactly_the_pre_stage_key_set(self) -> None:
        plan = self.plan(V434)
        self.assertEqual(plan.source.stage, 1)
        tree = self.tmp / "tree"
        for rel, data in {
            "prefix/bin/lean": b"lean",
            "prefix/lib/lean/Init.olean": b"init",
        }.items():
            (tree / rel).parent.mkdir(parents=True, exist_ok=True)
            (tree / rel).write_bytes(data)
        toolchain.write_job(plan, self.tmp / "work", 3, False)
        toolchain.write_manifest(
            tree,
            "prefix",
            good_facts(plan),
            plan,
            toolchain.Provenance(EPOCH, None),
        )
        doc = json.loads((tree / "MANIFEST.json").read_text(encoding="utf-8"))
        self.assertEqual(
            set(doc),
            {
                "cargo_locks",
                "commits",
                "dockerfile_sha256",
                "files",
                "githash",
                "image",
                "lean_patch_sha256",
                "links",
                "packages_sha256",
                "root",
                "source_date_epoch",
                "version",
            },
        )


class WriteManifestTests(HostCase):
    def build_tree(self, root: str = "prefix") -> Path:
        tree = self.tmp / "tree"
        files = {
            f"{root}/bin/lean": b"lean",
            f"{root}/lib/bundled/libz.so.1": b"zlib",
            f"{root}/lib/lean/Init.olean": b"init",
        }
        for rel, data in files.items():
            (tree / rel).parent.mkdir(parents=True, exist_ok=True)
            (tree / rel).write_bytes(data)
        return tree

    def written(self, tc: str = V434, root: str = "prefix") -> tuple[Any, Any, str]:
        plan = self.plan(tc)
        tree = self.build_tree(root)
        digest = toolchain.write_manifest(
            tree, root, good_facts(plan, root), plan, toolchain.Provenance(EPOCH, None)
        )
        doc = json.loads((tree / "MANIFEST.json").read_text(encoding="utf-8"))
        return plan, doc, digest

    def test_provenance_keys_round_trip_and_pass_the_check(self) -> None:
        plan, doc, _ = self.written()
        self.assertEqual(doc["source_date_epoch"], EPOCH)
        self.assertIsNone(doc["lean_patch_sha256"])
        manifest = toolchain.read_manifest(self.tmp / "tree")
        self.assertIsNone(toolchain.provenance_problem(manifest, plan.source))

    def test_the_recorded_digest_is_the_one_passed_not_the_pin(self) -> None:
        plan = self.plan(V434)
        pin = toolchain.LeanPatch(V433_PATCH_PATH, V433_PATCH_SHA)
        plan = dataclasses.replace(
            plan, source=dataclasses.replace(plan.source, lean_patch=pin)
        )
        tree = self.build_tree()
        toolchain.write_manifest(
            tree, "prefix", good_facts(plan), plan, toolchain.Provenance(EPOCH, None)
        )
        self.assertIsNone(toolchain.read_manifest(tree).provenance["lean_patch_sha256"])

    def test_the_staged_patch_digest_is_recorded(self) -> None:
        plan = self.plan(V434)
        pin = toolchain.LeanPatch(V433_PATCH_PATH, V433_PATCH_SHA)
        plan = dataclasses.replace(
            plan, source=dataclasses.replace(plan.source, lean_patch=pin)
        )
        tree = self.build_tree()
        toolchain.write_manifest(
            tree,
            "prefix",
            good_facts(plan),
            plan,
            toolchain.Provenance(EPOCH, V433_PATCH_SHA),
        )
        manifest = toolchain.read_manifest(tree)
        self.assertEqual(manifest.provenance["lean_patch_sha256"], V433_PATCH_SHA)
        self.assertIsNone(toolchain.provenance_problem(manifest, plan.source))

    def test_returns_the_sha256_of_the_manifest_file(self) -> None:
        _, _, digest = self.written()
        self.assertEqual(
            digest,
            hashlib.sha256(
                (self.tmp / "tree" / "MANIFEST.json").read_bytes()
            ).hexdigest(),
        )

    def test_lists_every_regular_file_including_bundled_libraries(self) -> None:
        _, doc, _ = self.written()
        self.assertEqual(doc["root"], "prefix")
        self.assertEqual(
            doc["files"],
            {
                "prefix/bin/lean": hashlib.sha256(b"lean").hexdigest(),
                "prefix/lib/bundled/libz.so.1": hashlib.sha256(b"zlib").hexdigest(),
                "prefix/lib/lean/Init.olean": hashlib.sha256(b"init").hexdigest(),
            },
        )

    def test_nested_root_keeps_the_prefix_in_every_path(self) -> None:
        _, doc, _ = self.written(root="prefix/lean-4.34.1-linux")
        self.assertEqual(doc["root"], "prefix/lean-4.34.1-linux")
        self.assertTrue(
            all(k.startswith("prefix/lean-4.34.1-linux/") for k in doc["files"])
        )

    def test_records_the_pins_and_facts(self) -> None:
        plan, doc, _ = self.written()
        self.assertEqual(doc["image"], plan.builder.image)
        self.assertEqual(doc["dockerfile_sha256"], plan.builder.dockerfile_sha256)
        self.assertEqual(doc["packages_sha256"], "2" * 64)
        self.assertEqual(doc["cargo_locks"], {"src/leangz/Cargo.lock": "1" * 64})
        self.assertEqual(doc["githash"], plan.source.commit)
        self.assertIn("version 4.34.1", doc["version"])
        self.assertEqual(
            doc["commits"],
            {
                "lean": "a" * 40,
                "cadical": CADICAL_SHA,
                "mimalloc": MIMALLOC_SHA,
                "leantar": plan.builder.leantar.commit,
                "lean4export": "9" * 40,
            },
        )
        self.assertNotIn("v4330_manifest_sha256", doc)

    def test_v436_records_con_leche_and_the_v433_manifest_hash(self) -> None:
        (self.cache / "audit-tools").mkdir(exist_ok=True)
        tree433 = toolchain.tree_dir(self.cache, V433)
        (tree433 / "prefix/bin").mkdir(parents=True)
        write_v433_tree(tree433, {"prefix/bin/lean": b"x"})
        plan, doc, _ = self.written(V436)
        self.assertEqual(doc["commits"]["con-leche"], plan.builder.con_leche.commit)
        self.assertEqual(doc["commits"]["nanoda"], "f" * 40)
        self.assertNotIn("lean4export", doc["commits"])
        self.assertEqual(
            doc["v4330_manifest_sha256"],
            hashlib.sha256((tree433 / "MANIFEST.json").read_bytes()).hexdigest(),
        )

    def test_the_written_tree_verifies(self) -> None:
        self.written()
        self.assertIsNone(toolchain.verify_tree(self.tmp / "tree"))

    def test_an_escaping_link_fails_the_build(self) -> None:
        plan = self.plan()
        for target in ("../../x", "/etc/passwd", "../../../prefix/bin/lean"):
            tree = self.build_tree()
            (tree / "prefix/bin/link").symlink_to(target)
            with self.subTest(target=target):
                with self.assertRaises(toolchain.ToolchainError) as ctx:
                    toolchain.write_manifest(
                        tree,
                        "prefix",
                        good_facts(plan),
                        plan,
                        toolchain.Provenance(EPOCH, None),
                    )
                self.assertEqual(
                    str(ctx.exception),
                    f"prefix/bin/link: link target {target} leaves the tree",
                )
            shutil.rmtree(tree)

    def test_links_inside_the_root_are_recorded_and_verify(self) -> None:
        plan = self.plan()
        tree = self.build_tree()
        (tree / "prefix/lib/libz.so").symlink_to("bundled/libz.so.1")
        (tree / "prefix/lib/chain-a").symlink_to("chain-b")
        (tree / "prefix/lib/chain-b").symlink_to("../bin/lean")
        (tree / "prefix/lib/dirlink").symlink_to("bundled")
        toolchain.write_manifest(
            tree, "prefix", good_facts(plan), plan, toolchain.Provenance(EPOCH, None)
        )
        doc = json.loads((tree / "MANIFEST.json").read_text(encoding="utf-8"))
        self.assertEqual(
            doc["links"],
            {
                "prefix/lib/libz.so": "bundled/libz.so.1",
                "prefix/lib/chain-a": "chain-b",
                "prefix/lib/chain-b": "../bin/lean",
                "prefix/lib/dirlink": "bundled",
            },
        )
        self.assertNotIn("prefix/lib/dirlink", doc["files"])
        self.assertIsNone(toolchain.verify_tree(tree))

    def test_a_link_may_not_leave_a_nested_root(self) -> None:
        plan = self.plan()
        root = "prefix/lean-4.34.1-linux"
        tree = self.build_tree(root)
        (tree / root / "lib/up").symlink_to("../../other")
        with self.assertRaisesRegex(toolchain.ToolchainError, "leaves the tree"):
            toolchain.write_manifest(
                tree,
                root,
                good_facts(plan, root),
                plan,
                toolchain.Provenance(EPOCH, None),
            )

    def test_a_root_that_is_a_symlink_is_refused(self) -> None:
        plan = self.plan()
        tree = self.tmp / "tree"
        real = self.tmp / "elsewhere"
        (real / "bin").mkdir(parents=True)
        (real / "bin/lean").write_text("x", encoding="utf-8")
        tree.mkdir()
        (tree / "prefix").symlink_to(real)
        with self.assertRaisesRegex(toolchain.ToolchainError, "symbolic link"):
            toolchain.write_manifest(
                tree,
                "prefix",
                good_facts(plan),
                plan,
                toolchain.Provenance(EPOCH, None),
            )

    def test_v433_hash_is_the_one_preflight_verified(self) -> None:
        (self.cache / "audit-tools").mkdir(exist_ok=True)
        tree433 = toolchain.tree_dir(self.cache, V433)
        (tree433 / "prefix/bin").mkdir(parents=True)
        write_v433_tree(tree433, {"prefix/bin/lean": b"x"})
        verified = hashlib.sha256((tree433 / "MANIFEST.json").read_bytes()).hexdigest()
        plan = self.plan(V436)
        self.assertEqual(plan.v4330_manifest_sha256, verified)
        # a planted inner MANIFEST.json, and a manifest changed after preflight
        (tree433 / "prefix" / "MANIFEST.json").write_text("{}", encoding="utf-8")
        (tree433 / "MANIFEST.json").write_text("{}", encoding="utf-8")
        tree = self.build_tree()
        toolchain.write_manifest(
            tree, "prefix", good_facts(plan), plan, toolchain.Provenance(EPOCH, None)
        )
        doc = json.loads((tree / "MANIFEST.json").read_text(encoding="utf-8"))
        self.assertEqual(doc["v4330_manifest_sha256"], verified)

    def test_v433_manifest_is_read_once_and_the_bytes_read_are_hashed(self) -> None:
        (self.cache / "audit-tools").mkdir(exist_ok=True)
        tree433 = toolchain.tree_dir(self.cache, V433)
        (tree433 / "prefix/bin").mkdir(parents=True)
        write_v433_tree(tree433, {"prefix/bin/lean": b"x"})
        genuine = (tree433 / "MANIFEST.json").read_bytes()
        reads: list[Path] = []
        original = toolchain._manifest_bytes

        def swapping(tree: Path) -> bytes:
            reads.append(tree)
            return original(tree) if len(reads) == 1 else b"{}"

        with mock.patch.object(toolchain, "_manifest_bytes", swapping):
            plan = self.plan(V436)
        self.assertEqual(len(reads), 1)
        self.assertEqual(
            plan.v4330_manifest_sha256, hashlib.sha256(genuine).hexdigest()
        )

    def test_other_toolchains_carry_no_v433_hash(self) -> None:
        self.assertIsNone(self.plan(V434).v4330_manifest_sha256)

    def test_a_root_that_is_not_in_the_tree_is_refused(self) -> None:
        plan = self.plan()
        tree = self.build_tree()
        for root in ("prefix/nope", ".", "../x", "/abs"):
            with self.subTest(root=root), self.assertRaises(toolchain.ToolchainError):
                toolchain.write_manifest(
                    tree,
                    root,
                    good_facts(plan, root),
                    plan,
                    toolchain.Provenance(EPOCH, None),
                )


class InstallTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.final = self.tmp / "lean-src" / "tc"
        self.new = self.tmp / "lean-src" / "tc.new"
        self.new.mkdir(parents=True)
        (self.new / "f").write_text("new", encoding="utf-8")

    def test_installs_into_a_missing_final(self) -> None:
        toolchain.install(self.new, self.final)
        self.assertEqual((self.final / "f").read_text(encoding="utf-8"), "new")
        self.assertFalse(self.new.exists())

    def test_replaces_an_existing_tree_and_leaves_no_aside_copy(self) -> None:
        self.final.mkdir()
        (self.final / "f").write_text("old", encoding="utf-8")
        toolchain.install(self.new, self.final)
        self.assertEqual((self.final / "f").read_text(encoding="utf-8"), "new")
        self.assertEqual(sorted(p.name for p in self.final.parent.iterdir()), ["tc"])

    def test_an_undeletable_aside_copy_is_returned_not_raised(self) -> None:
        self.final.mkdir()
        stuck = self.final / "stuck"
        stuck.mkdir()
        (stuck / "f").write_text("old", encoding="utf-8")
        stuck.chmod(0o500)
        aside = self.final.with_name(f"tc.old-{os.getpid()}")
        self.addCleanup(lambda: (aside / "stuck").chmod(0o700))
        leftover = toolchain.install(self.new, self.final)
        self.assertEqual(leftover, aside)
        self.assertEqual((self.final / "f").read_text(encoding="utf-8"), "new")

    def test_a_clean_install_returns_none(self) -> None:
        self.assertIsNone(toolchain.install(self.new, self.final))

    def test_failed_swap_restores_the_old_tree(self) -> None:
        self.final.mkdir()
        (self.final / "f").write_text("old", encoding="utf-8")
        with self.assertRaises(OSError):
            toolchain.install(self.tmp / "missing", self.final)
        self.assertEqual((self.final / "f").read_text(encoding="utf-8"), "old")
        self.assertEqual(
            sorted(p.name for p in self.final.parent.iterdir()), ["tc", "tc.new"]
        )


def expected_digest(files: dict[str, bytes]) -> str:
    """The release digest by Design 2's serialization, computed here and not by the code under test."""
    suffixes = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".sig")
    lines = [
        f"{hashlib.sha256(data).hexdigest()}  {rel}\n"
        for rel, data in sorted(files.items(), key=lambda item: item[0].encode("utf-8"))
        if rel.endswith(suffixes)
    ]
    return hashlib.sha256("".join(lines).encode("utf-8")).hexdigest()


def write_release(elan: Path, tc: str, files: dict[str, bytes]) -> Path:
    lib = elan / "toolchains" / toolchain.elan_name(tc) / "lib" / "lean"
    for rel, data in files.items():
        (lib / rel).parent.mkdir(parents=True, exist_ok=True)
        (lib / rel).write_bytes(data)
    return lib


RELEASE_FILES = {
    "Init.ir": b"ir",
    "Init/X.olean": b"x",
    "Init/Y.olean.private": b"y",
    "Lean.ilean": b"i",
    "Std.sig": b"s",
    "libleanshared.so": b"native",
    "libInit.a": b"archive",
}


class ReleaseListingTests(HostCase):
    def stage2_doc(self, digest: str, allow: list[str]) -> dict[str, Any]:
        doc = tools_doc(V436)
        src = doc[V436]["source"]
        src["stage"] = 2
        src["release_lib_sha256"] = digest
        src["parity_allow"] = allow
        return doc

    def stage2_refusal(self, doc: dict[str, Any]) -> str:
        self.write_tools(doc)
        self.tags_ok()
        with (
            mock.patch.object(audit_external, "toolchain_clone") as clone,
            self.assertRaises(toolchain.ToolchainError) as ctx,
        ):
            toolchain.preflight(
                V436, self.tools, self.cache, audit_external.toolchain_git, self.elan
            )
        clone.assert_not_called()
        # the network tag check comes after the release checks, so a refusal costs seconds
        self.assertEqual(self.git_calls(), [])
        return str(ctx.exception)

    def test_release_lib_path(self) -> None:
        self.assertEqual(
            toolchain.release_lib(Path("/e"), V436),
            Path("/e/toolchains/leanprover--lean4---v4.36.0/lib/lean"),
        )

    def test_listing_is_the_artifact_files_in_utf8_byte_order(self) -> None:
        lib = write_release(self.elan, V436, RELEASE_FILES)
        (lib / "link.olean").symlink_to(lib / "Init.ir")
        listing = toolchain.release_listing(lib)
        self.assertEqual(
            [rel for rel, _ in listing],
            [
                "Init.ir",
                "Init/X.olean",
                "Init/Y.olean.private",
                "Lean.ilean",
                "Std.sig",
            ],
        )
        self.assertEqual(listing[0], ("Init.ir", hashlib.sha256(b"ir").hexdigest()))

    def test_init_ir_sorts_before_init_slash_x(self) -> None:
        # '.' is 0x2e and '/' is 0x2f, so the byte order puts Init.ir first
        lib = write_release(self.elan, V436, {"Init/X.olean": b"x", "Init.ir": b"ir"})
        self.assertEqual(
            [rel for rel, _ in toolchain.release_listing(lib)],
            ["Init.ir", "Init/X.olean"],
        )

    def test_path_order_wins_where_hash_order_disagrees(self) -> None:
        by_hash = sorted(
            (hashlib.sha256(bytes([n])).hexdigest(), bytes([n])) for n in range(8)
        )
        high, low = by_hash[-1][1], by_hash[0][1]
        files = {"a.olean": high, "b.olean": low}
        self.assertGreater(
            hashlib.sha256(files["a.olean"]).hexdigest(),
            hashlib.sha256(files["b.olean"]).hexdigest(),
        )
        lib = write_release(self.elan, V436, files)
        listing = toolchain.release_listing(lib)
        self.assertEqual([rel for rel, _ in listing], ["a.olean", "b.olean"])
        self.assertEqual(toolchain.listing_digest(listing), expected_digest(files))

    def test_digest_matches_the_independent_serialization(self) -> None:
        lib = write_release(self.elan, V436, RELEASE_FILES)
        self.assertEqual(
            toolchain.listing_digest(toolchain.release_listing(lib)),
            expected_digest(RELEASE_FILES),
        )

    def test_digest_of_an_empty_listing_is_the_hash_of_nothing(self) -> None:
        self.assertEqual(toolchain.listing_digest([]), hashlib.sha256(b"").hexdigest())

    def test_missing_release_is_refused_with_the_remedy(self) -> None:
        message = self.stage2_refusal(self.stage2_doc("0" * 64, ["Leanc.olean"]))
        lib = toolchain.release_lib(self.elan, V436)
        self.assertEqual(
            message,
            f"audit-toolchain: {V436}: release parity: no release toolchain at {lib}; "
            f"install it with: elan toolchain install {V436}",
        )

    def test_digest_mismatch_is_refused(self) -> None:
        write_release(self.elan, V436, {**RELEASE_FILES, "Leanc.olean": b"c"})
        want = "0" * 64
        got = expected_digest({**RELEASE_FILES, "Leanc.olean": b"c"})
        message = self.stage2_refusal(self.stage2_doc(want, ["Leanc.olean"]))
        self.assertEqual(
            message,
            f"audit-toolchain: {V436}: release parity: release lib/lean digest {got} "
            f"does not match the pinned {want}",
        )

    def test_parity_allow_path_absent_from_the_release_is_refused(self) -> None:
        files = {**RELEASE_FILES, "Leanc.olean": b"c"}
        write_release(self.elan, V436, files)
        message = self.stage2_refusal(
            self.stage2_doc(expected_digest(files), ["Leanc.olean", "Nope.olean"])
        )
        self.assertEqual(
            message,
            f"audit-toolchain: {V436}: release parity: parity_allow path Nope.olean "
            "is not in the release lib/lean",
        )

    def test_a_matching_release_passes_preflight(self) -> None:
        files = {**RELEASE_FILES, "Leanc.olean": b"c"}
        write_release(self.elan, V436, files)
        write_v433_tree(
            toolchain.tree_dir(self.cache, V433), {"prefix/bin/lean": b"lean"}
        )
        self.write_tools(self.stage2_doc(expected_digest(files), ["Leanc.olean"]))
        self.tags_ok()
        plan = toolchain.preflight(
            V436, self.tools, self.cache, audit_external.toolchain_git, self.elan
        )
        self.assertEqual(plan.source.stage, 2)

    def test_stage_one_skips_the_release_checks(self) -> None:
        # no release exists under self.elan
        self.assertEqual(self.plan(V434).source.stage, 1)

    def test_byte_order_beats_a_per_directory_sort(self) -> None:
        # os.walk yields a directory's files before descending, so sorting each directory
        # gives A.olean, Init.ir, B/x.olean; the byte order is A.olean, B/x.olean, Init.ir
        lib = write_release(
            self.elan, V436, {"A.olean": b"a", "B/x.olean": b"b", "Init.ir": b"i"}
        )
        self.assertEqual(
            [rel for rel, _ in toolchain.release_listing(lib)],
            ["A.olean", "B/x.olean", "Init.ir"],
        )

    def test_a_non_utf8_file_name_is_refused_by_repr(self) -> None:
        lib = write_release(self.elan, V436, {"A.olean": b"a"})
        bad = os.fsdecode(b"\xff.olean")
        (lib / bad).write_bytes(b"x")
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.release_listing(lib)
        self.assertIn(repr(bad), str(ctx.exception))

    def test_a_non_regular_artifact_names_its_path_once(self) -> None:
        lib = write_release(self.elan, V436, {"A.olean": b"a"})
        os.mkfifo(lib / "pipe.olean")
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.release_listing(lib)
        message = str(ctx.exception)
        self.assertEqual(message.count(str(lib / "pipe.olean")), 1)
        self.assertIn("not a regular file", message)

    def test_a_stage_two_pin_without_its_keys_is_refused(self) -> None:
        pins = toolchain.load_source_pins(TOOLS, V434)
        for keys in (
            {"release_lib_sha256": None, "parity_allow": ("Leanc.olean",)},
            {"release_lib_sha256": "0" * 64, "parity_allow": None},
        ):
            with self.subTest(keys=keys):
                bad = dataclasses.replace(pins, stage=2, **keys)
                with self.assertRaises(toolchain.ReleaseParityError):
                    toolchain.check_release(V434, bad, self.elan)

    def test_an_unreadable_release_file_is_refused_not_skipped(self) -> None:
        lib = write_release(self.elan, V436, RELEASE_FILES)
        (lib / "Init.ir").chmod(0)
        self.addCleanup((lib / "Init.ir").chmod, 0o644)
        if os.access(lib / "Init.ir", os.R_OK):
            self.skipTest("running as a user that reads mode 0 files")
        with self.assertRaises(toolchain.ToolchainError):
            toolchain.release_listing(lib)


def sha12(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()[:12]


class ParityTests(HostCase):
    """R5's comparison and R6's manifest key, on small fixture trees."""

    def libs(
        self, built: dict[str, bytes], release: dict[str, bytes]
    ) -> tuple[Path, Path]:
        tree_lib = self.tmp / "built" / "lib" / "lean"
        tree_lib.mkdir(parents=True)
        for rel, data in built.items():
            (tree_lib / rel).parent.mkdir(parents=True, exist_ok=True)
            (tree_lib / rel).write_bytes(data)
        return tree_lib, write_release(self.elan, V436, release)

    def compare(
        self,
        built: dict[str, bytes],
        release: dict[str, bytes],
        allow: tuple[str, ...] = (),
    ) -> Any:
        tree_lib, rel_lib = self.libs(built, release)
        return toolchain.parity(V436, tree_lib, rel_lib, allow)

    def lines(self, result: Any) -> list[str]:
        return [line.removeprefix(PARITY) for line in result.problems]

    def test_identical_trees_count_and_refuse_nothing(self) -> None:
        files = {"Init.ir": b"ir", "Init/X.olean": b"x", "libInit.a": b"a"}
        result = self.compare(files, files)
        self.assertEqual(result.problems, [])
        self.assertEqual(
            (result.compared, result.identical, result.allowed), (2, 2, [])
        )

    def test_an_allowed_difference_is_counted_not_refused(self) -> None:
        result = self.compare(
            {"A.olean": b"1", "B.olean": b"same"},
            {"A.olean": b"2", "B.olean": b"same"},
            ("A.olean",),
        )
        self.assertEqual(result.problems, [])
        self.assertEqual((result.compared, result.identical), (2, 1))
        self.assertEqual(result.allowed, ["A.olean"])

    def test_a_difference_names_both_sizes_and_hash_prefixes(self) -> None:
        result = self.compare({"A.olean": b"built!"}, {"A.olean": b"rel"})
        self.assertEqual(
            result.problems,
            [
                (
                    f"audit-toolchain: {V436}: release parity: A.olean differs "
                    f"(6 bytes {sha12(b'built!')} vs release 3 bytes {sha12(b'rel')}); "
                    "if expected, add it to parity_allow in audits/tools.json by PR"
                )
            ],
        )
        self.assertEqual(result.allowed, [])

    def test_a_file_only_in_the_tree(self) -> None:
        result = self.compare({"A.ir": b"1", "B.ir": b"2"}, {"A.ir": b"1"})
        self.assertEqual(self.lines(result), ["B.ir only in tree"])

    def test_a_file_only_in_the_release(self) -> None:
        result = self.compare({"A.ir": b"1"}, {"A.ir": b"1", "B.ir": b"2"})
        self.assertEqual(self.lines(result), ["B.ir only in release"])

    def test_an_allowed_path_that_is_identical_is_refused(self) -> None:
        result = self.compare({"A.olean": b"1"}, {"A.olean": b"1"}, ("A.olean",))
        self.assertEqual(
            self.lines(result),
            ["A.olean is in parity_allow but identical to the release"],
        )

    def test_an_allowed_path_on_one_side_only_is_still_refused(self) -> None:
        result = self.compare({}, {"A.olean": b"1"}, ("A.olean",))
        self.assertEqual(self.lines(result), ["A.olean only in release"])

    def test_an_unknown_file_type_is_refused(self) -> None:
        result = self.compare({"notes.txt": b"x", "A.ir": b"1"}, {"A.ir": b"1"})
        self.assertEqual(self.lines(result), ["notes.txt: unexpected file type"])

    def test_native_libraries_are_excluded_by_name(self) -> None:
        result = self.compare(
            {"libInit.a": b"1", "libleanshared.so": b"2", "A.ir": b"i"},
            {"libInit.a": b"other", "A.ir": b"i"},
        )
        self.assertEqual(result.problems, [])
        self.assertEqual(result.compared, 1)

    def test_a_symlink_is_not_followed_and_is_refused(self) -> None:
        tree_lib, rel_lib = self.libs({"A.olean": b"1"}, {"A.olean": b"1"})
        (tree_lib / "L.olean").symlink_to(tree_lib / "A.olean")
        (tree_lib / "M.so").symlink_to(tree_lib / "A.olean")
        (tree_lib / "D").symlink_to(self.tmp)
        result = toolchain.parity(V436, tree_lib, rel_lib, ())
        self.assertEqual(
            self.lines(result),
            [
                "D: not a regular file",
                "L.olean: not a regular file",
                "M.so: not a regular file",
            ],
        )

    def test_a_fifo_is_refused_as_not_a_regular_file(self) -> None:
        tree_lib, rel_lib = self.libs({"A.olean": b"1"}, {"A.olean": b"1"})
        os.mkfifo(tree_lib / "pipe.olean")
        result = toolchain.parity(V436, tree_lib, rel_lib, ())
        self.assertEqual(self.lines(result), ["pipe.olean: not a regular file"])

    def test_lines_are_in_utf8_byte_order_across_kinds(self) -> None:
        # '.' is 0x2e and '/' is 0x2f, so Init.ir comes before Init/X.olean; a walk that
        # sorts each directory would put the files of Init/ elsewhere
        result = self.compare(
            {
                "Init/X.olean": b"1",
                "Init.ir": b"1",
                "Z.txt": b"z",
                "A.olean": b"1",
            },
            {"Init/X.olean": b"2", "Init.ir": b"2", "A.olean": b"2", "B.sig": b"b"},
        )
        paths = [line.split(" ")[0].rstrip(":") for line in self.lines(result)]
        self.assertEqual(
            paths, ["A.olean", "B.sig", "Init.ir", "Init/X.olean", "Z.txt"]
        )

    def test_a_path_with_two_refusal_lines_counts_once(self) -> None:
        tree_lib, rel_lib = self.libs({"B.ir": b"1"}, {"A.olean": b"1", "B.ir": b"1"})
        (tree_lib / "A.olean").symlink_to(tree_lib / "B.ir")
        result = toolchain.parity(V436, tree_lib, rel_lib, ())
        self.assertEqual(
            self.lines(result),
            ["A.olean: not a regular file", "A.olean only in release"],
        )
        self.assertEqual(
            toolchain.parity_message(V436, result).splitlines()[-1],
            f"{PARITY}1 paths refused",
        )

    def test_an_unreadable_built_file_is_a_toolchain_error_not_a_traceback(
        self,
    ) -> None:
        tree_lib, rel_lib = self.libs({"A.olean": b"1"}, {"A.olean": b"2"})
        (tree_lib / "A.olean").chmod(0)
        self.addCleanup((tree_lib / "A.olean").chmod, 0o644)
        if os.access(tree_lib / "A.olean", os.R_OK):
            self.skipTest("running as a user that reads mode 0 files")
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.parity(V436, tree_lib, rel_lib, ())
        self.assertIn(f"cannot read {tree_lib / 'A.olean'}", str(ctx.exception))

    def test_a_built_entry_that_cannot_be_examined_is_a_toolchain_error(self) -> None:
        tree_lib, rel_lib = self.libs({"A.olean": b"1"}, {"A.olean": b"1"})
        real = Path.lstat

        def failing(path: Path, **kwargs: Any) -> os.stat_result:
            if path.name == "A.olean":
                raise PermissionError(13, "Permission denied")
            return real(path, **kwargs)

        with (
            mock.patch.object(Path, "lstat", failing),
            self.assertRaises(toolchain.ToolchainError) as ctx,
        ):
            toolchain.parity(V436, tree_lib, rel_lib, ())
        self.assertIn(f"cannot read {tree_lib / 'A.olean'}", str(ctx.exception))

    def test_a_release_file_that_vanished_is_a_toolchain_error(self) -> None:
        tree_lib, rel_lib = self.libs({"A.olean": b"1"}, {"B.ir": b"1"})
        listing = [("A.olean", "0" * 64)]
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.parity(V436, tree_lib, rel_lib, (), listing)
        self.assertIn(f"cannot read {rel_lib / 'A.olean'}", str(ctx.exception))

    def test_the_release_size_is_read_without_following_a_symlink(self) -> None:
        tree_lib, rel_lib = self.libs({"A.olean": b"1"}, {"A.olean": b"2"})
        target = self.tmp / "target"
        target.write_bytes(b"x" * 1000)
        (rel_lib / "A.olean").unlink()
        (rel_lib / "A.olean").symlink_to(target)
        result = toolchain.parity(V436, tree_lib, rel_lib, (), [("A.olean", "0" * 64)])
        self.assertIn(f"vs release {len(os.fspath(target))} bytes", result.problems[0])

    def test_the_summary_counts_every_refused_path(self) -> None:
        result = self.compare({"A.ir": b"1", "B.ir": b"1"}, {"A.ir": b"2"})
        self.assertEqual(
            toolchain.parity_message(V436, result).splitlines()[-1],
            f"audit-toolchain: {V436}: release parity: 2 paths refused",
        )
        self.assertEqual(len(toolchain.parity_message(V436, result).splitlines()), 3)


PARITY = "audit-toolchain: leanprover/lean4:v4.36.0: release parity: "


class CompareWithReleaseTests(HostCase):
    def pins(self, files: dict[str, bytes], allow: tuple[str, ...]) -> Any:
        pins = toolchain.load_source_pins(TOOLS, V436)
        return dataclasses.replace(
            pins,
            release_lib_sha256=expected_digest(files),
            parity_allow=allow,
        )

    def built(self, files: dict[str, bytes]) -> Path:
        lib = self.tmp / "built" / "lib" / "lean"
        for rel, data in files.items():
            (lib / rel).parent.mkdir(parents=True, exist_ok=True)
            (lib / rel).write_bytes(data)
        return lib

    def test_a_matching_release_is_compared(self) -> None:
        files = {"A.ir": b"1", "L.olean": b"1"}
        write_release(self.elan, V436, files)
        result = toolchain.compare_with_release(
            V436, self.pins(files, ()), self.built(files), self.elan
        )
        self.assertEqual((result.compared, result.identical), (2, 2))

    def test_release_drift_since_preflight_is_a_mismatch(self) -> None:
        files = {"A.ir": b"1"}
        pins = self.pins(files, ())
        write_release(self.elan, V436, {"A.ir": b"changed"})
        with self.assertRaises(toolchain.ParityMismatch) as ctx:
            toolchain.compare_with_release(V436, pins, self.built(files), self.elan)
        self.assertEqual(
            str(ctx.exception),
            f"audit-toolchain: {V436}: release parity: release lib/lean digest "
            f"{expected_digest({'A.ir': b'changed'})} does not match the pinned "
            f"{pins.release_lib_sha256}",
        )

    def test_a_release_removed_since_preflight_is_a_mismatch(self) -> None:
        files = {"A.ir": b"1"}
        with self.assertRaises(toolchain.ParityMismatch) as ctx:
            toolchain.compare_with_release(
                V436, self.pins(files, ()), self.built(files), self.elan
            )
        self.assertIn("no release toolchain at", str(ctx.exception))

    def test_a_refusal_carries_every_line_and_the_summary(self) -> None:
        files = {"A.ir": b"1", "B.ir": b"2"}
        write_release(self.elan, V436, files)
        with self.assertRaises(toolchain.ParityMismatch) as ctx:
            toolchain.compare_with_release(
                V436, self.pins(files, ()), self.built({"A.ir": b"x"}), self.elan
            )
        self.assertEqual(
            str(ctx.exception).splitlines()[1:],
            [
                f"{PARITY}B.ir only in release",
                f"{PARITY}2 paths refused",
            ],
        )
        self.assertTrue(str(ctx.exception).startswith(f"{PARITY}A.ir differs ("))


class ReleaseParityManifestTests(HostCase):
    def stage2_plan(self, stage: int) -> Any:
        plan = self.plan(V434)
        source = dataclasses.replace(
            plan.source,
            stage=stage,
            release_lib_sha256="0" * 64 if stage == 2 else None,
            parity_allow=("Leanc.ilean", "Leanc.olean") if stage == 2 else None,
        )
        return dataclasses.replace(plan, source=source)

    def tree(self) -> Path:
        tree = self.tmp / "tree"
        for rel, data in {
            "prefix/bin/lean": b"lean",
            "prefix/lib/lean/Init.olean": b"init",
        }.items():
            (tree / rel).parent.mkdir(parents=True, exist_ok=True)
            (tree / rel).write_bytes(data)
        return tree

    def write(self, stage: int, parity: Any = None) -> Path:
        plan = self.stage2_plan(stage)
        tree = self.tree()
        toolchain.write_manifest(
            tree,
            "prefix",
            good_facts(plan),
            plan,
            toolchain.Provenance(EPOCH, None, parity),
        )
        return tree

    def result(self) -> Any:
        return toolchain.ParityResult([], 15534, 15532, ["Leanc.ilean", "Leanc.olean"])

    def test_stage_two_records_the_counts_and_allowed_paths(self) -> None:
        tree = self.write(2, self.result())
        doc = json.loads((tree / "MANIFEST.json").read_text(encoding="utf-8"))
        self.assertEqual(
            doc["release_parity"],
            {
                "compared": 15534,
                "identical": 15532,
                "allowed": ["Leanc.ilean", "Leanc.olean"],
            },
        )

    def test_stage_one_has_no_release_parity_key(self) -> None:
        tree = self.write(1)
        doc = json.loads((tree / "MANIFEST.json").read_text(encoding="utf-8"))
        self.assertNotIn("release_parity", doc)

    def test_stage_two_without_a_comparison_is_refused(self) -> None:
        with self.assertRaises(toolchain.ToolchainError):
            self.write(2, None)

    def test_the_tree_check_accepts_each_stage_with_its_own_shape(self) -> None:
        for stage, parity in ((1, None), (2, self.result())):
            with self.subTest(stage=stage):
                tree = self.write(stage, parity)
                manifest = toolchain.read_manifest(tree)
                self.assertIsNone(
                    toolchain.provenance_problem(
                        manifest, self.stage2_plan(stage).source
                    )
                )
                shutil.rmtree(tree)

    def test_the_tree_check_refuses_a_stage_two_manifest_without_the_key(self) -> None:
        manifest = toolchain.read_manifest(self.write(1))
        problem = toolchain.provenance_problem(manifest, self.stage2_plan(2).source)
        self.assertEqual(problem, "manifest has no release_parity")

    def test_the_tree_check_refuses_a_stage_one_manifest_with_the_key(self) -> None:
        manifest = toolchain.read_manifest(self.write(2, self.result()))
        problem = toolchain.provenance_problem(manifest, self.stage2_plan(1).source)
        self.assertEqual(problem, "manifest has release_parity but the pin is stage 1")

    def test_a_malformed_key_is_refused_at_stage_two(self) -> None:
        for bad in (
            None,
            [],
            {"compared": 1, "identical": 1},
            {"compared": "1", "identical": 1, "allowed": []},
            {"compared": True, "identical": 1, "allowed": []},
            {"compared": 1, "identical": 1, "allowed": [1]},
            {"compared": 1, "identical": 1, "allowed": [], "extra": 1},
        ):
            with self.subTest(bad=bad):
                manifest = _manifest(
                    lean_patch_sha256=None, source_date_epoch=1, release_parity=bad
                )
                self.assertEqual(
                    toolchain.provenance_problem(manifest, self.stage2_plan(2).source),
                    "manifest release_parity is malformed",
                )


class BuiltLibTests(HostCase):
    def test_a_plain_chain_gives_the_lib_path(self) -> None:
        (self.tmp / "t" / "prefix" / "lib" / "lean").mkdir(parents=True)
        self.assertEqual(
            toolchain.built_lib(self.tmp / "t", "prefix"),
            self.tmp / "t" / "prefix" / "lib" / "lean",
        )

    def test_lib_as_a_symlink_is_refused(self) -> None:
        other = self.tmp / "other" / "lean"
        other.mkdir(parents=True)
        (self.tmp / "t" / "prefix").mkdir(parents=True)
        (self.tmp / "t" / "prefix" / "lib").symlink_to(other.parent)
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.built_lib(self.tmp / "t", "prefix")
        self.assertIn("lib is a symbolic link", str(ctx.exception))

    def test_lib_lean_as_a_symlink_is_refused(self) -> None:
        release = self.tmp / "release"
        release.mkdir()
        (self.tmp / "t" / "prefix" / "lib").mkdir(parents=True)
        (self.tmp / "t" / "prefix" / "lib" / "lean").symlink_to(release)
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.built_lib(self.tmp / "t", "prefix")
        self.assertIn("lean is a symbolic link", str(ctx.exception))

    def test_a_missing_lib_lean_is_refused(self) -> None:
        (self.tmp / "t" / "prefix").mkdir(parents=True)
        with self.assertRaises(toolchain.ToolchainError):
            toolchain.built_lib(self.tmp / "t", "prefix")


class ReleaseParityShapeTests(unittest.TestCase):
    def problem(self, value: Any) -> str | None:
        pins = dataclasses.replace(
            _pins(None),
            stage=2,
            release_lib_sha256="0" * 64,
            parity_allow=("A.olean", "B.olean"),
        )
        manifest = _manifest(
            lean_patch_sha256=None, source_date_epoch=1, release_parity=value
        )
        return toolchain.provenance_problem(manifest, pins)

    def good(self, **change: Any) -> dict[str, Any]:
        return {
            "compared": 5,
            "identical": 3,
            "allowed": ["A.olean", "B.olean"],
            **change,
        }

    def test_a_consistent_record_is_clean(self) -> None:
        self.assertIsNone(self.problem(self.good()))
        self.assertIsNone(self.problem({"compared": 0, "identical": 0, "allowed": []}))

    def test_each_inconsistency_is_malformed(self) -> None:
        for name, bad in {
            "identical above compared": self.good(compared=2, identical=3, allowed=[]),
            "unsorted allowed": self.good(allowed=["B.olean", "A.olean"]),
            "duplicate allowed": self.good(
                compared=5, identical=3, allowed=["A.olean", "A.olean"]
            ),
            "compared is not identical plus allowed": self.good(compared=9),
            "allowed not in the pin": self.good(allowed=["A.olean", "C.olean"]),
            "negative": self.good(compared=-1),
            "negative counts that still sum": self.good(
                compared=-1, identical=-1, allowed=[]
            ),
            "bool identical": self.good(identical=True),
        }.items():
            with self.subTest(name):
                self.assertEqual(
                    self.problem(bad), "manifest release_parity is malformed"
                )


if __name__ == "__main__":
    unittest.main()
