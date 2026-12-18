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


def write_tree(tree: Path, files: dict[str, bytes]) -> None:
    """A tree with a MANIFEST.json in the one format verify_tree reads."""
    for rel, data in files.items():
        (tree / rel).parent.mkdir(parents=True, exist_ok=True)
        (tree / rel).write_bytes(data)
    manifest = {
        "root": "prefix",
        "files": {r: hashlib.sha256(d).hexdigest() for r, d in files.items()},
    }
    (tree / "MANIFEST.json").write_text(json.dumps(manifest), encoding="utf-8")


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
    return {"builder": builder, toolchain: entry}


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
        self.tools.write_text(json.dumps(doc), encoding="utf-8")

    def git_calls(self) -> list[str]:
        return self.log.read_text(encoding="utf-8").splitlines()

    def plan(self, tc: str = V434) -> Any:
        self.write_tools(tools_doc(tc))
        self.tags_ok()
        return toolchain.preflight(
            tc, self.tools, self.cache, audit_external.toolchain_git
        )

    def refused(self, tc: str, message: str) -> None:
        with self.assertRaises(toolchain.ToolchainError) as ctx:
            toolchain.preflight(
                tc, self.tools, self.cache, audit_external.toolchain_git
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
        toolchain.preflight(V434, self.tools, self.cache, audit_external.toolchain_git)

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
        write_tree(tree, {"prefix/bin/lean": b"lean", "prefix/lib/x": b"x"})
        plan = self.plan(V436)
        self.assertEqual(plan.v4330_root, tree / "prefix")
        self.assertEqual(
            [c.name for c in plan.clones],
            ["lean4", "cadical", "mimalloc", "nanoda", "leangz", "con-leche"],
        )

    def test_v436_with_changed_v433_tree_refused_with_remedy(self) -> None:
        tree = toolchain.tree_dir(self.cache, V433)
        write_tree(tree, {"prefix/bin/lean": b"lean"})
        (tree / "prefix/bin/lean").write_bytes(b"leaN")
        self.write_tools(tools_doc(V436))
        self.tags_ok()
        self.refused(V436, "prefix/bin/lean: changed")
        self.refused(V436, f"make audit-toolchain TOOLCHAIN={V433}")

    def test_v436_tree_without_bin_refused(self) -> None:
        write_tree(toolchain.tree_dir(self.cache, V433), {"prefix/lib/x": b"x"})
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

    def test_hashing_refuses_a_symlink_and_a_fifo_without_blocking(self) -> None:
        link = self.tree / "link"
        link.symlink_to("prefix/lib/a.so")
        os.mkfifo(self.tree / "fifo")
        for name in ("link", "fifo"):
            with self.subTest(name=name), self.assertRaises(OSError):
                toolchain.hash_regular(self.tree / name)
        self.assertEqual(
            toolchain.hash_regular(self.tree / "prefix/lib/a.so"),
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

    def test_clone_failure_is_a_toolchain_error(self) -> None:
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

    def test_build_argv_is_offline_with_one_writable_mount(self) -> None:
        argv = toolchain.build_argv(self.plan_v434, self.work, None)
        self.assertEqual(argv[:3], ["docker", "run", "--rm"])
        self.assertEqual(argv[argv.index("--network") + 1], "none")
        self.assertIn("CARGO_NET_OFFLINE=true", self.values(argv, "-e"))
        mounts = self.values(argv, "-v")
        self.assertEqual([m for m in mounts if not m.endswith(":ro")], ["/w/rw:/work"])
        self.assertIn("/w/in:/in:ro", mounts)
        driver = SCRIPT.parent / "audit_toolchain_inner.py"
        self.assertIn(f"{driver}:/driver/inner.py:ro", mounts)
        self.assertEqual(argv[argv.index("--user") + 1], f"{os.getuid()}:{os.getgid()}")
        self.assertEqual(
            argv[-4:], ["python3", "/driver/inner.py", "build", "/work/job.json"]
        )
        self.assertEqual(argv[-5], toolchain.image_tag(self.plan_v434.builder))

    def test_environment_in_both_runs(self) -> None:
        for argv in (
            toolchain.build_argv(self.plan_v434, self.work, None),
            toolchain.fetch_argv(self.plan_v434, self.work),
        ):
            env = self.values(argv, "-e")
            for want in (
                "HOME=/work/home",
                "GIT_CONFIG_GLOBAL=/work/gitconfig",
                "GIT_ALLOW_PROTOCOL=file",
                "CARGO_HOME=/work/cargo",
            ):
                with self.subTest(want=want):
                    self.assertIn(want, env)

    def test_fetch_argv_has_network_and_no_offline(self) -> None:
        argv = toolchain.fetch_argv(self.plan_v434, self.work)
        self.assertNotIn("--network", argv)
        self.assertNotIn("CARGO_NET_OFFLINE=true", argv)
        self.assertEqual(
            argv[-4:], ["python3", "/driver/inner.py", "fetch", "/work/job.json"]
        )
        mounts = self.values(argv, "-v")
        self.assertEqual([m for m in mounts if not m.endswith(":ro")], ["/w/rw:/work"])

    def test_v4330_root_is_mounted_read_only_in_the_build(self) -> None:
        argv = toolchain.build_argv(self.plan_v434, self.work, Path("/t/prefix"))
        self.assertIn("/t/prefix:/v4330:ro", self.values(argv, "-v"))
        self.assertFalse(
            any(
                "/v4330" in m
                for m in self.values(
                    toolchain.build_argv(self.plan_v434, self.work, None), "-v"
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
        written = (self.work_dir() / "rw" / "gitconfig").read_text(encoding="utf-8")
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
        toolchain.write_job(plan, self.work_dir(), 7)
        job = json.loads(
            (self.work_dir() / "rw" / "job.json").read_text(encoding="utf-8")
        )
        self.assertEqual(
            job,
            {
                "toolchain": V434,
                "version": "4.34.1",
                "commit": "a" * 40,
                "targets": [],
                "jobs": 7,
                "externals": {"cadical": CADICAL_SHA, "mimalloc": MIMALLOC_SHA},
            },
        )
        self.assertTrue((self.work_dir() / "rw" / "home").is_dir())


if __name__ == "__main__":
    unittest.main()
