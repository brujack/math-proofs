"""Tests of the source-toolchain attestation (R10, R11, R16): the `/src-tc` sandbox binds,
`attest_sources` and the `source_toolchains` record. The trees are fakes under a temp cache
root, `ldd` is a fake behind `run_sandboxed`, and nothing reads the real cache or HOME."""

import copy
import dataclasses
import hashlib
import importlib
import json
import os
import re
import shutil
import signal
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
audit_external = importlib.import_module("audit_external")
audit_toolchain = importlib.import_module("audit_toolchain")
test_audit_external = importlib.import_module("test_audit_external")

AUDIT_JSON = REPO_ROOT / "audits" / "beal-385" / "audit.json"
TOOLS_JSON = REPO_ROOT / "audits" / "tools.json"
V434 = "leanprover/lean4:v4.34.1"
V436 = "leanprover/lean4:v4.36.0"
BINARIES = {
    V434: ("bin/lake", "bin/lean", "bin/leanchecker", "lean4export/lean4export"),
    V436: (
        "bin/lake",
        "bin/lean",
        "bin/leanchecker-paranoid",
        "bin/nanoda_bin",
        "bin/con-leche",
        "bin/con-ron",
    ),
}
GLIBC_LINES = (
    "\tlinux-vdso.so.1 (0x00007ffd)\n"
    "\tlibc.so.6 => /lib/x86_64-linux-gnu/libc.so.6 (0x00007f01)\n"
    "\tlibm.so.6 => /lib/x86_64-linux-gnu/libm.so.6 (0x00007f02)\n"
    "\t/lib64/ld-linux-x86-64.so.2 (0x00007f03)\n"
)
MANIFEST_SHA = "a" * 64
LOADER = "/lib64/ld-linux-x86-64.so.2"
TMPFS = ("/w/pristine/.lake/config", "/w/sol/.lake/config")


def flag_values(argv: list[str], flag: str, width: int = 2) -> list[tuple[str, ...]]:
    return [tuple(argv[i + 1 : i + 1 + width]) for i, a in enumerate(argv) if a == flag]


class SandboxBindTests(unittest.TestCase):
    def sandbox(self, **extra: Any) -> Any:
        kw: dict[str, Any] = {
            "run_dir": Path("/run"),
            "tools_dir": Path("/tools-host"),
            "elan_dir": Path("/elan-host"),
            "scope": False,
        }
        kw.update(extra)
        return audit_external.Sandbox(**kw)

    def test_src_trees_bind_read_only_after_the_tools_bind(self) -> None:
        trees = ((Path("/host/a"), "name-a"), (Path("/host/b"), "name-b"))
        argv = audit_external.bwrap_argv(self.sandbox(src_trees=trees))
        binds = flag_values(argv, "--ro-bind")
        self.assertIn(("/host/a", "/src-tc/name-a"), binds)
        self.assertIn(("/host/b", "/src-tc/name-b"), binds)
        self.assertLess(
            binds.index(("/tools-host", "/tools")),
            binds.index(("/host/a", "/src-tc/name-a")),
        )

    def test_default_binds_no_source_tree_and_keeps_the_elan_bind(self) -> None:
        argv = audit_external.bwrap_argv(self.sandbox())
        self.assertNotIn("/src-tc", " ".join(argv))
        self.assertIn(
            ("/elan-host", "/home/audit/.elan"), flag_values(argv, "--ro-bind")
        )
        self.assertIn(("/home/audit",), flag_values(argv, "--dir", 1))

    def test_tmpfs_trees_follow_the_binds_with_a_bounded_size(self) -> None:
        sb = self.sandbox(
            writable=("a/b",), overlay_tree="a", tmpfs_trees=("sol/.lake/config",)
        )
        argv = audit_external.bwrap_argv(sb)
        at = argv.index("/w/sol/.lake/config")
        self.assertEqual(argv[at - 1], "--tmpfs")
        self.assertEqual(argv[at - 3 : at - 1], ["--size", str(64 * 2**20)])
        self.assertGreater(at, argv.index("--tmp-overlay"))
        self.assertGreater(at, max(i for i, a in enumerate(argv) if a == "--bind"))

    def test_default_has_no_tmpfs_under_w(self) -> None:
        argv = audit_external.bwrap_argv(self.sandbox())
        self.assertFalse([a for a in argv if a.startswith("/w/")])

    def test_bind_elan_false_binds_no_elan_directory_and_no_home(self) -> None:
        sb = self.sandbox(bind_elan=False, src_trees=((Path("/host/a"), "name-a"),))
        argv = audit_external.bwrap_argv(sb)
        # PATH still names .elan/bin, but nothing is bound there, so it resolves to nothing
        binds = [dest for _, dest in flag_values(argv, "--ro-bind")]
        self.assertFalse([d for d in binds if ".elan" in d])
        self.assertNotIn("/home/audit/.elan", argv)
        self.assertNotIn("/elan-host", argv)
        self.assertEqual(flag_values(argv, "--dir", 1), [])


class AttestCase(unittest.TestCase):
    """A temp cache root holding fake v4.34.1 and v4.36.0 trees, a tools.json that pins
    them, and a `run_sandboxed` that answers `ldd` from `self.ldd`."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.cache = self.tmp / "cache"
        self.repo = self.tmp / "repo"
        (self.repo / "audits").mkdir(parents=True)
        # the fixture tools.json is the real one, so it pins the real lean_patch file
        patch_rel = Path("audits/patches/lean4-readdir-sorted.patch")
        (self.repo / patch_rel).parent.mkdir(parents=True)
        shutil.copyfile(REPO_ROOT / patch_rel, self.repo / patch_rel)
        self.patch_sha = hashlib.sha256(
            (REPO_ROOT / patch_rel).read_bytes()
        ).hexdigest()
        (self.tmp / "run").mkdir()
        self.tools: dict[str, Any] = json.loads(TOOLS_JSON.read_text("utf-8"))
        self.digests: dict[str, str] = {}
        for tc in (V434, V436):
            self.build_tree(tc)
        self.write_tools()
        self.ldd: dict[str, str] = {}
        self.ldd_calls: list[tuple[list[str], Any, str]] = []
        self.ldd_labels: list[str] = []
        patcher = mock.patch.object(audit_external, "run_sandboxed", self.fake_ldd)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.ctx = self.make_ctx()

    def make_ctx(self) -> Any:
        return audit_external.Ctx(
            cfg=audit_external.load_config(AUDIT_JSON),
            run_dir=self.tmp / "run",
            cache_root=self.cache,
            tools={},
            closure={},
            results=[],
            jobs=None,
            timeout_scale=1.0,
            repo_root=self.repo,
            elan_dir=self.tmp / "no-elan",
            scope=False,
        )

    def tree(self, tc: str) -> Path:
        return audit_toolchain.tree_dir(self.cache, tc)

    def name(self, tc: str) -> str:
        return audit_toolchain.elan_name(tc)

    def commits(self, tc: str) -> dict[str, str]:
        source = self.tools[tc]["source"]
        found = {"lean": source["commit"]}
        found.update({n: e["commit"] for n, e in source["externals"].items()})
        found["leantar"] = self.tools["builder"]["leantar"]["commit"]
        if tc == V434:
            found["lean4export"] = self.tools[tc]["lean4export"]["commit"]
        else:
            found["con-leche"] = self.tools["builder"]["con-leche"]["commit"]
        return found

    def build_tree(self, tc: str) -> None:
        tree = self.tree(tc)
        files: dict[str, str] = {}
        for rel in ("lib/libleanshared.so", *BINARIES[tc]):
            path = tree / "prefix" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            data = f"{tc} {rel}\n".encode()
            path.write_bytes(data)
            files[f"prefix/{rel}"] = hashlib.sha256(data).hexdigest()
        doc = {
            "root": "prefix",
            "files": files,
            "links": {},
            "commits": self.commits(tc),
            # provenance is the lean_patch pin when the toolchain carries one, else null
            "lean_patch_sha256": (
                self.patch_sha if "lean_patch" in self.tools[tc]["source"] else None
            ),
            "source_date_epoch": 0,
        }
        source = self.tools[tc]["source"]
        if source.get("stage") == 2:
            # a stage-2 tree records its release comparison, as a real build does
            allowed = sorted(source["parity_allow"])
            doc["release_parity"] = {
                "compared": 10 + len(allowed),
                "identical": 10,
                "allowed": allowed,
            }
        (tree / "MANIFEST.json").write_text(json.dumps(doc, indent=1), "utf-8")
        self.digests[tc] = hashlib.sha256(
            (tree / "MANIFEST.json").read_bytes()
        ).hexdigest()
        self.tools[tc]["source"]["manifest_sha256"] = self.digests[tc]

    def write_tools(self) -> None:
        (self.repo / "audits" / "tools.json").write_text(
            json.dumps(self.tools, indent=1), "utf-8"
        )

    def good_ldd(self, binary: str) -> str:
        prefix = binary.split("/bin/")[0].split("/lean4export/")[0]
        return (
            f"\tlibleanshared.so => {prefix}/lib/libleanshared.so (0x1)\n" + GLIBC_LINES
        )

    def fake_ldd(
        self,
        cmd: list[str],
        *,
        cwd_inside: str,
        sandbox: Any,
        timeout: float,
        label: str,
    ) -> Any:
        self.ldd_calls.append((cmd, sandbox, cwd_inside))
        self.ldd_labels.append(label)
        self.assertEqual(cmd[-3:-1], [audit_external.LOADER, "--list"])
        out = self.ldd.get(cmd[-1], self.good_ldd(cmd[-1]))
        return audit_external.Proc(
            rc=0,
            out=out,
            err="",
            peak_rss_kb=None,
            timed_out=False,
            signal=None,
        )

    def remedy(self, tc: str) -> str:
        return f"run make audit-toolchain TOOLCHAIN={tc}"

    def outside(self, tc: str, binary: str, path: str) -> str:
        return (
            f"source toolchain {tc}: {binary} loads {path} from outside the tree; "
            f"{self.remedy(tc)}"
        )


class AttestSourcesTests(AttestCase):
    def test_pass_runs_ldd_under_lake_env_in_each_working_directory(self) -> None:
        self.assertIsNone(audit_external.attest_sources(self.ctx))
        n434, n436 = self.name(V434), self.name(V436)
        expected: list[tuple[list[str], str]] = []
        for cwd in ("/w/pristine", "/w/sol"):
            for rel in BINARIES[V434]:
                lake = f"/src-tc/{n434}/bin/lake"
                cmd = [lake, "-f", "lakefile.toml", "env", LOADER, "--list"]
                expected.append(([*cmd, f"/src-tc/{n434}/{rel}"], cwd))
        for rel in BINARIES[V436]:
            lake = f"/src-tc/{n436}/bin/lake"
            cmd = [lake, "env", LOADER, "--list", f"/src-tc/{n436}/{rel}"]
            expected.append((cmd, "/w/cmp-source"))
        got = [(c[0], c[2]) for c in self.ldd_calls]
        self.assertEqual(sorted(got), sorted(expected))
        self.assertTrue((self.tmp / "run" / "cmp-source").is_dir())
        for _, sandbox, _ in self.ldd_calls:
            self.assertFalse(sandbox.bind_elan)
            self.assertEqual({name for _, name in sandbox.src_trees}, {n434, n436})
            for host, name in sandbox.src_trees:
                self.assertEqual(
                    host, self.tree(V434 if name == n434 else V436) / "prefix"
                )

    def test_each_ldd_sandbox_has_the_shape_of_the_check_that_runs_there(self) -> None:
        audit_external.attest_sources(self.ctx)
        for kind in ("challenge", "solution"):
            self.assertTrue((self.tmp / "run" / "exports" / "source" / kind).is_dir())
        shapes: dict[str, set[tuple[Any, ...]]] = {}
        for _, sandbox, cwd in self.ldd_calls:
            argv = audit_external.bwrap_argv(sandbox)
            # PATH still names .elan/bin, but no bind or directory may be an elan path
            dests = [
                d
                for flag in ("--ro-bind", "--bind")
                for _, d in flag_values(argv, flag)
            ]
            self.assertFalse([d for d in dests if ".elan" in d])
            self.assertEqual(flag_values(argv, "--dir", 1), [])
            self.assertFalse([d for d in dests if d.endswith(".lake/config")])
            # the tmpfs mounts come after every bind and overlay, so they win
            if sandbox.writable or sandbox.overlay_tree:
                binds = ("--bind", "--tmp-overlay")
                last_bind = max(i for i, a in enumerate(argv) if a in binds)
                tmpfs_at = argv.index("/w/sol/.lake/config")
                self.assertGreater(tmpfs_at, last_bind)
            shapes.setdefault(cwd, set()).add(
                (
                    sandbox.writable,
                    sandbox.overlay_tree,
                    sandbox.tunables,
                    tuple(flag_values(argv, "--bind")),
                    tuple(flag_values(argv, "--tmp-overlay", 1)),
                    tuple(
                        t[0]
                        for t in flag_values(argv, "--tmpfs", 1)
                        if t[0] != "/tmp" and t[0] not in ("/run", "/var")
                    ),
                )
            )
        run = str(self.tmp / "run")
        self.assertEqual(
            shapes["/w/pristine"],
            {
                (
                    ("exports/source/challenge",),
                    "pristine",
                    True,
                    (
                        (
                            f"{run}/exports/source/challenge",
                            "/w/exports/source/challenge",
                        ),
                    ),
                    (("/w/pristine/.lake/packages",),),
                    TMPFS,
                )
            },
        )
        self.assertEqual(
            shapes["/w/sol"],
            {
                (
                    ("exports/source/solution",),
                    "sol",
                    True,
                    (
                        (
                            f"{run}/exports/source/solution",
                            "/w/exports/source/solution",
                        ),
                    ),
                    (("/w/sol/.lake/packages",),),
                    TMPFS,
                )
            },
        )
        self.assertEqual(shapes["/w/cmp-source"], {((), None, False, (), (), TMPFS)})

    def test_source_sandbox_before_attestation_is_refused(self) -> None:
        with self.assertRaises(audit_external.SetupError):
            audit_external.source_sandbox(self.ctx, ())

    def test_a_nameless_first_line_is_the_program_itself(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/leanchecker"
        self.ldd[binary] = "\t (0x00007e04ceafa000)\n" + self.good_ldd(binary)
        self.assertIsNone(audit_external.attest_sources(self.ctx))

    def test_a_nameless_line_elsewhere_or_misshapen_is_refused(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/leanchecker"
        good = self.good_ldd(binary)
        program = "\t (0x00007e04ceafa000)\n"
        cases = {
            "last": good + program,
            "second": "".join(
                [good.splitlines(True)[0], program, *good.splitlines(True)[1:]]
            ),
            "twice": program + program + good,
            "no address": "\t ()\n" + good,
            "not hex": "\t (0xzz)\n" + good,
            "no prefix": "\t (7e04ceafa000)\n" + good,
            "trailing text": "\t (0x7e04) x\n" + good,
            "arrow": "\t => (0x7e04)\n" + good,
        }
        for case, out in cases.items():
            with self.subTest(case=case):
                self.ldd[binary] = out
                reason = audit_external.attest_sources(self.make_ctx())
                self.assertIn(f"{binary}: unparsed ldd line", reason or "")

    def test_the_line_after_the_program_is_still_checked(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/leanchecker"
        self.ldd[binary] = (
            "\t (0x7e04)\n\tlibevil.so => /w/sol/libevil.so (0x1)\n" + GLIBC_LINES
        )
        reason = audit_external.attest_sources(self.ctx)
        self.assertIn("loads /w/sol/libevil.so from outside the tree", reason or "")

    def test_a_trace_of_the_program_alone_is_refused(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/leanchecker"
        self.ldd[binary] = "\t (0x7e04)\n"
        reason = audit_external.attest_sources(self.ctx)
        self.assertIn("names no ld-linux-x86-64.so.2 interpreter", reason or "")

    def test_every_ldd_label_is_a_systemd_unit_label(self) -> None:
        self.assertIsNone(audit_external.attest_sources(self.ctx))
        self.assertEqual(len(self.ldd_labels), len(self.ldd_calls))
        self.assertTrue(self.ldd_labels)
        for label in self.ldd_labels:
            self.assertIsNotNone(audit_external.UNIT_LABEL.fullmatch(label), label)
        self.assertEqual(len(set(self.ldd_labels)), len(self.ldd_labels))

    def test_an_error_while_attesting_is_the_reason_and_is_cached(self) -> None:
        errors = (
            audit_external.MeasurementError("systemd-run scope failed: x"),
            OSError("disk full"),
            audit_external.SetupError("not attested"),
            audit_external.ToolError("no ldd"),
        )
        for exc in errors:
            with self.subTest(exc=type(exc).__name__):
                ctx = self.make_ctx()
                with mock.patch.object(
                    audit_external, "_attest_all", side_effect=exc
                ) as attest:
                    reason = audit_external.attest_sources(ctx)
                    self.assertEqual(audit_external.attest_sources(ctx), reason)
                self.assertEqual(attest.call_count, 1)
                self.assertIn(f"{type(exc).__name__}: {exc}", reason or "")

    def test_a_programming_error_while_attesting_is_not_a_reason(self) -> None:
        with (
            mock.patch.object(
                audit_external, "_attest_all", side_effect=ValueError("bug")
            ),
            self.assertRaises(ValueError),
        ):
            audit_external.attest_sources(self.make_ctx())

    def test_manifest_digests_are_recorded(self) -> None:
        audit_external.attest_sources(self.ctx)
        self.assertEqual(self.ctx.source_manifests, self.digests)

    def test_a_failed_attestation_records_no_manifest(self) -> None:
        (self.tree(V436) / "prefix/bin/extra").write_bytes(b"x")
        self.assertIsNotNone(audit_external.attest_sources(self.ctx))
        self.assertEqual(self.ctx.source_manifests, {})
        self.ldd[f"/src-tc/{self.name(V434)}/bin/lake"] = ""
        self.ctx = self.make_ctx()
        (self.tree(V436) / "prefix/bin/extra").unlink()
        self.assertIsNotNone(audit_external.attest_sources(self.ctx))
        self.assertEqual(self.ctx.source_manifests, {})

    def test_result_is_cached_and_ldd_runs_once(self) -> None:
        audit_external.attest_sources(self.ctx)
        count = len(self.ldd_calls)
        self.assertEqual(count, 14)
        self.assertIsNone(audit_external.attest_sources(self.ctx))
        self.assertEqual(len(self.ldd_calls), count)
        self.assertIsNone(self.ctx.source_attestation)

    def test_a_failure_is_cached_too(self) -> None:
        (self.tree(V434) / "prefix/bin/lake").write_bytes(b"x")
        first = audit_external.attest_sources(self.ctx)
        self.assertEqual(audit_external.attest_sources(self.ctx), first)
        self.assertEqual(self.ctx.source_attestation, first)

    def test_missing_tree_names_the_toolchain_and_the_remedy(self) -> None:
        import shutil

        shutil.rmtree(self.tree(V436))
        reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertTrue(reason.startswith(f"source toolchain {V436}: "))
        self.assertTrue(reason.endswith(f"; {self.remedy(V436)}"))
        self.assertEqual(self.ldd_calls, [])

    def test_a_changed_byte_is_the_differs_reason(self) -> None:
        (self.tree(V434) / "prefix/bin/leanchecker").write_bytes(b"changed\n")
        reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertTrue(reason.startswith(f"source toolchain {V434}: "))
        self.assertIn("prefix/bin/leanchecker", reason)
        self.assertTrue(reason.endswith(f"; {self.remedy(V434)}"))

    def test_an_extra_file_is_the_differs_reason(self) -> None:
        (self.tree(V436) / "prefix/bin/extra").write_bytes(b"x")
        reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertIn("prefix/bin/extra", reason)
        self.assertTrue(reason.endswith(f"; {self.remedy(V436)}"))

    def test_a_commit_differing_from_tools_json_is_refused(self) -> None:
        self.tools[V434]["source"]["commit"] = "1" * 40
        self.write_tools()
        reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertTrue(reason.startswith(f"source toolchain {V434}: "))
        self.assertIn("commits", reason)
        self.assertIn("lean", reason)
        self.assertTrue(reason.endswith(f"; {self.remedy(V434)}"))

    def test_a_tools_json_missing_the_commit_is_a_reason_not_a_crash(self) -> None:
        del self.tools[V436]["source"]["commit"]
        self.write_tools()
        reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertTrue(reason.startswith(f"source toolchain {V436}: tools.json: "))
        self.assertIn("source.commit is missing", reason)
        self.assertTrue(reason.endswith(f"; {self.remedy(V436)}"))
        self.assertEqual(self.ldd_calls, [])

    def test_an_unpinned_manifest_is_not_pinned(self) -> None:
        del self.tools[V436]["source"]["manifest_sha256"]
        self.write_tools()
        self.assertEqual(
            audit_external.attest_sources(self.ctx),
            f"source toolchain {V436}: manifest not pinned",
        )
        self.assertEqual(self.ldd_calls, [])

    def test_a_mismatching_pin_is_the_differs_reason(self) -> None:
        self.tools[V434]["source"]["manifest_sha256"] = MANIFEST_SHA
        self.write_tools()
        reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertTrue(reason.startswith(f"source toolchain {V434}: "))
        self.assertIn(self.digests[V434], reason)
        self.assertIn(MANIFEST_SHA, reason)
        self.assertTrue(reason.endswith(f"; {self.remedy(V434)}"))

    def test_a_library_outside_the_tree_is_refused(self) -> None:
        binary = f"/src-tc/{self.name(V436)}/bin/con-ron"
        self.ldd[binary] = (
            "\tlibgmp.so.10 => /usr/lib/x86_64-linux-gnu/libgmp.so.10 (0x1)\n"
            + GLIBC_LINES
        )
        self.assertEqual(
            audit_external.attest_sources(self.ctx),
            self.outside(V436, binary, "/usr/lib/x86_64-linux-gnu/libgmp.so.10"),
        )

    def test_a_path_that_climbs_out_of_the_tree_is_outside(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lake"
        sneaky = f"/src-tc/{self.name(V434)}/../elsewhere/libx.so"
        self.ldd[binary] = f"\tlibx.so => {sneaky} (0x1)\n" + GLIBC_LINES
        reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertEqual(reason, self.outside(V434, binary, sneaky))

    def test_a_not_found_library_is_refused(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lean"
        self.ldd[binary] = "\tlibgone.so.1 => not found\n" + GLIBC_LINES
        reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertTrue(reason.startswith(f"source toolchain {V434}: "))
        self.assertIn(binary, reason)
        self.assertIn("libgone.so.1", reason)
        self.assertIn("not found", reason)
        self.assertTrue(reason.endswith(f"; {self.remedy(V434)}"))

    def test_glibc_libraries_resolving_in_the_workspace_are_refused(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lean"
        planted = "/w/sol/.lake/build/lib/libc.so.6"
        self.ldd[binary] = f"\tlibc.so.6 => {planted} (0x1)\n" + GLIBC_LINES
        self.assertEqual(
            audit_external.attest_sources(self.ctx),
            self.outside(V434, binary, planted),
        )

    def test_glibc_libraries_from_the_host_directories_pass(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lake"
        self.ldd[binary] = (
            f"\tlibleanshared.so => /src-tc/{self.name(V434)}/lib/libleanshared.so (0x1)\n"
            "\tlibdl.so.2 => /usr/lib/x86_64-linux-gnu/libdl.so.2 (0x2)\n"
            "\tlibpthread.so.0 => /lib/x86_64-linux-gnu/libpthread.so.0 (0x3)\n"
            "\tlibrt.so.1 => /lib64/librt.so.1 (0x4)\n" + GLIBC_LINES
        )
        self.assertIsNone(audit_external.attest_sources(self.ctx))

    def test_a_sibling_prefix_is_outside_the_tree(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lake"
        evil = f"/src-tc/{self.name(V434)}-evil/lib/libx.so"
        self.ldd[binary] = f"\tlibx.so => {evil} (0x1)\n" + GLIBC_LINES
        self.assertEqual(
            audit_external.attest_sources(self.ctx),
            self.outside(V434, binary, evil),
        )

    def refused(self, binary: str, out: str, rc_text: str) -> None:
        self.ldd[binary] = out
        reason = audit_external.attest_sources(self.ctx)
        assert reason is not None, rc_text
        self.assertIn(binary, reason, rc_text)
        self.assertTrue(reason.startswith("source toolchain "), rc_text)

    def test_empty_output_is_refused(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lake"
        self.refused(binary, "", "empty")

    def test_output_without_the_interpreter_is_refused(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lake"
        out = f"\tlibleanshared.so => /src-tc/{self.name(V434)}/lib/libleanshared.so (0x1)\n"
        self.refused(binary, out, "no interpreter")

    def test_a_line_with_no_path_is_refused(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lake"
        self.refused(binary, "\tlibx.so =>\n" + GLIBC_LINES, "no path")

    def test_a_line_starting_with_the_arrow_is_refused_not_raised(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lake"
        self.refused(binary, "\t=> /lib64/libx.so (0x1)\n" + GLIBC_LINES, "arrow")
        reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertIn("unparsed ldd line", reason)

    def test_a_glibc_soname_must_resolve_to_a_glibc_file(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lake"
        other = "/usr/lib/x86_64-linux-gnu/libstdc++.so.6"
        self.ldd[binary] = f"\tlibc.so.6 => {other} (0x1)\n" + GLIBC_LINES
        self.assertEqual(
            audit_external.attest_sources(self.ctx),
            self.outside(V434, binary, other),
        )

    def test_a_foreign_library_resolving_to_a_glibc_file_is_refused(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lake"
        path = "/lib/x86_64-linux-gnu/libc.so.6"
        self.ldd[binary] = f"\tlibgmp.so.10 => {path} (0x0)\n" + GLIBC_LINES
        self.assertEqual(
            audit_external.attest_sources(self.ctx),
            self.outside(V434, binary, path),
        )

    def test_a_nonzero_exit_with_valid_output_is_refused(self) -> None:
        def failing(cmd: list[str], **_kw: Any) -> Any:
            return audit_external.Proc(
                rc=3,
                out=self.good_ldd(cmd[-1]),
                err="",
                peak_rss_kb=None,
                timed_out=False,
                signal=None,
            )

        with mock.patch.object(audit_external, "run_sandboxed", failing):
            reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertIn("exit 3", reason)
        self.assertTrue(reason.startswith(f"source toolchain {V434}: "))

    def test_an_unparsed_line_is_refused(self) -> None:
        binary = f"/src-tc/{self.name(V434)}/bin/lake"
        self.refused(binary, "\tstatically linked\n" + GLIBC_LINES, "unparsed")
        reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertIn("unparsed ldd line", reason)
        self.assertIn("statically linked", reason)

    def test_an_ldd_that_did_not_run_is_an_error_reason(self) -> None:
        cases = {
            "ran out of resources: timed out": {"timed_out": True},
            "ran out of resources: out of memory": {"oom_killed": True},
            "the sandbox did not start": {"started": False},
            "the command could not run (exit 127)": {"rc": 127},
        }
        for expected, overrides in cases.items():
            with self.subTest(expected):
                self.ctx = self.make_ctx()  # attest_sources caches its verdict

                def broken(
                    cmd: list[str], over: dict[str, Any] = overrides, **_kw: Any
                ) -> Any:
                    fields: dict[str, Any] = {
                        "rc": 0,
                        "out": self.good_ldd(cmd[-1]),
                        "err": "",
                        "peak_rss_kb": None,
                        "timed_out": False,
                        "signal": None,
                    }
                    fields.update(over)
                    return audit_external.Proc(**fields)

                with mock.patch.object(audit_external, "run_sandboxed", broken):
                    reason = audit_external.attest_sources(self.ctx)
                assert reason is not None
                self.assertTrue(reason.startswith(f"source toolchain {V434}: "))
                self.assertIn(expected, reason)
                self.assertNotIn("exit 0", reason)
                self.assertTrue(reason.endswith(f"; {self.remedy(V434)}"))

    def test_an_ldd_exiting_one_is_the_plain_exit_reason(self) -> None:
        def broken(cmd: list[str], **_kw: Any) -> Any:
            return audit_external.Proc(
                rc=1, out="", err="boom", peak_rss_kb=None, timed_out=False, signal=None
            )

        with mock.patch.object(audit_external, "run_sandboxed", broken):
            reason = audit_external.attest_sources(self.ctx)
        assert reason is not None
        self.assertTrue(reason.startswith(f"source toolchain {V434}: "))
        self.assertIn("ldd", reason)
        self.assertTrue(reason.endswith(f"; {self.remedy(V434)}"))


class PinsAndRecordTests(unittest.TestCase):
    def test_tools_json_pins_both_manifests(self) -> None:
        tools = TOOLS_JSON
        pins = {
            tc: audit_toolchain.load_source_pins(tools, tc).manifest_sha256
            for tc in (V434, V436)
        }
        self.assertEqual(
            pins,
            {
                V434: "31e0ef22c703024e101247a1d4a2d7a533c246eb29bf34a84ed558a6e0baac62",
                V436: "ecec6cbc274ac6bcfcef8f537cccfc6135c65905a157e3c92877dad9a2f8c339",
            },
        )

    def test_v433_stays_unpinned(self) -> None:
        pins = audit_toolchain.load_source_pins(TOOLS_JSON, audit_toolchain.V433)
        self.assertIsNone(pins.manifest_sha256)

    def test_results_json_records_source_toolchains(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            tmp = Path(raw)
            ctx = audit_external.Ctx(
                cfg=audit_external.load_config(AUDIT_JSON),
                run_dir=tmp,
                cache_root=tmp / "cache",
                tools={},
                closure={},
                results=[],
                jobs=None,
                timeout_scale=1.0,
            )
            audit_external.write_results(ctx, "running")
            self.assertEqual(
                json.loads((tmp / "results.json").read_text("utf-8"))[
                    "source_toolchains"
                ],
                {},
            )
            ctx.source_manifests = {V434: MANIFEST_SHA}
            audit_external.write_results(ctx, "running")
            doc = json.loads((tmp / "results.json").read_text("utf-8"))
            self.assertEqual(doc["source_toolchains"], {V434: MANIFEST_SHA})

    def test_the_glibc_set_matches_the_inner_builder(self) -> None:
        import importlib.util

        path = REPO_ROOT / "scripts" / "audit_toolchain_inner.py"
        spec = importlib.util.spec_from_file_location("inner_glibc", path)
        assert spec is not None and spec.loader is not None
        inner = importlib.util.module_from_spec(spec)
        sys.modules["inner_glibc"] = inner
        self.addCleanup(sys.modules.pop, "inner_glibc", None)
        spec.loader.exec_module(inner)
        self.assertEqual(inner.GLIBC, audit_toolchain.GLIBC)
        self.assertIs(audit_external.audit_toolchain.GLIBC, audit_toolchain.GLIBC)

    def test_manifest_commits_are_read(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            tree = Path(raw)
            doc = {"root": "prefix", "files": {}, "commits": {"lean": "1" * 40}}
            (tree / "MANIFEST.json").write_text(json.dumps(copy.deepcopy(doc)), "utf-8")
            manifest = audit_toolchain.read_manifest(tree)
            self.assertEqual(manifest.commits, {"lean": "1" * 40})


class SourceRoleTests(AttestCase):
    """Source toolchains are the audited and comparator toolchains, attested by role."""

    def cfg_for(self, toolchain: str) -> Any:
        return dataclasses.replace(self.ctx.cfg, toolchain=toolchain)

    def test_source_toolchains_are_audited_then_comparator_deduplicated(self) -> None:
        self.assertEqual(audit_external.COMPARATOR_SOURCE, V436)
        self.assertEqual(
            audit_external.source_toolchains(self.cfg_for(V434)), (V434, V436)
        )
        self.assertEqual(audit_external.source_toolchains(self.cfg_for(V436)), (V436,))

    def test_source_toolchains_refuse_a_config_without_a_toolchain(self) -> None:
        cfg = dataclasses.replace(self.ctx.cfg, toolchain=None)
        with self.assertRaises(audit_external.SetupError):
            audit_external.source_toolchains(cfg)

    def test_ldd_runs_of_a_v4_34_1_config_are_unchanged(self) -> None:
        n434, n436 = self.name(V434), self.name(V436)
        expected: list[tuple[str, str, list[str], str]] = []
        for cwd in ("/w/pristine", "/w/sol"):
            for rel in BINARIES[V434]:
                binary = f"/src-tc/{n434}/{rel}"
                lake = f"/src-tc/{n434}/bin/lake"
                cmd = [lake, "-f", "lakefile.toml", "env", LOADER, "--list", binary]
                expected.append((V434, binary, cmd, cwd))
        for rel in BINARIES[V436]:
            binary = f"/src-tc/{n436}/{rel}"
            cmd = [f"/src-tc/{n436}/bin/lake", "env", LOADER, "--list", binary]
            expected.append((V436, binary, cmd, "/w/cmp-source"))
        self.assertEqual(audit_external._ldd_runs(self.ctx), expected)

    def test_ldd_runs_of_a_v4_36_0_config_trace_one_tree_in_both_shapes(self) -> None:
        self.ctx.cfg = self.cfg_for(V436)
        n436 = self.name(V436)
        lake = f"/src-tc/{n436}/bin/lake"
        audited = ("bin/lake", "bin/lean", "bin/leanchecker", "bin/leanexport")
        expected: list[tuple[str, str, list[str], str]] = []
        for cwd in ("/w/pristine", "/w/sol"):
            for rel in audited:
                binary = f"/src-tc/{n436}/{rel}"
                cmd = [lake, "-f", "lakefile.toml", "env", LOADER, "--list", binary]
                expected.append((V436, binary, cmd, cwd))
        for rel in BINARIES[V436]:
            binary = f"/src-tc/{n436}/{rel}"
            cmd = [lake, "env", LOADER, "--list", binary]
            expected.append((V436, binary, cmd, "/w/cmp-source"))
        self.assertEqual(audit_external._ldd_runs(self.ctx), expected)

    def test_audited_role_binaries_follow_the_core_exporter(self) -> None:
        self.assertEqual(audit_external.audited_role_binaries(V434), BINARIES[V434][:4])
        self.assertEqual(
            audit_external.audited_role_binaries(V436),
            ("bin/lake", "bin/lean", "bin/leanchecker", "bin/leanexport"),
        )
        self.assertEqual(audit_external.COMPARATOR_ROLE_BINARIES, BINARIES[V436])

    def test_source_set_is_the_one_dedup_rule(self) -> None:
        self.assertEqual(audit_external._source_set(V434), (V434, V436))
        self.assertEqual(audit_external._source_set(V436), (V436,))

    def attested(self, toolchain: str) -> None:
        self.ctx.cfg = self.cfg_for(toolchain)
        self.assertIsNone(audit_external.attest_sources(self.ctx))

    def test_role_binary_resolves_a_binary_of_the_trees_roles(self) -> None:
        self.attested(V434)
        n434, n436 = self.name(V434), self.name(V436)
        got = audit_external._role_binary
        self.assertEqual(
            got(self.ctx, V434, "bin/leanchecker"), f"/src-tc/{n434}/bin/leanchecker"
        )
        self.assertEqual(
            got(self.ctx, V434, "lean4export/lean4export"),
            f"/src-tc/{n434}/lean4export/lean4export",
        )
        self.assertEqual(
            got(self.ctx, V436, "bin/con-ron"), f"/src-tc/{n436}/bin/con-ron"
        )

    def test_role_binary_refuses_a_binary_outside_the_trees_roles(self) -> None:
        self.attested(V434)
        for toolchain, rel in (
            (V434, "bin/leanchecker-paranoid"),
            (V434, "bin/leanexport"),
            (V436, "bin/leanchecker"),
            (V436, "lean4export/lean4export"),
        ):
            with self.assertRaisesRegex(
                audit_external.ToolError, f"{toolchain}.*{rel}"
            ):
                audit_external._role_binary(self.ctx, toolchain, rel)

    def test_role_binary_refuses_the_old_exporter_in_a_v4_36_0_audit(self) -> None:
        self.attested(V436)
        with self.assertRaisesRegex(
            audit_external.ToolError, "lean4export/lean4export"
        ):
            audit_external._role_binary(self.ctx, V436, "lean4export/lean4export")

    def test_role_binary_refuses_a_toolchain_outside_the_source_set(self) -> None:
        self.attested(V436)
        with self.assertRaisesRegex(audit_external.ToolError, V434):
            audit_external._role_binary(self.ctx, V434, "bin/lake")

    def test_a_v4_36_0_audit_attests_one_tree(self) -> None:
        self.ctx.cfg = self.cfg_for(V436)
        self.assertIsNone(audit_external.attest_sources(self.ctx))
        self.assertEqual(set(self.ctx.source_roots), {V436})
        self.assertEqual(self.ctx.source_manifests, {V436: self.digests[V436]})
        names = {name for _, sb, _ in self.ldd_calls for _, name in sb.src_trees}
        self.assertEqual(names, {self.name(V436)})
        self.assertEqual(
            audit_external._attested_root(self.ctx), f"/src-tc/{self.name(V436)}"
        )


class SourceCheckCase(AttestCase):
    """C15 and C16 over fake source trees: `run_sandboxed` answers the attestation's `ldd` and
    records every other call, so these tests pin argv, sandbox shape and the rules. The real
    execution under bwrap is `RealBwrapSourceChecksTests`."""

    def setUp(self) -> None:
        super().setUp()
        self.run_path = self.tmp / "run"
        for sub in ("pristine", "sol", "exports/challenge", "exports/solution"):
            (self.run_path / sub).mkdir(parents=True)
        self.targets = {
            c.name: (f"{c.name}.t1", f"{c.name}.t2") for c in self.ctx.cfg.comparators
        }
        self.ctx.targets = self.targets
        self.calls: list[tuple[list[str], Any, str]] = []
        self.labels: list[str] = []
        self.lc_out = "replaying {module} with --fresh\n"
        self.lc_rc = 0
        self.skip_write = False
        self.flip_one_byte = False
        gate = mock.patch.object(audit_external, "_manifest_gate")
        self.gate = gate.start()
        self.addCleanup(gate.stop)

    def release_bytes(self, kind: str, name: str) -> bytes:
        return f"{kind} {name} export\n".encode()

    def write_release(self) -> None:
        """The release exports and the digests C3 and C11 recorded for them."""
        lines = []
        for cmp in self.ctx.cfg.comparators:
            for kind in ("challenge", "solution"):
                rel = f"exports/{kind}/{cmp.name}.ndjson"
                data = self.release_bytes(kind, cmp.name)
                (self.run_path / rel).write_bytes(data)
                lines.append(f"{hashlib.sha256(data).hexdigest()}  {rel}\n")
        (self.run_path / "exports.sha256").write_text("".join(lines), "utf-8")

    def fake_ldd(
        self,
        cmd: list[str],
        *,
        cwd_inside: str,
        sandbox: Any,
        timeout: float,
        label: str,
    ) -> Any:
        if audit_external.LOADER in cmd:
            return super().fake_ldd(
                cmd,
                cwd_inside=cwd_inside,
                sandbox=sandbox,
                timeout=timeout,
                label=label,
            )
        self.calls.append((cmd, sandbox, cwd_inside))
        self.labels.append(label)
        rc, out = 0, ""
        if cmd[0] == "/bin/sh":
            self.write_export(cmd[4])
        else:
            rc, out = self.lc_rc, self.lc_out.format(module=cmd[-1])
        return audit_external.Proc(
            rc=rc, out=out, err="", peak_rss_kb=None, timed_out=False, signal=None
        )

    def write_export(self, out: str) -> None:
        if self.skip_write:
            return
        kind, name = Path(out).parent.name, Path(out).stem
        data = self.release_bytes(kind, name)
        if self.flip_one_byte:
            data = b"X" + data[1:]
        (self.run_path / out.removeprefix("/w/")).write_bytes(data)

    def assert_no_release_binary_reachable(self) -> None:
        """No argv names an `.elan` path and no bind exposes the elan directory (PATH still
        lists `.elan/bin`, but nothing is mounted there)."""
        self.assertTrue(self.calls)
        for cmd, sandbox, _ in self.calls:
            argv = audit_external.bwrap_argv(sandbox)
            dests = [
                d for f in ("--ro-bind", "--bind") for _, d in flag_values(argv, f)
            ]
            self.assertFalse([a for a in cmd if ".elan" in a])
            self.assertFalse([d for d in dests if ".elan" in d])
            self.assertNotIn(str(self.ctx.elan_dir), argv)

    def with_comparator(self, **changes: Any) -> None:
        """Replace the first comparator's fields in the run's config."""
        first, *rest = self.ctx.cfg.comparators
        cmps = (dataclasses.replace(first, **changes), *rest)
        self.ctx.cfg = dataclasses.replace(self.ctx.cfg, comparators=cmps)

    def with_toolchain(self, toolchain: str) -> None:
        self.ctx.cfg = dataclasses.replace(self.ctx.cfg, toolchain=toolchain)


class C15Tests(SourceCheckCase):
    def run_c15(self) -> Any:
        return audit_external.check_c15(self.ctx)

    def test_runs_the_source_leanchecker_per_solution_module(self) -> None:
        result = self.run_c15()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(result.counts, {"modules": 2})
        root = f"/src-tc/{self.name(V434)}"
        modules = [c.solution_module for c in self.ctx.cfg.comparators]
        self.assertEqual(
            [c for c, _, _ in self.calls],
            [
                [
                    f"{root}/bin/lake",
                    "-f",
                    "lakefile.toml",
                    "env",
                    f"{root}/bin/leanchecker",
                    "-v",
                    "--fresh",
                    m,
                ]
                for m in modules
            ],
        )

    def test_sandbox_is_the_sol_shape_with_nothing_writable(self) -> None:
        self.run_c15()
        for _, sandbox, cwd in self.calls:
            self.assertEqual(cwd, "/w/sol")
            self.assertEqual(sandbox.writable, ())
            self.assertEqual(sandbox.overlay_tree, "sol")
            self.assertTrue(sandbox.tunables)
            self.assertFalse(sandbox.bind_elan)
            self.assertEqual(sandbox.tmpfs_trees, audit_external.SOURCE_CONFIG_TMPFS)
            self.assertEqual(len(sandbox.src_trees), 2)

    def test_a_missing_line_fails(self) -> None:
        self.lc_out = "nothing\n"
        result = self.run_c15()
        self.assertEqual(result.status, "fail")
        self.assertIn("replaying", result.reason)

    def test_extra_text_on_the_line_fails(self) -> None:
        self.lc_out = "replaying {module} with --fresh now\n"
        self.assertEqual(self.run_c15().status, "fail")

    def test_nonzero_exit_fails_even_with_the_line(self) -> None:
        self.lc_rc = 1
        self.assertEqual(self.run_c15().status, "fail")

    def test_an_unrunnable_command_is_an_error(self) -> None:
        self.lc_rc = 127
        self.assertEqual(self.run_c15().status, "error")

    def test_an_attestation_reason_is_an_error_and_nothing_runs(self) -> None:
        (self.tree(V434) / "prefix" / "bin" / "lake").write_bytes(b"changed\n")
        self.gate.side_effect = audit_external.SetupError("m")
        result = self.run_c15()
        self.assertEqual(result.status, "error")
        self.gate.assert_not_called()
        self.assertIn(self.remedy(V434), result.reason)
        self.assertEqual(self.calls, [])

    def test_the_manifest_gate_runs_before_any_tool(self) -> None:
        self.gate.side_effect = audit_external.SetupError("m")
        result = self.run_c15()
        self.assertEqual((result.status, self.calls), ("fail", []))

    def test_a_comparator_without_a_solution_module_fails_and_runs_nothing(
        self,
    ) -> None:
        self.with_comparator(solution_module=None)
        result = self.run_c15()
        self.assertEqual(result.status, "fail")
        self.assertIn("a comparator has no solution_module", result.reason)
        self.assertEqual(self.calls, [])

    def with_modules(self, *modules: str | None) -> None:
        first = self.ctx.cfg.comparators[0]
        cmps = tuple(
            dataclasses.replace(first, name=f"c{i}", solution_module=m)
            for i, m in enumerate(modules)
        )
        self.ctx.cfg = dataclasses.replace(self.ctx.cfg, comparators=cmps)

    def test_three_comparators_on_one_module_start_one_checker(self) -> None:
        self.with_modules("P.A", "P.A", "P.A")
        result = self.run_c15()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(result.counts, {"modules": 1})
        self.assertEqual([c[-1] for c, _, _ in self.calls], ["P.A"])
        self.assertEqual(self.labels, ["c15leanchecker0"])

    def test_two_modules_run_in_the_order_first_named(self) -> None:
        self.with_modules("P.B", "P.A", "P.B")
        result = self.run_c15()
        self.assertEqual(result.counts, {"modules": 2})
        self.assertEqual([c[-1] for c, _, _ in self.calls], ["P.B", "P.A"])
        self.assertEqual(self.labels, ["c15leanchecker0", "c15leanchecker1"])

    def test_a_comparator_without_a_module_among_shared_ones_runs_nothing(
        self,
    ) -> None:
        self.with_modules("P.A", None, "P.A")
        result = self.run_c15()
        self.assertEqual(result.status, "fail")
        self.assertIn("a comparator has no solution_module", result.reason)
        self.assertEqual(self.calls, [])

    def test_an_audited_toolchain_with_no_source_tree_is_an_error(self) -> None:
        self.with_toolchain("leanprover/lean4:v4.33.0")
        result = self.run_c15()
        self.assertEqual(result.status, "error")
        self.assertIn("source toolchain leanprover/lean4:v4.33.0", result.reason)
        self.assertIn("make audit-toolchain", result.reason)
        self.assertEqual(self.calls, [])

    def test_no_release_binary_is_reachable(self) -> None:
        result = self.run_c15()
        self.assertEqual(result.status, "pass")
        self.assert_no_release_binary_reachable()


class C16Tests(SourceCheckCase):
    def setUp(self) -> None:
        super().setUp()
        self.write_release()

    def run_c16(self) -> Any:
        return audit_external.check_c16(self.ctx)

    def recorded(self, kind: str, name: str) -> str:
        return hashlib.sha256(self.release_bytes(kind, name)).hexdigest()

    def test_identical_exports_pass(self) -> None:
        result = self.run_c16()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(result.counts, {"exports": 4})

    def test_each_export_runs_the_source_binaries_by_absolute_path(self) -> None:
        self.run_c16()
        root = f"/src-tc/{self.name(V434)}"
        for cmd, _, _ in self.calls:
            self.assertEqual(
                cmd[:4], ["/bin/sh", "-c", audit_external.EXPORT_SCRIPT, "sh"]
            )
            self.assertEqual(cmd[5:8], [f"{root}/bin/lake", "-f", "lakefile.toml"])
            self.assertEqual(cmd[8:10], ["env", f"{root}/lean4export/lean4export"])

    def test_each_export_names_its_module_and_the_pinned_targets(self) -> None:
        self.run_c16()
        expected = []
        for cmp in self.ctx.cfg.comparators:
            for kind, module in (
                ("challenge", cmp.challenge_module),
                ("solution", cmp.solution_module),
            ):
                out = f"/w/exports/source/{kind}/{cmp.name}.ndjson"
                expected.append((out, module, "--", *self.targets[cmp.name]))
        got = [(c[4], *c[10:]) for c, _, _ in self.calls]
        self.assertEqual(got, expected)

    def test_writable_sets_and_trees_are_exact(self) -> None:
        self.run_c16()
        shapes = sorted(
            {
                (cwd, sb.writable, sb.overlay_tree, sb.tunables)
                for _, sb, cwd in self.calls
            }
        )
        self.assertEqual(
            shapes,
            [
                ("/w/pristine", ("exports/source/challenge",), "pristine", True),
                ("/w/sol", ("exports/source/solution",), "sol", True),
            ],
        )
        for _, sandbox, _ in self.calls:
            self.assertFalse(sandbox.bind_elan)
            self.assertEqual(sandbox.tmpfs_trees, audit_external.SOURCE_CONFIG_TMPFS)

    def test_output_directories_exist_on_the_host_before_the_run(self) -> None:
        seen: list[bool] = []
        real = self.write_export

        def spy(out: str) -> None:
            seen.append((self.run_path / out.removeprefix("/w/")).parent.is_dir())
            real(out)

        with mock.patch.object(self, "write_export", spy):
            self.run_c16()
        self.assertEqual(seen, [True] * 4)

    def test_a_missing_export_fails_with_its_name(self) -> None:
        self.skip_write = True
        result = self.run_c16()
        self.assertEqual(result.status, "fail")
        self.assertIn(
            "exports/challenge/Beal.ndjson: source-built export missing", result.reason
        )
        self.assertIn(
            "exports/solution/FermatLastTheorem.ndjson: source-built export missing",
            result.reason,
        )

    def test_one_byte_difference_reports_both_digests(self) -> None:
        self.flip_one_byte = True
        result = self.run_c16()
        self.assertEqual(result.status, "fail")
        src = hashlib.sha256(b"X" + self.release_bytes("challenge", "Beal")[1:])
        self.assertIn(
            f"exports/challenge/Beal.ndjson: source-built export differs from release "
            f"export ({src.hexdigest()} vs {self.recorded('challenge', 'Beal')})",
            result.reason,
        )

    def test_the_verdict_follows_the_recorded_digest_not_the_release_file(self) -> None:
        (self.run_path / "exports/challenge/Beal.ndjson").write_bytes(b"changed\n")
        self.assertEqual(self.run_c16().status, "pass")
        self.flip_one_byte = True
        result = self.run_c16()
        self.assertIn(self.recorded("challenge", "Beal"), result.reason)

    def test_a_name_with_no_recorded_digest_is_an_error(self) -> None:
        record = self.run_path / "exports.sha256"
        kept = [
            line
            for line in record.read_text("utf-8").splitlines(keepends=True)
            if "exports/solution/Beal.ndjson" not in line
        ]
        record.write_text("".join(kept), "utf-8")
        result = self.run_c16()
        self.assertEqual(result.status, "error")
        self.assertIn("exports/solution/Beal.ndjson", result.reason)

    def test_no_record_file_is_an_error(self) -> None:
        (self.run_path / "exports.sha256").unlink()
        self.assertEqual(self.run_c16().status, "error")

    def test_a_symlinked_source_export_is_missing(self) -> None:
        real = self.write_export

        def link(out: str) -> None:
            real(out)
            path = self.run_path / out.removeprefix("/w/")
            target = path.with_suffix(".real")
            path.rename(target)
            path.symlink_to(target)

        with mock.patch.object(self, "write_export", link):
            result = self.run_c16()
        self.assertIn("source-built export missing", result.reason)

    def test_a_nonzero_exporter_fails(self) -> None:
        with mock.patch.object(
            audit_external,
            "_run_step",
            return_value=audit_external.Proc(
                rc=1, out="", err="boom", peak_rss_kb=None, timed_out=False, signal=None
            ),
        ):
            result = self.run_c16()
        self.assertEqual(result.status, "fail")
        self.assertIn("source lean4export", result.reason)

    def test_an_attestation_reason_is_an_error_and_nothing_runs(self) -> None:
        (self.tree(V434) / "prefix" / "bin" / "lake").write_bytes(b"changed\n")
        self.gate.side_effect = audit_external.SetupError("m")
        result = self.run_c16()
        self.assertEqual(result.status, "error")
        self.gate.assert_not_called()
        self.assertEqual(self.calls, [])

    def test_the_manifest_gate_runs_after_attestation_and_before_any_tool(self) -> None:
        self.gate.side_effect = audit_external.SetupError("m")
        result = self.run_c16()
        self.assertEqual((result.status, self.calls), ("fail", []))
        self.assertEqual(self.gate.call_count, 1)

    def test_a_v4_36_0_audit_exports_with_the_source_trees_leanexport(self) -> None:
        self.with_toolchain(V436)
        result = self.run_c16()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        root = f"/src-tc/{self.name(V436)}"
        self.assertEqual(len(self.calls), 4)
        for cmd, _, _ in self.calls:
            self.assertEqual(cmd[5:8], [f"{root}/bin/lake", "-f", "lakefile.toml"])
            self.assertEqual(cmd[8:10], ["env", f"{root}/bin/leanexport"])
            self.assertNotIn("lean4export", " ".join(cmd))

    def test_an_audited_toolchain_with_no_source_tree_is_an_error(self) -> None:
        self.with_toolchain("leanprover/lean4:v4.33.0")
        result = self.run_c16()
        self.assertEqual(result.status, "error")
        self.assertIn("source toolchain leanprover/lean4:v4.33.0", result.reason)
        self.assertIn("make audit-toolchain", result.reason)
        self.assertEqual(self.calls, [])

    def test_no_release_binary_is_reachable(self) -> None:
        self.assertEqual(self.run_c16().status, "pass")
        self.assert_no_release_binary_reachable()

    def test_export_cmd_defaults_are_unchanged(self) -> None:
        cmp = self.ctx.cfg.comparators[0]
        self.ctx.tools = {
            "lean4export": self.cache / "audit-tools" / "t" / "lean4export"
        }
        cmd = audit_external._export_cmd(self.ctx, cmp, "M", "/w/o")
        self.assertEqual(
            cmd,
            [
                "/bin/sh",
                "-c",
                audit_external.EXPORT_SCRIPT,
                "sh",
                "/w/o",
                "lake",
                "-f",
                "lakefile.toml",
                "env",
                "/tools/t/lean4export",
                "M",
                "--",
                *self.targets[cmp.name],
            ],
        )

    def test_a_v4_36_0_release_export_runs_the_release_toolchains_leanexport(
        self,
    ) -> None:
        self.with_toolchain(V436)
        cmp = self.ctx.cfg.comparators[0]
        self.ctx.tools = {}
        cmd = audit_external._export_cmd(self.ctx, cmp, "M", "/w/o")
        self.assertEqual(
            cmd,
            [
                "/bin/sh",
                "-c",
                audit_external.EXPORT_SCRIPT,
                "sh",
                "/w/o",
                "lake",
                "-f",
                "lakefile.toml",
                "env",
                "/home/audit/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanexport",
                "M",
                "--",
                *self.targets[cmp.name],
            ],
        )

    def test_the_exit_label_names_the_exporter_actually_run(self) -> None:
        proc = audit_external.Proc(
            rc=1, out="", err="boom", peak_rss_kb=None, timed_out=False, signal=None
        )
        cmp = self.ctx.cfg.comparators[0]
        step = audit_external.Step("x", (), 10.0)
        for toolchain, label in ((V434, "lean4export"), (V436, "leanexport")):
            self.with_toolchain(toolchain)
            for source, prefix in ((False, ""), (True, "source ")):
                job = audit_external.ExportJob(
                    "challenge", "M", "pristine", step, source=source
                )
                with (
                    mock.patch.object(audit_external, "_run_step", return_value=proc),
                    mock.patch.object(
                        audit_external,
                        "_export_plan",
                        return_value=("exports/x", ["x"], None),
                    ),
                    self.assertRaises(audit_external.SetupError) as raised,
                ):
                    audit_external._export_file(
                        self.ctx, cmp, job, audit_external.Evidence()
                    )
                self.assertIn(f"{cmp.name}: {prefix}{label}", str(raised.exception))

    def test_a_v4_34_1_source_export_keeps_lean4export(self) -> None:
        cmp = self.ctx.cfg.comparators[0]
        cmd = audit_external._export_cmd(self.ctx, cmp, "M", "/w/o", source=True)
        root = f"/src-tc/{self.name(V434)}"
        self.assertEqual(
            cmd[5:10],
            [
                f"{root}/bin/lake",
                "-f",
                "lakefile.toml",
                "env",
                f"{root}/lean4export/lean4export",
            ],
        )


COMPARATOR_OK = (
    "Running Lean paranoid kernel on solution\n"
    "Lean paranoid kernel accepts the solution\n"
    "Running con-leche kernel on solution\n"
    "con-leche: accepted {n} declarations (--verified)\n"
    "con-leche kernel accepts the solution\n"
    "Running con-ron kernel on solution\n"
    "con-ron: accepted {n} declarations (--verified)\n"
    "con-ron kernel accepts the solution\n"
    "Running nanoda kernel on solution\n"
    "nanoda kernel accepts the solution\n"
    "Running Lean default kernel on solution\n"
    "Lean default kernel accepts the solution\n"
    "Your solution is okay!\n"
)
DECLARATIONS = 100
KERNELS = ("Lean paranoid", "con-leche", "con-ron", "nanoda", "Lean default")
SOURCE_BIN = f"/src-tc/{audit_toolchain.elan_name(V436)}/bin"
PROGRAM = re.compile(
    r"(?:^|/)(?:lake|lean|leanchecker(?:-paranoid)?|nanoda_bin|con-leche|con-ron"
    r"|lean4export)$"
)


class C17Tests(SourceCheckCase):
    """C17 and the one-run argv test: `run_sandboxed` is the recording fake of
    `SourceCheckCase`, answering `lake comparator` from `self.cmp_text`."""

    def setUp(self) -> None:
        super().setUp()
        self.write_release()
        self.cmp_text = COMPARATOR_OK.format(n=DECLARATIONS)
        self.cmp_rc = 0
        self.pin_configs()
        self.ctx.solution_stats = {
            c.name: audit_external.ExportStats(
                {**dict.fromkeys(audit_external.COUNTED_KINDS, 0), "thm": DECLARATIONS},
                frozenset(),
            )
            for c in self.ctx.cfg.comparators
        }

    def pin_configs(self) -> None:
        """Pinned comparator configs in the pristine tree, hashed as C1 would have."""
        cmps = []
        for cmp in self.ctx.cfg.comparators:
            data = json.dumps({"theorem_names": list(cmp.theorem_names)}).encode()
            path = self.run_path / "pristine" / cmp.config
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            cmps.append(
                dataclasses.replace(cmp, config_sha256=hashlib.sha256(data).hexdigest())
            )
        self.ctx.cfg = dataclasses.replace(self.ctx.cfg, comparators=tuple(cmps))

    def fake_ldd(
        self,
        cmd: list[str],
        *,
        cwd_inside: str,
        sandbox: Any,
        timeout: float,
        label: str,
    ) -> Any:
        if "comparator" not in cmd:
            return super().fake_ldd(
                cmd,
                cwd_inside=cwd_inside,
                sandbox=sandbox,
                timeout=timeout,
                label=label,
            )
        self.calls.append((cmd, sandbox, cwd_inside))
        self.labels.append(label)
        return audit_external.Proc(
            rc=self.cmp_rc,
            out=self.cmp_text,
            err="",
            peak_rss_kb=None,
            timed_out=False,
            signal=None,
        )

    def run_c17(self) -> Any:
        return audit_external.check_c17(self.ctx)

    def config(self, name: str) -> dict[str, Any]:
        text = (self.run_path / "cmp-source" / f"{name}.json").read_text("utf-8")
        return json.loads(text)

    def test_passes_and_records_five_verdicts_per_comparator(self) -> None:
        result = self.run_c17()
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(
            result.kernels,
            [
                {"comparator": c.name, "name": k, "verdict": "accepts"}
                for c in self.ctx.cfg.comparators
                for k in KERNELS
            ],
        )

    def test_runs_the_source_lake_in_cmp_source_with_nothing_writable(self) -> None:
        self.run_c17()
        self.assertEqual(len(self.calls), 2)
        for (cmd, sandbox, cwd), cmp in zip(
            self.calls, self.ctx.cfg.comparators, strict=True
        ):
            self.assertEqual(cmd[:2], [f"{SOURCE_BIN}/lake", "comparator"])
            self.assertIn(f"--config=/w/cmp-source/{cmp.name}.json", cmd)
            self.assertEqual(cwd, "/w/cmp-source")
            self.assertEqual(sandbox.writable, ())
            self.assertFalse(sandbox.tunables)
            self.assertFalse(sandbox.bind_elan)

    def test_step_labels_are_c17_not_c12(self) -> None:
        self.run_c17()
        self.assertEqual(self.labels, ["c17cmp0", "c17cmp1"])

    def test_every_external_kernel_is_a_source_tree_path(self) -> None:
        self.run_c17()
        for cmp in self.ctx.cfg.comparators:
            kernels = self.config(cmp.name)["external_kernels"]
            self.assertEqual(len(kernels), 4)
            for argv in kernels.values():
                self.assertTrue(argv[0].startswith(f"{SOURCE_BIN}/"), argv)

    def test_a_v4_36_0_audit_runs_c17_from_its_one_tree(self) -> None:
        self.with_toolchain(V436)
        self.assertEqual(self.run_c17().status, "pass")

    def test_a_kernel_outside_the_comparator_set_is_refused(self) -> None:
        with mock.patch.dict(
            audit_external.EXTERNAL_KERNELS, {"extra": ("not-a-kernel",)}
        ):
            result = self.run_c17()
        self.assertEqual(result.status, "error")
        self.assertIn("bin/not-a-kernel", result.reason)
        self.assertEqual(self.calls, [])

    def test_an_audited_toolchain_with_no_source_tree_is_a_c17_error(self) -> None:
        self.with_toolchain("leanprover/lean4:v4.33.0")
        result = self.run_c17()
        self.assertEqual(result.status, "error")
        self.assertIn("make audit-toolchain", result.reason)

    def test_a_rejecting_kernel_is_a_fail_with_its_verdict(self) -> None:
        self.cmp_text = self.cmp_text.replace(
            "nanoda kernel accepts", "nanoda kernel rejected"
        ).replace("Your solution is okay!\n", "")
        self.cmp_rc = 1
        result = self.run_c17()
        self.assertEqual(result.status, "fail")
        self.assertIn("exited 1", result.reason)
        nanoda = [k["verdict"] for k in result.kernels if k["name"] == "nanoda"]
        self.assertEqual(nanoda, ["rejected"])

    def test_a_count_differing_from_the_export_fails(self) -> None:
        self.cmp_text = COMPARATOR_OK.format(n=DECLARATIONS + 1)
        result = self.run_c17()
        self.assertEqual(result.status, "fail")
        self.assertIn(str(DECLARATIONS + 1), result.reason)

    def test_a_changed_challenge_export_fails_and_runs_nothing(self) -> None:
        name = self.ctx.cfg.comparators[0].name
        (self.run_path / f"exports/challenge/{name}.ndjson").write_bytes(b"other\n")
        result = self.run_c17()
        self.assertEqual(result.status, "fail")
        self.assertIn("changed after C3", result.reason)
        self.assertEqual(self.calls, [])

    def test_an_attestation_reason_is_an_error_and_nothing_runs(self) -> None:
        (self.tree(V436) / "prefix" / "bin" / "lake").write_bytes(b"changed\n")
        result = self.run_c17()
        self.assertEqual(result.status, "error")
        self.assertIn(self.remedy(V436), result.reason)
        self.assertEqual(self.calls, [])
        self.assertFalse((self.run_path / "cmp-source" / "Beal.json").exists())

    def test_no_release_binary_is_reachable(self) -> None:
        self.assertEqual(self.run_c17().status, "pass")
        self.assert_no_release_binary_reachable()

    def test_comparator_defaults_still_name_the_release_toolchain(self) -> None:
        cmd = audit_external._comparator_cmd("A")
        self.assertEqual(cmd[0], str(audit_external.COMPARATOR_BIN / "lake"))
        self.assertIn("--config=/w/cmp/A.json", cmd)
        audit_external._write_configs(self.ctx)
        kernels = self.config_in("cmp", self.ctx.cfg.comparators[0].name)
        self.assertTrue(
            kernels["nanoda"][0].startswith(str(audit_external.COMPARATOR_BIN))
        )

    def config_in(self, subdir: str, name: str) -> dict[str, list[str]]:
        text = (self.run_path / subdir / f"{name}.json").read_text("utf-8")
        return json.loads(text)["external_kernels"]

    def test_one_run_of_c9_c12_c15_c16_c17_keeps_the_release_and_source_argv_apart(
        self,
    ) -> None:
        by_check: dict[str, list[tuple[list[str], Any, str]]] = {}
        for cid, check in (
            ("C9", audit_external.check_c9),
            ("C12", audit_external.check_c12),
            ("C15", audit_external.check_c15),
            ("C16", audit_external.check_c16),
            ("C17", audit_external.check_c17),
        ):
            before = len(self.calls)
            result = check(self.ctx)
            self.assertEqual((cid, result.status, result.reason), (cid, "pass", ""))
            by_check[cid] = self.calls[before:]
        for label in (*self.labels, *self.ldd_labels):
            self.assertIsNotNone(audit_external.UNIT_LABEL.fullmatch(label), label)
        for cid in ("C9", "C12"):
            argvs = [cmd for cmd, _, _ in by_check[cid]]
            self.assertTrue(argvs, cid)
            self.assertTrue(any("/home/audit/.elan/" in " ".join(c) for c in argvs))
            for cmd in argvs:
                self.assertNotIn("/src-tc/", " ".join(cmd), cid)
                self.assertTrue(
                    cmd[0] == "lake" or cmd[0].startswith("/home/audit/.elan/"), cmd
                )
        for cid in ("C15", "C16", "C17"):
            self.assertTrue(by_check[cid], cid)
            for cmd, _, _ in by_check[cid]:
                self.assertNotIn(".elan", " ".join(cmd), cid)
                programs = [a for a in cmd if PROGRAM.search(a)]
                self.assertTrue(programs, cmd)
                for program in programs:
                    self.assertTrue(program.startswith("/src-tc/"), (cid, cmd))


FAKE_LAKE = """#!/bin/sh
# fake source lake: `-f FILE env BINARY ARGS...`; LEAN_SYSROOT is two levels above itself
shift 3
LEAN_SYSROOT="$(dirname "$(dirname "$0")")"
export LEAN_SYSROOT
PATH="$LEAN_SYSROOT/bin:$PATH"
export PATH
exec "$@"
"""
FAKE_LAKE_WITHOUT_SYSROOT = '#!/bin/sh\nshift 3\nexec "$@"\n'
# Refuses to run unless it sees what the attested sandbox promises.
FAKE_ENV_GUARD = """
case "$LEAN_SYSROOT" in /src-tc/*) ;; *) echo "bad LEAN_SYSROOT=$LEAN_SYSROOT" >&2; exit 7 ;; esac
if [ -e /home/audit/.elan ]; then echo "elan directory present" >&2; exit 8; fi
case "$(command -v lean)" in /src-tc/*) ;; *) echo "lean is $(command -v lean)" >&2; exit 9 ;; esac
"""
FAKE_LEANCHECKER = "#!/bin/sh" + FAKE_ENV_GUARD + 'echo "replaying $3 with --fresh"\n'
FAKE_EXPORTER = "#!/bin/sh" + FAKE_ENV_GUARD + 'echo "export $*"\n'
FAKE_LEAN = '#!/bin/sh\necho "$0"\n'
# A fake v4.36.0 `lake comparator`: runs each external kernel of the config it is given by its
# own absolute path and prints Lake's vocabulary only for a kernel that exited 0.
FAKE_COMPARATOR_LAKE = """#!/usr/bin/python3
import json
import subprocess
import sys

args = sys.argv[1:]
config = next(a.partition("=")[2] for a in args if a.startswith("--config="))
with open(config, encoding="utf-8") as handle:
    kernels = json.load(handle)["external_kernels"]
for name, argv in kernels.items():
    print(f"Running {name} kernel on solution", flush=True)
    done = subprocess.run(argv, check=False)
    if done.returncode != 0:
        print(f"{name} kernel rejected the solution", flush=True)
        sys.exit(1)
    print(f"{name} kernel accepts the solution", flush=True)
    if name.startswith("con-"):
        print(f"{name}: accepted COUNT declarations (--verified)", flush=True)
print("Running Lean default kernel on solution")
print("Lean default kernel accepts the solution")
print("Your solution is okay!")
"""
# Exits 0 only when run from the source tree with no elan directory in the sandbox.
FAKE_KERNEL = """#!/bin/sh
case "$0" in /src-tc/*) ;; *) echo "kernel run from $0" >&2; exit 7 ;; esac
if [ -e /home/audit/.elan ]; then echo "elan directory present" >&2; exit 8; fi
exit 0
"""
SOURCE_KERNELS = ("leanchecker-paranoid", "nanoda_bin", "con-leche", "con-ron")


def real_bwrap_available() -> bool:
    return shutil.which("bwrap") is not None


class RealBwrapSourceChecksTests(unittest.TestCase):
    """The real `check_c15` and `check_c16` through real `run_sandboxed` under bwrap, on fake
    source trees. The fakes fail unless the sandbox gives them a `/src-tc` sysroot, no elan
    directory and a `lean` under `/src-tc`, so a pass is evidence of the run shape. Skips
    locally without bwrap; CI must have it."""

    def setUp(self) -> None:
        if not real_bwrap_available():
            if "CI" in os.environ:
                self.fail("bwrap is required under CI=true")
            self.skipTest("bwrap is not installed")
        signal.signal(signal.SIGALRM, self.on_alarm)
        signal.alarm(180)
        self.addCleanup(signal.alarm, 0)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.run_dir = self.tmp / "run"
        self.elan = self.tmp / "elan"
        self.trap_release_binaries()
        roots = {
            tc: self.tmp / "src" / audit_toolchain.elan_name(tc) for tc in (V434, V436)
        }
        for tc, root in roots.items():
            self.write_tree(root, tc)
        self.ctx = audit_external.Ctx(
            cfg=audit_external.load_config(AUDIT_JSON),
            run_dir=self.run_dir,
            cache_root=self.tmp / "cache",
            tools={},
            closure={},
            results=[],
            jobs=None,
            timeout_scale=1.0,
            repo_root=REPO_ROOT,
            elan_dir=self.elan,
            scope=False,
        )
        self.ctx.source_roots = roots
        self.ctx.targets = {
            c.name: (f"{c.name}.t1", f"{c.name}.t2") for c in self.ctx.cfg.comparators
        }
        self.make_run_dir()
        self.pin_comparator_inputs()
        (self.tmp / "cache" / "audit-tools").mkdir(parents=True)
        for target, value in (
            ("attest_sources", None),
            ("_manifest_gate", None),
        ):
            patcher = mock.patch.object(audit_external, target, return_value=value)
            patcher.start()
            self.addCleanup(patcher.stop)

    @staticmethod
    def on_alarm(_signum: int, _frame: Any) -> None:
        raise AssertionError("test still running after 180 s")

    def trap_release_binaries(self) -> None:
        """Release binaries that exit 99 in the elan directory a release run binds and first
        on the host PATH: a C15 or C16 process that reached one would fail."""
        dirs = [
            *(
                self.elan / "toolchains" / audit_toolchain.elan_name(tc) / "bin"
                for tc in (V434, V436)
            ),
            self.elan / "bin",
            self.tmp / "hostbin",
        ]
        for directory in dirs:
            directory.mkdir(parents=True)
            for tool in ("lake", "lean", "lean4export", "leanchecker", *SOURCE_KERNELS):
                self.write_script(directory / tool, "#!/bin/sh\nexit 99\n")
        patcher = mock.patch.dict(
            os.environ, {"PATH": f"{dirs[-1]}{os.pathsep}{os.environ['PATH']}"}
        )
        patcher.start()
        self.addCleanup(patcher.stop)

    @staticmethod
    def write_script(path: Path, body: str) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body, "utf-8")
        path.chmod(0o755)

    def write_tree(self, root: Path, toolchain: str) -> None:
        lake = FAKE_LAKE if toolchain == V434 else self.comparator_lake()
        self.write_script(root / "bin" / "lake", lake)
        self.write_script(root / "bin" / "lean", FAKE_LEAN)
        if toolchain == V436:
            for kernel in SOURCE_KERNELS:
                self.write_script(root / "bin" / kernel, FAKE_KERNEL)
        if toolchain == V434:
            self.write_script(root / "bin" / "leanchecker", FAKE_LEANCHECKER)
            self.write_script(root / "lean4export" / "lean4export", FAKE_EXPORTER)

    @staticmethod
    def comparator_lake() -> str:
        return FAKE_COMPARATOR_LAKE.replace("COUNT", str(DECLARATIONS))

    def pin_comparator_inputs(self) -> None:
        """What C1 and C11 leave for C17: pinned configs in pristine and the export stats."""
        cmps = []
        for cmp in self.ctx.cfg.comparators:
            data = json.dumps({"theorem_names": list(cmp.theorem_names)}).encode()
            path = self.run_dir / "pristine" / cmp.config
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            sha = hashlib.sha256(data).hexdigest()
            cmps.append(dataclasses.replace(cmp, config_sha256=sha))
        self.ctx.cfg = dataclasses.replace(self.ctx.cfg, comparators=tuple(cmps))
        counts = {**dict.fromkeys(audit_external.COUNTED_KINDS, 0), "thm": DECLARATIONS}
        self.ctx.solution_stats = {
            c.name: audit_external.ExportStats(dict(counts), frozenset()) for c in cmps
        }

    def make_run_dir(self) -> None:
        """The mount points bwrap cannot create under the read-only /w, and the release
        exports (what the fake exporter prints) with the digests C3 and C11 recorded."""
        for tree in ("pristine", "sol"):
            for sub in ("packages", "build", "config"):
                (self.run_dir / tree / ".lake" / sub).mkdir(parents=True)
        lines = []
        for kind in ("challenge", "solution"):
            (self.run_dir / "exports" / kind).mkdir(parents=True)
            (self.run_dir / "exports" / "source" / kind).mkdir(parents=True)
            for cmp in self.ctx.cfg.comparators:
                data = self.expected_export(cmp, kind)
                rel = f"exports/{kind}/{cmp.name}.ndjson"
                (self.run_dir / rel).write_bytes(data)
                lines.append(f"{hashlib.sha256(data).hexdigest()}  {rel}\n")
        (self.run_dir / "exports.sha256").write_text("".join(lines), "utf-8")

    def expected_export(self, cmp: Any, kind: str) -> bytes:
        module = cmp.challenge_module if kind == "challenge" else cmp.solution_module
        targets = " ".join(self.ctx.targets[cmp.name])
        return f"export {module} -- {targets}\n".encode()

    def test_c15_passes_in_the_sandbox_the_attestation_verified(self) -> None:
        result = audit_external.check_c15(self.ctx)
        self.assertEqual((result.status, result.reason), ("pass", ""))

    def test_c16_writes_each_source_export_through_the_bind_and_passes(self) -> None:
        result = audit_external.check_c16(self.ctx)
        self.assertEqual((result.status, result.reason), ("pass", ""))
        for kind in ("challenge", "solution"):
            for cmp in self.ctx.cfg.comparators:
                path = self.run_dir / "exports" / "source" / kind / f"{cmp.name}.ndjson"
                self.assertEqual(path.read_bytes(), self.expected_export(cmp, kind))

    def test_c17_runs_the_source_kernels_from_src_tc_and_passes(self) -> None:
        result = audit_external.check_c17(self.ctx)
        self.assertEqual((result.status, result.reason), ("pass", ""))
        self.assertEqual(len(result.kernels or []), 2 * len(KERNELS))
        self.assertEqual({k["verdict"] for k in result.kernels or []}, {"accepts"})
        for cmp in self.ctx.cfg.comparators:
            text = (self.run_dir / "cmp-source" / f"{cmp.name}.json").read_text("utf-8")
            kernels = json.loads(text)["external_kernels"]
            self.assertEqual(len(kernels), len(SOURCE_KERNELS))
            for argv in kernels.values():
                self.assertTrue(argv[0].startswith("/src-tc/"), argv)

    def test_c17_fails_when_a_kernel_is_not_the_source_binary(self) -> None:
        root = self.ctx.source_roots[V436]
        self.write_script(root / "bin" / "nanoda_bin", "#!/bin/sh\nexit 3\n")
        result = audit_external.check_c17(self.ctx)
        self.assertEqual(result.status, "fail")
        self.assertIn("exited 1", result.reason)

    def test_a_lake_that_sets_no_sysroot_makes_c15_fail(self) -> None:
        for root in self.ctx.source_roots.values():
            self.write_script(root / "bin" / "lake", FAKE_LAKE_WITHOUT_SYSROOT)
        result = audit_external.check_c15(self.ctx)
        self.assertEqual(result.status, "fail")
        self.assertIn("exited 7", result.reason)

    def test_the_sandbox_has_no_elan_directory_and_lean_resolves_under_src_tc(
        self,
    ) -> None:
        probe = 'command -v lean; [ -e /home/audit/.elan ] && echo ELAN; echo "[$PATH]"; true'
        proc = audit_external.run_sandboxed(
            ["/bin/sh", "-c", probe],
            cwd_inside="/w/sol",
            sandbox=audit_external.source_sandbox(self.ctx, (), "sol"),
            timeout=60,
            label="probe",
        )
        self.assertEqual(proc.rc, 0, proc.err)
        self.assertNotIn("ELAN", proc.out)
        for line in proc.out.splitlines():
            if line.startswith("/"):
                self.assertTrue(line.startswith("/src-tc/"), line)
        self.assertNotIn(str(self.elan), proc.out)


SOURCE_IDS = ("C15", "C16", "C17")


class RecordSourceTests(test_audit_external.RecordCase):
    """Task 9: the record keeps C17's vocabulary, hides C15 and C16, copies the manifests."""

    def setUp(self) -> None:
        super().setUp()
        self.manifests: dict[str, bytes] = {}
        for toolchain in (V434, V436):
            tree = audit_toolchain.tree_dir(self.cache, toolchain)
            tree.mkdir(parents=True)
            data = json.dumps({"root": "prefix", "files": {}, "id": toolchain}).encode()
            (tree / "MANIFEST.json").write_bytes(data)
            self.manifests[toolchain] = data
        for cid in SOURCE_IDS:
            self.doc["checks"].append(
                {
                    "id": cid,
                    "name": f"name {cid}",
                    "status": "pass",
                    "seconds": 1.0,
                    "peak_rss_kb": None,
                    "counts": {},
                    "log": f"logs/{cid}.log",
                    "detail": f"detail of {cid} from audited code",
                    "reason": f"reason of {cid} from audited code",
                }
            )
        self.doc["source_toolchains"] = {
            tc: hashlib.sha256(data).hexdigest() for tc, data in self.manifests.items()
        }

    def stage(self) -> Path:
        run = super().stage()
        for cid in SOURCE_IDS:
            text = self.logs.get(cid, f"log of {cid}\n")
            (run / "logs" / f"{cid}.log").write_text(text, encoding="utf-8")
        return run

    def test_c17_log_keeps_only_the_lake_vocabulary(self) -> None:
        extra = ["Running other kernel on solution", "secret audited text", ""]
        good = test_audit_external.C12_GOOD
        self.logs["C17"] = "\n".join([*good, *extra]) + "\n"
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        out = self.recorded("logs/C17.log").splitlines()
        self.assertEqual(out, [*good, f"[{len(extra)} lines withheld]"])

    def test_c15_and_c16_publish_only_their_status(self) -> None:
        self.logs["C15"] = "secret audited text\n"
        self.logs["C16"] = "secret audited text\n"
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        for cid in ("C15", "C16"):
            check = self.recorded_check(cid)
            self.assertEqual(check["detail"], f"{cid}: pass")
            self.assertEqual(check["reason"], f"{cid}: pass")
            self.assertIsNone(check["log"])
            self.assertFalse((self.target / "logs" / f"{cid}.log").exists())

    def test_the_manifests_are_copied_byte_for_byte(self) -> None:
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        for toolchain, data in self.manifests.items():
            name = audit_toolchain.elan_name(toolchain)
            copy_path = self.target / "source_toolchains" / f"{name}.MANIFEST.json"
            self.assertEqual(copy_path.read_bytes(), data)
        self.assertEqual(
            self.recorded_doc()["source_toolchains"], self.doc["source_toolchains"]
        )

    def test_no_source_toolchains_copies_nothing(self) -> None:
        self.doc["source_toolchains"] = {}
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        self.assertFalse((self.target / "source_toolchains").exists())

    def test_a_manifest_that_misses_its_recorded_hash_is_refused(self) -> None:
        tree = audit_toolchain.tree_dir(self.cache, V436)
        (tree / "MANIFEST.json").write_bytes(b"{}")
        self.assert_refused(f"{V436}: MANIFEST.json does not hash to")

    def refuse_malformed(self, bad: Any) -> None:
        self.doc["source_toolchains"] = bad
        self.assert_refused("source_toolchains: not an object of toolchain to sha256")

    def test_a_list_source_toolchains_is_refused(self) -> None:
        self.refuse_malformed([])

    def test_a_string_source_toolchains_is_refused(self) -> None:
        self.refuse_malformed("x")

    def test_a_non_string_digest_is_refused(self) -> None:
        self.refuse_malformed({V434: 7, V436: "a" * 64})

    def test_an_absent_source_toolchains_still_records(self) -> None:
        del self.doc["source_toolchains"]
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        self.assertFalse((self.target / "source_toolchains").exists())

    def test_a_missing_manifest_is_refused(self) -> None:
        (audit_toolchain.tree_dir(self.cache, V434) / "MANIFEST.json").unlink()
        self.assert_refused(f"{V434}: MANIFEST.json")

    def reviewed_toolchain(self, toolchain: str) -> None:
        """Commit the config at origin with `toolchain`, and record the run against it."""
        rel = f"audits/{test_audit_external.FAMILY_ID}/audit.json"
        config = json.loads(test_audit_external.RECORD_FILES[rel])
        config["toolchain"] = toolchain
        (self.repo / rel).write_text(json.dumps(config), "utf-8")
        test_audit_external.run_git(self.repo, "add", "--", rel)
        test_audit_external.run_git(self.repo, "commit", "-q", "-m", "toolchain")
        test_audit_external.run_git(self.repo, "push", "-q", "origin", "master")
        self.doc["inputs"][rel] = self.blob(rel)
        self.doc["toolchain"] = toolchain

    def test_a_v4_36_0_record_holds_only_the_one_tree(self) -> None:
        self.reviewed_toolchain(V436)
        self.doc["source_toolchains"] = {V436: self.doc["source_toolchains"][V436]}
        rc, err = self.record()
        self.assertEqual(rc, 0, err)
        folder = self.target / "source_toolchains"
        self.assertEqual(
            [p.name for p in folder.iterdir()],
            [f"{audit_toolchain.elan_name(V436)}.MANIFEST.json"],
        )

    def test_a_v4_36_0_record_with_both_trees_is_refused(self) -> None:
        self.reviewed_toolchain(V436)
        self.assert_refused(f"source_toolchains: {V434!r} is not a source toolchain")

    def test_manifests_of_a_record_without_a_toolchain_are_refused(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            doc = {"source_toolchains": {V434: MANIFEST_SHA}}
            with self.assertRaisesRegex(
                audit_external.RecordRefused, "toolchain: not a string"
            ):
                audit_external._record_manifests(Path(raw), doc, self.cache)

    def test_a_partial_source_toolchains_is_refused(self) -> None:
        del self.doc["source_toolchains"][V436]
        self.assert_refused(f"source_toolchains: keys [{V434!r}] are not exactly")

    def test_a_partial_record_names_both_expected_keys(self) -> None:
        del self.doc["source_toolchains"][V434]
        self.assert_refused(f"not exactly [{V434!r}, {V436!r}]")

    def test_an_unknown_toolchain_key_is_refused(self) -> None:
        self.doc["source_toolchains"]["../evil"] = "a" * 64
        self.assert_refused("source_toolchains: '../evil' is not a source toolchain")


if __name__ == "__main__":
    unittest.main()
