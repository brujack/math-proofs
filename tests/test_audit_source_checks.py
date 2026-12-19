"""Tests of the source-toolchain attestation (R10, R11, R16): the `/src-tc` sandbox binds,
`attest_sources` and the `source_toolchains` record. The trees are fakes under a temp cache
root, `ldd` is a fake behind `run_sandboxed`, and nothing reads the real cache or HOME."""

import copy
import hashlib
import importlib
import json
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
        (self.tmp / "run").mkdir()
        self.tools: dict[str, Any] = json.loads(TOOLS_JSON.read_text("utf-8"))
        self.digests: dict[str, str] = {}
        for tc in (V434, V436):
            self.build_tree(tc)
        self.write_tools()
        self.ldd: dict[str, str] = {}
        self.ldd_calls: list[tuple[list[str], Any, str]] = []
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
                    audit_external.SOURCE_C3_WRITABLE,
                    "pristine",
                    True,
                    (
                        (f"{run}/pristine/.lake/build", "/w/pristine/.lake/build"),
                        (f"{run}/exports/challenge", "/w/exports/challenge"),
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
                    audit_external.C11_WRITABLE,
                    "sol",
                    True,
                    ((f"{run}/exports/solution", "/w/exports/solution"),),
                    (("/w/sol/.lake/packages",),),
                    TMPFS,
                )
            },
        )
        self.assertEqual(shapes["/w/cmp-source"], {((), None, False, (), (), TMPFS)})

    def test_source_sandbox_before_attestation_is_refused(self) -> None:
        with self.assertRaises(audit_external.SetupError):
            audit_external.source_sandbox(self.ctx, ())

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
                V434: "436ad48d885a8fb1f394110413551c5569111859b2705196b0a67b8e71af6e0e",
                V436: "480ba5712c0fe71e6245b65c2977a244303cf02908bfd4cec9e9016eb49c3026",
            },
        )

    def test_v433_stays_unpinned(self) -> None:
        pins = audit_toolchain.load_source_pins(TOOLS_JSON, audit_toolchain.V433)
        self.assertIsNone(pins.manifest_sha256)

    def test_source_toolchains_constant(self) -> None:
        self.assertEqual(audit_external.SOURCE_TOOLCHAINS, (V434, V436))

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


if __name__ == "__main__":
    unittest.main()
