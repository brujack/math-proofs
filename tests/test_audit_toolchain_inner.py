"""Tests of scripts/audit_toolchain_inner.py, the in-container build driver (R5, R6, R7, N5).

The module is imported by path. Every external tool is a fake executable in a temp directory
put first on PATH; nothing runs a real cmake, make, cargo, lake, lean, ldd, patchelf or git
on the network, and HOME points into the temp directory.
"""

import hashlib
import importlib.util
import json
import os
import shutil
import signal
import sys
import tempfile
import unittest
from pathlib import Path
from typing import ClassVar
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT = REPO_ROOT / "scripts" / "audit_toolchain_inner.py"
_spec = importlib.util.spec_from_file_location("audit_toolchain_inner", SCRIPT)
assert _spec is not None and _spec.loader is not None
inner = importlib.util.module_from_spec(_spec)
sys.modules["audit_toolchain_inner"] = inner
_spec.loader.exec_module(inner)

ELF = b"\x7fELF" + b"\x00" * 12
COMMIT = "a" * 40

# Every fake logs "name :: cwd :: PATH :: argv" to $FAKE_LOG, then does its own small job.
LOGGER = '#!/bin/sh\nprintf "%s :: %s :: %s :: %s\\n" "$(basename "$0")" "$PWD" "$PATH" "$*" >> "$FAKE_LOG"\n'
FAKES = {
    "cmake": LOGGER + 'exit "${FAKE_CMAKE_RC:-0}"\n',
    "cargo": LOGGER,
    "patchelf": LOGGER
    + 'if [ "$1" = "--print-rpath" ]; then\n'
    + '  f="$FAKE_RPATH_DIR/$(basename "$2")"\n'
    + '  if [ -f "$f" ]; then cat "$f"; fi\n'
    + "fi\n",
    "make": LOGGER
    + "for last; do :; done\n"
    + 'if [ "$last" = "install" ]; then\n'
    + '  mkdir -p "$FAKE_PREFIX/bin"\n'
    + f'  printf \'#!/bin/sh\ncase "$1" in --githash) echo {COMMIT};; --version) echo "Lean (version 4.36.0)";; esac\n\''
    + ' > "$FAKE_PREFIX/bin/lean"\n'
    + '  chmod 755 "$FAKE_PREFIX/bin/lean"\n'
    + "fi\n",
    "lake": LOGGER
    + "mkdir -p .lake/build/bin\n"
    + 'echo built > ".lake/build/bin/$(basename "$PWD")"\n',
    "ldd": '#!/bin/sh\nf="$FAKE_LDD_DIR/$(basename "$1")"\n'
    + 'if [ -f "$f" ]; then cat "$f"; else echo "\\tnot a dynamic executable" >&2; exit 1; fi\n',
    "git": '#!/bin/sh\nif [ "$1" = "apply" ]; then\n'
    + "  for last; do :; done\n"
    + '  if [ "$last" = "-" ]; then d=$(sha256sum | cut -d" " -f1); else d=$(sha256sum "$last" | cut -d" " -f1); fi\n'
    + '  printf "%s %s\\n" "$d" "${GIT_DIR-unset}" >> "$FAKE_LOG.apply"\n'
    + '  printf "git :: %s :: %s :: %s\\n" "$PWD" "$PATH" "$*" >> "$FAKE_LOG"\n'
    + '  if [ "$3" = "--check" ]; then exit "${FAKE_GIT_CHECK_RC:-0}"; fi\n'
    + '  exit "${FAKE_GIT_APPLY_RC:-0}"\n'
    + "fi\n"
    + 'if [ "$3" = "config" ]; then echo "https://example.invalid/$(basename "$2")"\n'
    + "else echo "
    + COMMIT
    + "; fi\n",
    "dpkg-query": "#!/bin/sh\necho pkg-a 1.0\n",
}


def write_exec(path: Path, body: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body, encoding="utf-8")
    path.chmod(0o755)


def make_job(
    version: str = "4.36.0",
    targets: tuple[str, ...] = ("nanoda", "con-ron"),
    lean_patch: str | None = None,
    stage: int = 1,
):
    return inner.Job(
        toolchain=f"leanprover/lean4:v{version}",
        version=version,
        commit=COMMIT,
        targets=targets,
        jobs=7,
        lean_patch=lean_patch,
        stage=stage,
    )


class FakeToolCase(unittest.TestCase):
    """A temp HOME and work tree, and a first-on-PATH directory of fake executables."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.bin = self.tmp / "bin"
        self.work = self.tmp / "work"
        self.inp = self.tmp / "in"
        self.v4330 = self.tmp / "v4330" / "bin"
        self.log = self.tmp / "log"
        self.ldd_dir = self.tmp / "ldd"
        self.rpath_dir = self.tmp / "rpath"
        self.job_dir = self.tmp / "job"
        self.cargo = self.tmp / "cargo"
        for directory in (
            self.work,
            self.inp,
            self.job_dir,
            self.ldd_dir,
            self.rpath_dir,
        ):
            directory.mkdir()
        self.log.write_text("", encoding="utf-8")
        for name, body in FAKES.items():
            write_exec(self.bin / name, body)
        write_exec(self.v4330 / "lake", FAKES["lake"])
        patcher = mock.patch.dict(
            os.environ,
            {
                "PATH": f"{self.bin}{os.pathsep}{os.environ['PATH']}",
                "HOME": str(self.tmp),
                "FAKE_LOG": str(self.log),
                "FAKE_PREFIX": str(self.work / "prefix"),
                "FAKE_LDD_DIR": str(self.ldd_dir),
                "FAKE_RPATH_DIR": str(self.rpath_dir),
            },
        )
        patcher.start()
        self.addCleanup(patcher.stop)
        self.layout = inner.Layout(
            self.work, self.inp, self.v4330, self.job_dir, self.cargo
        )

    def calls(self) -> list[tuple[str, str, str, str]]:
        rows = []
        for line in self.log.read_text(encoding="utf-8").splitlines():
            name, cwd, path, argv = line.split(" :: ", 3)
            rows.append((name, cwd, path, argv))
        return rows


class ParseLddTests(unittest.TestCase):
    def test_arrow_form(self) -> None:
        text = "\tlibgmp.so.10 => /usr/lib/x86_64-linux-gnu/libgmp.so.10 (0x00007f)\n"
        self.assertEqual(
            inner.parse_ldd(text),
            [("libgmp.so.10", "/usr/lib/x86_64-linux-gnu/libgmp.so.10")],
        )

    def test_bare_path_form(self) -> None:
        text = "\t/lib64/ld-linux-x86-64.so.2 (0x00007f)\n"
        self.assertEqual(
            inner.parse_ldd(text),
            [("ld-linux-x86-64.so.2", "/lib64/ld-linux-x86-64.so.2")],
        )

    def test_not_found_is_none(self) -> None:
        self.assertEqual(
            inner.parse_ldd("\tlibuv.so.1 => not found\n"), [("libuv.so.1", None)]
        )

    def test_vdso_has_no_path_and_is_dropped(self) -> None:
        text = "\tlinux-vdso.so.1 (0x00007ffc)\n\tlibm.so.6 => /lib/libm.so.6 (0x1)\n"
        self.assertEqual(inner.parse_ldd(text), [("libm.so.6", "/lib/libm.so.6")])

    def test_blank_and_static_lines_are_dropped(self) -> None:
        self.assertEqual(inner.parse_ldd("\n\tnot a dynamic executable\n"), [])


class FindRootTests(unittest.TestCase):
    def make(self, tmp: Path, *rels: str) -> None:
        for rel in rels:
            write_exec(tmp / rel, "#!/bin/sh\n")

    def test_depth_zero(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            tmp = Path(raw)
            self.make(tmp, "bin/lean")
            self.assertEqual(inner.find_root(tmp), tmp)

    def test_depth_one(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            tmp = Path(raw)
            self.make(tmp, "lean-4.34.1-linux/bin/lean")
            self.assertEqual(inner.find_root(tmp), tmp / "lean-4.34.1-linux")

    def test_no_candidate_fails(self) -> None:
        with (
            tempfile.TemporaryDirectory() as raw,
            self.assertRaises(inner.StepError) as cm,
        ):
            inner.find_root(Path(raw))
        self.assertIn("find_root", str(cm.exception))

    def test_missing_prefix_fails(self) -> None:
        with self.assertRaises(inner.StepError) as cm:
            inner.find_root(Path("/nonexistent-prefix-for-test"))
        self.assertIn("find_root", str(cm.exception))

    def test_two_candidates_fail(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            tmp = Path(raw)
            self.make(tmp, "bin/lean", "x/bin/lean")
            with self.assertRaises(inner.StepError) as cm:
                inner.find_root(tmp)
        self.assertIn("find_root", str(cm.exception))

    def test_depth_two_is_not_a_candidate(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            tmp = Path(raw)
            self.make(tmp, "x/y/bin/lean", "bin/lean")
            self.assertEqual(inner.find_root(tmp), tmp)


class BundleTests(FakeToolCase):
    def setUp(self) -> None:
        super().setUp()
        self.root = self.work / "prefix"
        self.sys = self.tmp / "sys"
        for rel in ("bin/app", "lib/lean/libleanshared.so"):
            (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.root / rel).write_bytes(ELF)
        (self.root / "bin" / "script").write_text("#!/bin/sh\n", encoding="utf-8")
        for name in ("libfoo.so.1", "libbar.so.2", "libc.so.6"):
            (self.sys / name).parent.mkdir(parents=True, exist_ok=True)
            (self.sys / name).write_bytes(ELF)
        (self.root / "lib" / "lean" / "libInit.so").write_bytes(ELF)
        self.ldd(
            "app",
            f"libfoo.so.1 => {self.sys}/libfoo.so.1 (0x1)",
            f"libc.so.6 => {self.sys}/libc.so.6 (0x2)",
            "linux-vdso.so.1 (0x3)",
        )
        self.ldd("libfoo.so.1", f"libbar.so.2 => {self.sys}/libbar.so.2 (0x4)")
        self.ldd(
            "libleanshared.so",
            f"libInit.so => {self.root}/lib/lean/libInit.so (0x5)",
            f"libfoo.so.1 => {self.sys}/libfoo.so.1 (0x6)",
        )
        self.ldd("libInit.so", "libc.so.6 => /lib/libc.so.6 (0x7)")
        self.ldd("libbar.so.2", "libc.so.6 => /lib/libc.so.6 (0x8)")

    def ldd(self, name: str, *lines: str) -> None:
        body = "".join(f"\t{line}\n" for line in lines)
        (self.ldd_dir / name).write_text(body, encoding="utf-8")

    def patch_calls(self) -> list[str]:
        return [argv for name, _, _, argv in self.calls() if name == "patchelf"]

    def test_copies_closure_but_not_glibc_or_in_root_libraries(self) -> None:
        inner.bundle_libraries(self.root)
        bundled = sorted(p.name for p in (self.root / "lib" / "bundled").iterdir())
        self.assertEqual(bundled, ["libbar.so.2", "libfoo.so.1"])

    def test_rpath_is_relative_to_each_elf(self) -> None:
        inner.bundle_libraries(self.root)
        sets = [a for a in self.patch_calls() if "--set-rpath" in a]
        expected = {
            f"--force-rpath --set-rpath $ORIGIN/../lib/bundled {self.root}/bin/app",
            f"--force-rpath --set-rpath $ORIGIN/../bundled {self.root}/lib/lean/libleanshared.so",
            f"--force-rpath --set-rpath $ORIGIN/../bundled {self.root}/lib/lean/libInit.so",
            f"--force-rpath --set-rpath $ORIGIN {self.root}/lib/bundled/libfoo.so.1",
            f"--force-rpath --set-rpath $ORIGIN {self.root}/lib/bundled/libbar.so.2",
        }
        self.assertEqual(set(sets), expected)
        self.assertEqual(len(sets), len(expected))

    def test_non_elf_file_is_not_patched(self) -> None:
        inner.bundle_libraries(self.root)
        self.assertFalse(any("script" in a for a in self.patch_calls()))

    def test_old_rpath_is_kept_after_the_new_entry(self) -> None:
        (self.rpath_dir / "app").write_text("/opt/old:$ORIGIN/../x\n", encoding="utf-8")
        inner.bundle_libraries(self.root)
        self.assertIn(
            f"--force-rpath --set-rpath $ORIGIN/../lib/bundled:/opt/old:$ORIGIN/../x {self.root}/bin/app",
            self.patch_calls(),
        )

    def test_not_found_names_binary_and_library(self) -> None:
        self.ldd("app", "libuv.so.1 => not found")
        with self.assertRaises(inner.StepError) as cm:
            inner.bundle_libraries(self.root)
        message = str(cm.exception)
        self.assertIn("bundle_libraries", message)
        self.assertIn("app", message)
        self.assertIn("libuv.so.1", message)

    def test_ld_library_path_is_never_set(self) -> None:
        with mock.patch.dict(os.environ, {"LD_LIBRARY_PATH": ""}):
            os.environ.pop("LD_LIBRARY_PATH")
            inner.bundle_libraries(self.root)
            self.assertNotIn("LD_LIBRARY_PATH", os.environ)

    def test_failing_ldd_that_is_not_static_is_a_step_error(self) -> None:
        write_exec(self.bin / "ldd", "#!/bin/sh\necho boom >&2\nexit 2\n")
        with self.assertRaises(inner.StepError) as cm:
            inner.bundle_libraries(self.root)
        message = str(cm.exception)
        self.assertIn("bundle_libraries", message)
        self.assertIn("exited 2", message)
        self.assertIn(f"{self.root}/bin/app", message)
        self.assertIn("boom", message)

    def test_captured_failure_keeps_the_last_twenty_lines(self) -> None:
        write_exec(
            self.bin / "patchelf",
            '#!/bin/sh\ni=1\nwhile [ $i -le 30 ]; do echo "reason line $i"; i=$((i+1)); done\nexit 1\n',
        )
        with self.assertRaises(inner.StepError) as cm:
            inner.bundle_libraries(self.root)
        lines = str(cm.exception).splitlines()
        self.assertIn("exited 1", lines[0])
        self.assertEqual(lines[1:], [f"reason line {i}" for i in range(11, 31)])

    def test_statically_linked_notice_is_left_alone(self) -> None:
        self.ldd("libInit.so", "statically linked")
        inner.bundle_libraries(self.root)
        self.assertFalse(any("libInit.so" in a for a in self.patch_calls()))

    def test_library_path_containing_the_static_phrase_is_still_bundled(self) -> None:
        odd = self.tmp / "statically linked"
        odd.mkdir()
        (odd / "libodd.so.1").write_bytes(ELF)
        self.ldd("app", f"libodd.so.1 => {odd}/libodd.so.1 (0x1)")
        self.ldd("libodd.so.1", "libc.so.6 => /lib/libc.so.6 (0x2)")
        inner.bundle_libraries(self.root)
        self.assertTrue((self.root / "lib" / "bundled" / "libodd.so.1").is_file())
        self.assertTrue(any(a.endswith("/bin/app") for a in self.patch_calls()))

    def test_symlinked_elf_is_not_patched(self) -> None:
        (self.root / "bin" / "app-link").symlink_to("app")
        self.ldd("app-link", "libc.so.6 => /lib/libc.so.6 (0x9)")
        inner.bundle_libraries(self.root)
        self.assertFalse(any("app-link" in a for a in self.patch_calls()))

    def test_same_name_with_different_bytes_fails(self) -> None:
        other = self.tmp / "sys2"
        other.mkdir()
        (other / "libfoo.so.1").write_bytes(ELF + b"different")
        self.ldd("libleanshared.so", f"libfoo.so.1 => {other}/libfoo.so.1 (0x6)")
        with self.assertRaises(inner.StepError) as cm:
            inner.bundle_libraries(self.root)
        self.assertIn("libfoo.so.1", str(cm.exception))
        self.assertIn("differs", str(cm.exception))

    def test_same_name_with_identical_bytes_is_shared(self) -> None:
        other = self.tmp / "sys2"
        other.mkdir()
        (other / "libfoo.so.1").write_bytes(ELF)
        self.ldd("libleanshared.so", f"libfoo.so.1 => {other}/libfoo.so.1 (0x6)")
        inner.bundle_libraries(self.root)
        self.assertTrue((self.root / "lib" / "bundled" / "libfoo.so.1").is_file())

    def test_sibling_directory_with_the_root_as_prefix_is_outside(self) -> None:
        sibling = self.work / "prefix2"
        sibling.mkdir()
        (sibling / "libz.so.1").write_bytes(ELF)
        self.ldd("app", f"libz.so.1 => {sibling}/libz.so.1 (0x1)")
        inner.bundle_libraries(self.root)
        self.assertTrue((self.root / "lib" / "bundled" / "libz.so.1").is_file())

    def test_root_reached_through_a_symlink_still_counts_its_own_libraries(
        self,
    ) -> None:
        link = self.tmp / "link"
        link.symlink_to(self.root)
        self.ldd("libleanshared.so", f"libInit.so => {link}/lib/lean/libInit.so (0x5)")
        inner.bundle_libraries(link)
        self.assertFalse((self.root / "lib" / "bundled" / "libInit.so").exists())

    def test_static_elf_is_left_alone(self) -> None:
        (self.ldd_dir / "libInit.so").unlink()
        inner.bundle_libraries(self.root)
        self.assertFalse(any("libInit.so" in a for a in self.patch_calls()))


class BuildTests(FakeToolCase):
    def setUp(self) -> None:
        super().setUp()
        for name in ("lean4", "leangz", "con-leche", "lean4export"):
            (self.inp / name).mkdir()
            (self.inp / name / "marker").write_text(name, encoding="utf-8")

    def job(
        self, version: str = "4.36.0", targets: tuple[str, ...] = ("nanoda", "con-ron")
    ):
        return make_job(version, targets)

    def cmake_line(self) -> str:
        return (
            "cmake --preset release -B build/release"
            + f" -DCMAKE_INSTALL_PREFIX={self.work}/prefix"
            + " -DCMAKE_C_COMPILER=gcc -DCMAKE_CXX_COMPILER=g++"
        )

    def sequence(self) -> list[str]:
        return [
            f"{n} {a}" for n, _, _, a in self.calls() if n not in ("git", "dpkg-query")
        ]

    def test_v4360_order_and_arguments(self) -> None:
        inner.build(self.job(), self.layout)
        lean = self.work / "src" / "lean4"
        self.assertEqual(
            self.sequence(),
            [
                "cargo build --release --locked --offline",
                self.cmake_line(),
                "make -C build/release -j7",
                "make -C build/release/stage1 -j7 nanoda con-ron",
                "make -C build/release install",
                "lake build con-leche",
            ],
        )
        by_name = {n: (c, p) for n, c, p, _ in self.calls()}
        self.assertEqual(by_name["cmake"][0], str(lean))
        self.assertEqual(self.calls()[0][1], str(self.work / "src" / "leangz"))
        leantar = f"{self.work}/src/leangz/target/release"
        self.assertTrue(by_name["cmake"][1].startswith(leantar + os.pathsep))
        self.assertTrue((self.work / "prefix" / "bin" / "con-leche").is_file())

    def test_con_leche_path_starts_at_v4330_and_has_no_other_lake(self) -> None:
        inner.build(self.job(), self.layout)
        _, cwd, raw_path, _ = next(c for c in self.calls() if c[0] == "lake")
        path = raw_path.split(os.pathsep)
        self.assertEqual(path[0], str(self.v4330))
        self.assertNotIn(str(self.bin), path)
        self.assertEqual(cwd, str(self.work / "src" / "con-leche"))

    def test_stage1_make_is_skipped_without_targets(self) -> None:
        inner.build(self.job("4.33.0", ()), self.layout)
        self.assertEqual(
            self.sequence(),
            [
                "cargo build --release --locked --offline",
                self.cmake_line(),
                "make -C build/release -j7",
                "make -C build/release install",
            ],
        )

    def test_v4341_builds_lean4export_with_root_bin_first(self) -> None:
        inner.build(self.job("4.34.1", ()), self.layout)
        self.assertEqual(self.sequence()[-1], "lake build")
        name, cwd, path, _ = self.calls()[-1]
        self.assertEqual(cwd, str(self.work / "src" / "lean4export"))
        self.assertTrue(path.startswith(f"{self.work}/prefix/bin{os.pathsep}"))
        self.assertTrue(
            (self.work / "prefix" / "lean4export" / "lean4export").is_file()
        )
        self.assertEqual(name, "lake")

    def test_inputs_are_copied_into_work_src(self) -> None:
        inner.build(self.job("4.33.0", ()), self.layout)
        for name in ("lean4", "leangz", "con-leche", "lean4export"):
            self.assertEqual(
                (self.work / "src" / name / "marker").read_text(encoding="utf-8"), name
            )

    def test_cargo_runs_with_cargo_home_under_work(self) -> None:
        write_exec(
            self.bin / "cargo", LOGGER + 'echo "$CARGO_HOME" > "$FAKE_LOG.home"\n'
        )
        inner.build(self.job("4.33.0", ()), self.layout)
        home = Path(f"{self.log}.home").read_text(encoding="utf-8").strip()
        self.assertEqual(home, str(self.work / "cargo"))

    CRATE = b"crate bytes\n"

    def lock(self, *packages: tuple[str, str, bytes | None]) -> None:
        """Write a Cargo.lock under the leangz clone naming each (name, version, crate bytes)."""
        text = ""
        for name, version, body in packages:
            text += f'[[package]]\nname = "{name}"\nversion = "{version}"\n'
            if body is not None:
                text += f'checksum = "{hashlib.sha256(body).hexdigest()}"\n'
        (self.inp / "leangz" / "Cargo.lock").write_text(text, encoding="utf-8")

    def plant(self, rel: str, body: bytes = b"x") -> Path:
        path = self.cargo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(body)
        return path

    def copy_refused(self, needle: str) -> None:
        with self.assertRaisesRegex(inner.StepError, f"^cargo_cache: {needle}"):
            inner.copy_cargo_cache(self.layout)

    def test_a_verified_crate_and_the_index_are_copied_byte_for_byte(self) -> None:
        self.lock(("foo-bar", "1.2.3", self.CRATE), ("local", "0.1.0", None))
        self.plant("registry/cache/idx-1/foo-bar-1.2.3.crate", self.CRATE)
        self.plant("registry/index/idx-1/.cache/fo/o-/foo-bar", b"\x00\x01")
        (self.cargo / "registry" / "index" / "empty").mkdir()
        inner.copy_cargo_cache(self.layout)
        home = self.work / "cargo"
        self.assertEqual(
            (home / "registry/cache/idx-1/foo-bar-1.2.3.crate").read_bytes(),
            self.CRATE,
        )
        self.assertEqual(
            (home / "registry/index/idx-1/.cache/fo/o-/foo-bar").read_bytes(),
            b"\x00\x01",
        )
        self.assertTrue((home / "registry/index/empty").is_dir())

    def test_a_planted_registry_src_tree_is_skipped_not_copied(self) -> None:
        self.plant("registry/src/idx-1/foo-1.0.0/build.rs")
        inner.copy_cargo_cache(self.layout)
        self.assertFalse((self.work / "cargo" / "registry" / "src").exists())

    def test_a_tampered_crate_still_refuses_beside_a_skipped_src(self) -> None:
        self.lock(("foo", "1.0.0", self.CRATE))
        self.plant("registry/src/idx-1/foo-1.0.0/build.rs")
        self.plant("registry/cache/idx-1/foo-1.0.0.crate", b"tampered")
        self.copy_refused("registry/cache/idx-1/foo-1.0.0.crate: sha256 ")

    def test_a_real_cargo_fetch_layout_copies_only_index_and_verified_crates(
        self,
    ) -> None:
        self.lock(("foo", "1.0.0", self.CRATE))
        self.plant(".global-cache", b"\xff garbage, not sqlite")
        self.plant(".package-cache", b"")
        self.plant(".package-cache-mutate", b"")
        self.plant(
            "registry/CACHEDIR.TAG", b"Signature: 8a477f597d28d172789f06886806bc55\n"
        )
        self.plant("registry/src/idx-1/foo-1.0.0/build.rs", b"planted")
        self.plant("registry/index/idx-1/config.json", b"{}")
        self.plant("registry/cache/idx-1/foo-1.0.0.crate", self.CRATE)
        inner.copy_cargo_cache(self.layout)
        home = self.work / "cargo"
        found = sorted(str(p.relative_to(home)) for p in home.rglob("*") if p.is_file())
        self.assertEqual(
            found,
            [
                "registry/cache/idx-1/foo-1.0.0.crate",
                "registry/index/idx-1/config.json",
            ],
        )
        self.assertEqual(sorted(p.name for p in home.iterdir()), ["registry"])
        self.assertEqual(
            sorted(p.name for p in (home / "registry").iterdir()), ["cache", "index"]
        )

    def test_a_git_directory_is_refused(self) -> None:
        self.plant("git/db/x")
        self.copy_refused("git: ")

    def test_an_extra_top_level_entry_is_refused(self) -> None:
        self.plant("config.toml", b'[build]\nrustc-wrapper = "/x"\n')
        self.copy_refused("config.toml: ")

    def test_a_tampered_crate_is_refused(self) -> None:
        self.lock(("foo", "1.0.0", self.CRATE))
        self.plant("registry/cache/idx-1/foo-1.0.0.crate", b"tampered")
        self.copy_refused("registry/cache/idx-1/foo-1.0.0.crate: sha256 ")

    def test_an_unknown_crate_is_refused(self) -> None:
        self.lock(("foo", "1.0.0", self.CRATE))
        self.plant("registry/cache/idx-1/evil-1.0.0.crate", self.CRATE)
        self.copy_refused("registry/cache/idx-1/evil-1.0.0.crate: ")

    def test_a_crate_without_a_lock_checksum_is_refused(self) -> None:
        self.lock(("foo", "1.0.0", None))
        self.plant("registry/cache/idx-1/foo-1.0.0.crate", self.CRATE)
        self.copy_refused(
            "registry/cache/idx-1/foo-1.0.0.crate: no matching Cargo.lock checksum"
        )

    def outside_dir(self) -> Path:
        outside = self.tmp / "outside"
        outside.mkdir()
        return outside

    def test_registry_as_a_plain_file_is_refused(self) -> None:
        self.plant("registry")
        self.copy_refused("registry: not a directory")

    def test_registry_as_a_symlink_to_a_directory_is_refused(self) -> None:
        self.cargo.mkdir(parents=True, exist_ok=True)
        (self.cargo / "registry").symlink_to(self.outside_dir())
        self.copy_refused("registry: not a directory")

    def test_registry_index_as_a_symlink_to_a_directory_is_refused(self) -> None:
        self.plant("registry/CACHEDIR.TAG")
        (self.cargo / "registry" / "index").symlink_to(self.outside_dir())
        self.copy_refused("registry/index: not allowed")

    def test_registry_cache_as_a_symlink_to_a_directory_is_refused(self) -> None:
        self.plant("registry/CACHEDIR.TAG")
        (self.cargo / "registry" / "cache").symlink_to(self.outside_dir())
        self.copy_refused("registry/cache: not allowed")

    def test_registry_index_as_a_file_is_refused(self) -> None:
        self.plant("registry/index")
        self.copy_refused("registry/index: not allowed")

    def test_a_fifo_named_as_a_pinned_crate_is_refused_without_blocking(self) -> None:
        def blocked(_signum, _frame) -> None:
            raise AssertionError("read_regular blocked on a FIFO")

        previous = signal.signal(signal.SIGALRM, blocked)

        def restore() -> None:
            signal.alarm(0)
            signal.signal(signal.SIGALRM, previous)

        self.addCleanup(restore)
        self.lock(("foo", "1.0.0", self.CRATE))
        fifo = self.cargo / "registry/cache/idx-1/foo-1.0.0.crate"
        fifo.parent.mkdir(parents=True)
        os.mkfifo(fifo)
        signal.alarm(10)
        self.copy_refused("registry/cache/idx-1/foo-1.0.0.crate: not a regular file")

    def test_a_directory_named_as_a_pinned_crate_is_refused(self) -> None:
        self.lock(("foo", "1.0.0", self.CRATE))
        (self.cargo / "registry/cache/idx-1/foo-1.0.0.crate").mkdir(parents=True)
        self.copy_refused("registry/cache/idx-1/foo-1.0.0.crate: not a regular file")

    def test_a_dangling_lock_file_symlink_is_refused(self) -> None:
        self.plant("registry/cache/idx-1/foo-1.0.0.crate", self.CRATE)
        (self.inp / "leangz" / "Cargo.lock").symlink_to(self.tmp / "missing.lock")
        self.copy_refused("leangz/Cargo.lock: cannot read lock file")

    def test_a_symlinked_crate_is_refused(self) -> None:
        self.lock(("foo", "1.0.0", self.CRATE))
        real = self.tmp / "elsewhere"
        real.write_bytes(self.CRATE)
        link = self.cargo / "registry/cache/idx-1/foo-1.0.0.crate"
        link.parent.mkdir(parents=True)
        link.symlink_to(real)
        self.copy_refused("registry/cache/idx-1/foo-1.0.0.crate: ")

    def test_a_symlink_in_the_index_is_refused(self) -> None:
        self.plant("registry/index/real")
        (self.cargo / "registry/index/link").symlink_to(
            self.cargo / "registry/index/real"
        )
        self.copy_refused("registry/index/link: ")

    def test_a_non_crate_file_in_the_cache_is_refused(self) -> None:
        self.plant("registry/cache/idx-1/notes.txt")
        self.copy_refused("registry/cache/idx-1/notes.txt: ")

    def test_a_file_directly_under_cache_is_refused(self) -> None:
        self.plant("registry/cache/loose.crate")
        self.copy_refused("registry/cache/loose.crate: ")

    def test_an_unknown_registry_entry_is_refused(self) -> None:
        self.plant("registry/other/x")
        self.copy_refused("registry/other: ")

    def test_a_malformed_lock_file_is_refused_when_a_crate_needs_it(self) -> None:
        (self.inp / "leangz" / "Cargo.lock").write_text("not toml [", encoding="utf-8")
        self.plant("registry/cache/idx-1/foo-1.0.0.crate", self.CRATE)
        self.copy_refused("leangz/Cargo.lock: ")

    def test_two_locks_pinning_one_crate_differently_are_refused(self) -> None:
        self.lock(("foo", "1.0.0", self.CRATE))
        other = self.inp / "nanoda"
        other.mkdir()
        (other / "Cargo.lock").write_text(
            f'[[package]]\nname = "foo"\nversion = "1.0.0"\nchecksum = "{"0" * 64}"\n',
            encoding="utf-8",
        )
        self.plant("registry/cache/idx-1/foo-1.0.0.crate", self.CRATE)
        self.copy_refused("foo-1.0.0.crate: ")

    def test_two_locks_agreeing_on_one_crate_are_accepted(self) -> None:
        self.lock(("foo", "1.0.0", self.CRATE))
        other = self.inp / "nanoda"
        other.mkdir()
        (other / "Cargo.lock").write_text(
            (self.inp / "leangz" / "Cargo.lock").read_text(encoding="utf-8"),
            encoding="utf-8",
        )
        self.plant("registry/cache/idx-1/foo-1.0.0.crate", self.CRATE)
        inner.copy_cargo_cache(self.layout)

    def test_git_directories_in_a_clone_are_not_read_for_locks(self) -> None:
        self.lock(("foo", "1.0.0", self.CRATE))
        git = self.inp / "leangz" / ".git"
        git.mkdir()
        (git / "Cargo.lock").write_text("not toml [", encoding="utf-8")
        self.plant("registry/cache/idx-1/foo-1.0.0.crate", self.CRATE)
        inner.copy_cargo_cache(self.layout)

    def test_build_without_a_cargo_cache_still_runs(self) -> None:
        inner.build(self.job("4.33.0", ()), self.layout)
        self.assertEqual(list((self.work / "cargo").iterdir()), [])

    def test_copy_inputs_refuses_a_pre_existing_source_tree(self) -> None:
        (self.work / "src" / "lean4").mkdir(parents=True)
        with self.assertRaisesRegex(inner.StepError, "^copy_inputs: "):
            inner.copy_inputs(self.layout)
        self.assertEqual(list((self.work / "src" / "lean4").iterdir()), [])

    def test_copy_inputs_refuses_a_dangling_symlink_at_the_destination(self) -> None:
        (self.work / "src").mkdir(parents=True)
        target = self.tmp / "dangling-target"
        (self.work / "src" / "lean4").symlink_to(target)
        with self.assertRaisesRegex(inner.StepError, "^copy_inputs: .* already exists"):
            inner.copy_inputs(self.layout)
        self.assertFalse(target.exists())

    def test_failing_step_names_itself_and_stops(self) -> None:
        with (
            mock.patch.dict(os.environ, {"FAKE_CMAKE_RC": "3"}),
            self.assertRaises(inner.StepError) as cm,
        ):
            inner.build(self.job(), self.layout)
        self.assertEqual(str(cm.exception), "build_lean: exited 3")
        self.assertFalse(any(n == "make" for n, _, _, _ in self.calls()))
        self.assertFalse((self.work / "facts.json").exists())

    def test_missing_tool_is_a_step_error(self) -> None:
        (self.bin / "cargo").unlink()
        only_cp = self.tmp / "only-cp"
        only_cp.mkdir()
        cp = shutil.which("cp")
        assert cp is not None
        (only_cp / "cp").symlink_to(cp)
        with (
            mock.patch.dict(os.environ, {"PATH": f"{self.bin}{os.pathsep}{only_cp}"}),
            self.assertRaises(inner.StepError) as cm,
        ):
            inner.build(self.job(), self.layout)
        self.assertTrue(str(cm.exception).startswith("build_leantar: "))

    def test_git_directory_contents_are_not_scanned(self) -> None:
        (self.inp / "lean4" / ".git").mkdir()
        (self.inp / "lean4" / ".git" / "Cargo.lock").write_text("x", encoding="utf-8")
        inner.build(self.job("4.33.0", ()), self.layout)
        facts = json.loads((self.work / "facts.json").read_text(encoding="utf-8"))
        self.assertEqual(facts["cargo_locks"], {})

    def test_build_children_never_see_git_variables(self) -> None:
        write_exec(self.bin / "cargo", LOGGER + 'env > "$FAKE_LOG.env"\n')
        with mock.patch.dict(os.environ, {"GIT_DIR": "x", "GIT_INDEX_FILE": "y"}):
            inner.build(self.job("4.33.0", ()), self.layout)
        text = Path(f"{self.log}.env").read_text(encoding="utf-8")
        self.assertNotIn("GIT_DIR", text)
        self.assertNotIn("GIT_INDEX_FILE", text)

    def test_facts_json(self) -> None:
        (self.inp / "lean4" / ".git").mkdir()
        (self.inp / "leangz" / "Cargo.lock").write_text("lock", encoding="utf-8")
        inner.build(self.job(), self.layout)
        facts = json.loads((self.work / "facts.json").read_text(encoding="utf-8"))
        self.assertEqual(facts["root"], "prefix")
        self.assertEqual(facts["githash"], COMMIT)
        self.assertEqual(facts["version"], "Lean (version 4.36.0)")
        self.assertEqual(
            facts["checkouts"], {"https://example.invalid/lean4": [COMMIT]}
        )
        self.assertEqual(
            facts["cargo_locks"],
            {"src/leangz/Cargo.lock": hashlib.sha256(b"lock").hexdigest()},
        )
        self.assertEqual(
            facts["packages_sha256"], hashlib.sha256(b"pkg-a 1.0\n").hexdigest()
        )

    PATCH_BYTES = b"--- a/x\n+++ b/x\n"

    def patched_job(self):
        (self.job_dir / "lean.patch").write_bytes(self.PATCH_BYTES)
        return make_job("4.36.0", (), "/job/lean.patch")

    def apply_rows(self) -> list[tuple[str, str, str, str]]:
        return [r for r in self.calls() if r[0] == "git" and r[3].startswith("apply")]

    def test_patch_is_checked_then_applied_before_cmake_in_the_lean_clone(self) -> None:
        inner.build(self.patched_job(), self.layout)
        rows = self.apply_rows()
        self.assertEqual(
            [r[3] for r in rows],
            [
                "apply --whitespace=nowarn --check -",
                "apply --whitespace=nowarn -",
            ],
        )
        lean = str(self.work / "src" / "lean4")
        self.assertEqual({r[1] for r in rows}, {lean})
        names = [r[0] for r in self.calls()]
        self.assertLess(names.index("git"), names.index("cmake"))
        applied = [i for i, r in enumerate(self.calls()) if r[3].startswith("apply ")]
        self.assertLess(max(applied), names.index("cmake"))

    def test_patch_that_does_not_apply_stops_before_cmake(self) -> None:
        job = self.patched_job()
        with (
            mock.patch.dict(os.environ, {"FAKE_GIT_CHECK_RC": "1"}),
            self.assertRaises(inner.StepError) as ctx,
        ):
            inner.build(job, self.layout)
        self.assertTrue(str(ctx.exception).startswith("lean_patch: does not apply"))
        self.assertEqual(
            [r[3] for r in self.apply_rows()][-1], "apply --whitespace=nowarn --check -"
        )
        self.assertNotIn("cmake", [r[0] for r in self.calls()])

    def test_apply_failure_after_a_clean_check_is_a_step_error(self) -> None:
        job = self.patched_job()
        with (
            mock.patch.dict(os.environ, {"FAKE_GIT_APPLY_RC": "1"}),
            self.assertRaises(inner.StepError) as ctx,
        ):
            inner.build(job, self.layout)
        self.assertTrue(str(ctx.exception).startswith("lean_patch: "))
        self.assertNotIn("cmake", [r[0] for r in self.calls()])

    def test_no_patch_runs_no_git_apply(self) -> None:
        inner.build(self.job(), self.layout)
        self.assertEqual(self.apply_rows(), [])

    def test_missing_patch_file_is_a_step_error(self) -> None:
        job = make_job("4.36.0", (), "/job/lean.patch")
        with self.assertRaisesRegex(inner.StepError, "lean_patch: cannot read"):
            inner.build(job, self.layout)
        self.assertNotIn("cmake", [r[0] for r in self.calls()])

    def refused_patch_file(self, make) -> None:
        make(self.job_dir / "lean.patch")
        with self.assertRaisesRegex(inner.StepError, "lean_patch"):
            inner.build(make_job("4.36.0", (), "/job/lean.patch"), self.layout)
        self.assertEqual(self.apply_rows(), [])
        self.assertNotIn("cmake", [r[0] for r in self.calls()])

    def test_symlinked_patch_is_refused(self) -> None:
        target = self.tmp / "elsewhere.patch"
        target.write_bytes(self.PATCH_BYTES)
        self.refused_patch_file(lambda path: path.symlink_to(target))

    def test_directory_patch_is_refused(self) -> None:
        self.refused_patch_file(lambda path: path.mkdir())

    def test_fifo_patch_is_refused_without_blocking(self) -> None:
        def blocked(_signum, _frame) -> None:
            raise AssertionError("read_patch blocked on a FIFO")

        previous = signal.signal(signal.SIGALRM, blocked)

        def restore() -> None:
            signal.alarm(0)
            signal.signal(signal.SIGALRM, previous)

        self.addCleanup(restore)
        signal.alarm(10)
        self.refused_patch_file(lambda path: os.mkfifo(path))

    def test_a_read_error_after_open_is_a_step_error_and_closes_the_file(self) -> None:
        path = self.job_dir / "lean.patch"
        path.write_bytes(self.PATCH_BYTES)
        opened: list[int] = []
        real_open = os.open

        def spy_open(*args, **kwargs) -> int:
            fd = real_open(*args, **kwargs)
            opened.append(fd)
            return fd

        with (
            mock.patch.object(inner.os, "open", spy_open),
            mock.patch.object(inner.os, "fstat", side_effect=OSError(5, "boom")),
            self.assertRaisesRegex(inner.StepError, "lean_patch: cannot read .*: "),
        ):
            inner.read_patch(path)
        with self.assertRaises(OSError):
            os.fstat(opened[0])

    def apply_records(self) -> list[list[str]]:
        text = Path(f"{self.log}.apply").read_text(encoding="utf-8")
        return [line.split(" ") for line in text.splitlines()]

    def test_git_receives_the_bytes_that_were_hashed_even_if_the_file_is_swapped(
        self,
    ) -> None:
        job = self.patched_job()
        original = inner.run_bytes

        def swap_after_check(step, argv, *args, **kwargs):
            out = original(step, argv, *args, **kwargs)
            if "--check" in argv:
                (self.job_dir / "lean.patch").write_bytes(b"swapped\n")
            return out

        with mock.patch.object(inner, "run_bytes", swap_after_check):
            inner.build(job, self.layout)
        self.assertEqual((self.job_dir / "lean.patch").read_bytes(), b"swapped\n")
        facts = json.loads((self.work / "facts.json").read_text(encoding="utf-8"))
        digests = [rec[0] for rec in self.apply_records()]
        self.assertEqual(len(digests), 2)
        self.assertEqual({facts["lean_patch_sha256"]}, set(digests))
        self.assertEqual(
            facts["lean_patch_sha256"], hashlib.sha256(self.PATCH_BYTES).hexdigest()
        )

    def test_git_apply_sees_no_git_variables(self) -> None:
        job = self.patched_job()
        with mock.patch.dict(os.environ, {"GIT_DIR": "/decoy"}):
            inner.build(job, self.layout)
        self.assertEqual([rec[1] for rec in self.apply_records()], ["unset", "unset"])

    def test_facts_report_the_hash_of_the_applied_patch(self) -> None:
        inner.build(self.patched_job(), self.layout)
        facts = json.loads((self.work / "facts.json").read_text(encoding="utf-8"))
        self.assertEqual(
            facts["lean_patch_sha256"], hashlib.sha256(self.PATCH_BYTES).hexdigest()
        )

    def test_facts_report_null_without_a_patch(self) -> None:
        inner.build(self.job(), self.layout)
        facts = json.loads((self.work / "facts.json").read_text(encoding="utf-8"))
        self.assertIn("lean_patch_sha256", facts)
        self.assertIsNone(facts["lean_patch_sha256"])


class JobLoadTests(unittest.TestCase):
    def load(self, **overrides):
        job = {
            "toolchain": "t",
            "version": "4.36.0",
            "commit": COMMIT,
            "targets": [],
            "jobs": 1,
            "lean_patch": None,
            "stage": 1,
        }
        job.update(overrides)
        with tempfile.TemporaryDirectory() as raw:
            path = Path(raw) / "job.json"
            path.write_text(json.dumps(job), encoding="utf-8")
            return inner.load_job(path)

    def test_lean_patch_string_and_null_load(self) -> None:
        self.assertEqual(
            self.load(lean_patch="/job/lean.patch").lean_patch, "/job/lean.patch"
        )
        self.assertIsNone(self.load(lean_patch=None).lean_patch)

    def test_other_types_are_refused(self) -> None:
        for bad in (
            1,
            True,
            ["x"],
            {"a": 1},
            "",
            "/job/../etc/passwd",
            "/etc/passwd",
            "/job/other.patch",
            "/work/lean.patch",
            "lean.patch",
            "/work/lean.patch/",
        ):
            with (
                self.subTest(bad=bad),
                self.assertRaisesRegex(inner.StepError, "lean_patch"),
            ):
                self.load(lean_patch=bad)

    def test_missing_key_is_refused(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            path = Path(raw) / "job.json"
            path.write_text(
                json.dumps(
                    {
                        "toolchain": "t",
                        "version": "v",
                        "commit": "c",
                        "targets": [],
                        "jobs": 1,
                        "stage": 1,
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(inner.StepError, "lean_patch"):
                inner.load_job(path)


class JobStageLoadTests(unittest.TestCase):
    """The stage key: required, integer 1 or 2, a bool or any other value refused."""

    def load(self, **overrides):
        job = {
            "toolchain": "t",
            "version": "4.36.0",
            "commit": COMMIT,
            "targets": [],
            "jobs": 1,
            "lean_patch": None,
            "stage": 1,
        }
        job.update(overrides)
        with tempfile.TemporaryDirectory() as raw:
            path = Path(raw) / "job.json"
            path.write_text(json.dumps(job), encoding="utf-8")
            return inner.load_job(path)

    def test_stage_one_and_two_load(self) -> None:
        self.assertEqual(self.load(stage=1).stage, 1)
        self.assertEqual(self.load(stage=2).stage, 2)

    def test_other_stages_are_refused(self) -> None:
        for bad in (3, 0, -1, True, False, "2", 1.0, None, [2]):
            with (
                self.subTest(bad=bad),
                self.assertRaisesRegex(inner.StepError, "stage"),
            ):
                self.load(stage=bad)

    def test_missing_stage_is_refused(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            path = Path(raw) / "job.json"
            path.write_text(
                json.dumps(
                    {
                        "toolchain": "t",
                        "version": "v",
                        "commit": "c",
                        "targets": [],
                        "jobs": 1,
                        "lean_patch": None,
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(inner.StepError, "stage"):
                inner.load_job(path)


class BuildStageTests(unittest.TestCase):
    """build_lean's make commands per stage; the cmake step is the same for both."""

    def argvs(self, stage: int, targets: tuple[str, ...]) -> list[list[str]]:
        layout = inner.Layout(work=Path("/w"))
        job = make_job(targets=targets, stage=stage)
        with mock.patch.object(inner, "run") as run:
            inner.build_lean(layout, job, {})
        return [call.args[1] for call in run.call_args_list]

    CMAKE: ClassVar[list[str]] = [
        "cmake",
        "--preset",
        "release",
        "-B",
        "build/release",
        "-DCMAKE_INSTALL_PREFIX=/w/prefix",
        "-DCMAKE_C_COMPILER=gcc",
        "-DCMAKE_CXX_COMPILER=g++",
    ]

    def test_stage1_with_targets(self) -> None:
        self.assertEqual(
            self.argvs(1, ("nanoda", "con-ron")),
            [
                self.CMAKE,
                ["make", "-C", "build/release", "-j7"],
                ["make", "-C", "build/release/stage1", "-j7", "nanoda", "con-ron"],
                ["make", "-C", "build/release", "install"],
            ],
        )

    def test_stage1_without_targets(self) -> None:
        self.assertEqual(
            self.argvs(1, ()),
            [
                self.CMAKE,
                ["make", "-C", "build/release", "-j7"],
                ["make", "-C", "build/release", "install"],
            ],
        )

    def test_stage2_with_targets(self) -> None:
        self.assertEqual(
            self.argvs(2, ("nanoda", "con-ron")),
            [
                self.CMAKE,
                ["make", "-C", "build/release", "-j7", "stage2"],
                ["make", "-C", "build/release/stage2", "-j7", "nanoda", "con-ron"],
                ["make", "-C", "build/release/stage2", "install"],
            ],
        )

    def test_stage2_without_targets(self) -> None:
        self.assertEqual(
            self.argvs(2, ()),
            [
                self.CMAKE,
                ["make", "-C", "build/release", "-j7", "stage2"],
                ["make", "-C", "build/release/stage2", "install"],
            ],
        )


class FetchAndMainTests(FakeToolCase):
    def make_clones(self, *names: str) -> None:
        for name in names:
            (self.inp / name).mkdir(parents=True)
            (self.inp / name / "Cargo.toml").write_text("[package]\n", encoding="utf-8")

    def test_fetch_reads_host_clones_under_in(self) -> None:
        self.make_clones("leangz", "lean4")
        inner.fetch(make_job("4.33.0", ()), self.layout)
        self.assertEqual(
            [(n, a) for n, _, _, a in self.calls()],
            [("cargo", f"fetch --locked --manifest-path {self.inp}/leangz/Cargo.toml")],
        )
        self.assertFalse((self.work / "src").exists())
        self.assertEqual([c for _, c, _, _ in self.calls()], [f"{self.inp}/leangz"])

    def test_fetch_for_v4360_adds_nanoda_and_con_ron(self) -> None:
        self.make_clones("leangz", "nanoda", "con-ron")
        inner.fetch(make_job("4.36.0"), self.layout)
        self.assertEqual(
            [a.rsplit(" ", 1)[1] for _, _, _, a in self.calls()],
            [f"{self.inp}/{n}/Cargo.toml" for n in ("leangz", "nanoda", "con-ron")],
        )
        self.assertEqual(
            [c for _, c, _, _ in self.calls()],
            [f"{self.inp}/{n}" for n in ("leangz", "nanoda", "con-ron")],
        )

    def test_fetch_missing_leangz_fails(self) -> None:
        with self.assertRaises(inner.StepError) as cm:
            inner.fetch(make_job("4.33.0", ()), self.layout)
        self.assertIn("fetch", str(cm.exception))
        self.assertIn("leangz", str(cm.exception))
        self.assertEqual(self.calls(), [])

    def test_fetch_missing_nanoda_fails_for_v4360_only(self) -> None:
        self.make_clones("leangz")
        inner.fetch(make_job("4.34.1", ()), self.layout)
        with self.assertRaises(inner.StepError) as cm:
            inner.fetch(make_job("4.36.0"), self.layout)
        self.assertIn("nanoda", str(cm.exception))

    def test_fetch_failure_names_the_step(self) -> None:
        self.make_clones("leangz")
        write_exec(self.bin / "cargo", "#!/bin/sh\nexit 4\n")
        with self.assertRaises(inner.StepError) as cm:
            inner.fetch(make_job("4.33.0", ()), self.layout)
        self.assertEqual(str(cm.exception), "fetch: exited 4")

    def test_fetch_env_has_cargo_home_and_no_git_variables(self) -> None:
        self.make_clones("leangz")
        write_exec(self.bin / "cargo", LOGGER + 'env > "$FAKE_LOG.env"\n')
        git_vars = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
        with mock.patch.dict(os.environ, dict.fromkeys(git_vars, "x")):
            inner.fetch(make_job("4.33.0", ()), self.layout)
        env = dict(
            line.split("=", 1)
            for line in Path(f"{self.log}.env").read_text(encoding="utf-8").splitlines()
            if "=" in line
        )
        self.assertEqual(env["CARGO_HOME"], str(self.cargo))
        self.assertEqual(set(env) & set(git_vars), set())

    def write_job(self, **overrides: object) -> Path:
        job = {
            "toolchain": "leanprover/lean4:v4.33.0",
            "version": "4.33.0",
            "commit": COMMIT,
            "targets": [],
            "externals": {},
            "jobs": 2,
            "lean_patch": None,
            "stage": 1,
        }
        job.update(overrides)
        path = self.tmp / "job.json"
        path.write_text(json.dumps(job), encoding="utf-8")
        return path

    def test_main_fetch_mode(self) -> None:
        self.make_clones("leangz")
        self.assertEqual(inner.main(["fetch", str(self.write_job())], self.layout), 0)
        self.assertEqual(len(self.calls()), 1)

    def test_main_build_mode_returns_one_on_step_error(self) -> None:
        for name in ("lean4", "leangz"):
            (self.inp / name).mkdir()
        with mock.patch.dict(os.environ, {"FAKE_CMAKE_RC": "5"}):
            self.assertEqual(
                inner.main(["build", str(self.write_job())], self.layout), 1
            )

    def test_main_rejects_bad_usage_and_bad_job(self) -> None:
        self.assertEqual(inner.main(["build"], self.layout), 2)
        self.assertEqual(inner.main(["wipe", str(self.write_job())], self.layout), 2)
        self.assertEqual(
            inner.main(["build", str(self.write_job(jobs=0))], self.layout), 1
        )
        self.assertEqual(
            inner.main(["build", str(self.write_job(targets="x"))], self.layout), 1
        )
        self.assertEqual(
            inner.main(["build", str(self.tmp / "missing.json")], self.layout), 1
        )


class PathWithoutTests(unittest.TestCase):
    def test_drops_directories_holding_lake_or_elan(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            tmp = Path(raw)
            write_exec(tmp / "a" / "lake", "#!/bin/sh\n")
            write_exec(tmp / "b" / "elan", "#!/bin/sh\n")
            (tmp / "c").mkdir()
            joined = os.pathsep.join(str(tmp / n) for n in "abc")
            self.assertEqual(inner.path_without_lake(joined), str(tmp / "c"))


if __name__ == "__main__":
    unittest.main()
