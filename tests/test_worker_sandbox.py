"""Tests of worker/sandbox.py: the bwrap argv (R16), the runner (R17, R15), the
allow-listed tar unpack, the R29 self-test and the sandbox-probe support.

The sandbox tests run the real /usr/bin/bwrap on this host. Without bwrap they skip
with the remedy named, except under CI, where a missing bwrap is a failure.
"""

import contextlib
import dataclasses
import gc
import io
import itertools
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from worker import sandbox

BWRAP = Path("/usr/bin/bwrap")
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
MIB = 1024 * 1024
SANDBOX_BASH = ["/usr/bin/bash", "-c"]


def _toolchain() -> Path:
    """The toolchain directory `lean` resolves to, as the worker computes it."""
    out = subprocess.run(
        ["lean", "--print-prefix"],
        capture_output=True,
        text=True,
        check=True,
        timeout=60,
    )
    return Path(out.stdout.strip())


def _lean_path() -> str:
    env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
    out = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        capture_output=True,
        text=True,
        check=True,
        cwd=REPO_ROOT,
        env=env,
        timeout=120,
    )
    return out.stdout.strip()


def _require_bwrap() -> None:
    if BWRAP.exists():
        return
    if "CI" in os.environ:
        raise AssertionError("/usr/bin/bwrap is absent and CI is set")
    raise unittest.SkipTest("/usr/bin/bwrap is absent: install the bubblewrap package")


class SandboxCase(unittest.TestCase):
    """Common fixture: a toolchain, the checkout and a base environment."""

    @classmethod
    def setUpClass(cls) -> None:
        _require_bwrap()
        cls.toolchain = _toolchain()
        cls.checkout = REPO_ROOT
        cls.env = {
            "LEAN_SYSROOT": str(cls.toolchain),
            "LEAN_PATH": _lean_path(),
            "LEAN_SRC_PATH": str(REPO_ROOT),
            "PATH": f"{cls.toolchain}/bin:/usr/bin",
        }

    @property
    def host(self) -> "sandbox.Host":
        return sandbox.Host(self.toolchain, self.checkout)

    def sh(self, script: str, timeout_s: float = 60) -> "sandbox.RunResult":
        step = sandbox.Step([], self.env, [*SANDBOX_BASH, script])
        return sandbox.run(sandbox.bwrap_argv(self.host, step), timeout_s)


class ArgvTest(unittest.TestCase):
    def test_exact_argv(self) -> None:
        tc, co = Path("/tc"), Path("/co")
        env = {
            "PATH": "/tc/bin:/usr/bin",
            "LEAN_SRC_PATH": "/src",
            "LEAN_PATH": "/built",
            "LEAN_SYSROOT": "/tc",
        }
        got = sandbox.bwrap_argv(
            sandbox.Host(tc, co),
            sandbox.Step([Path("/in/a"), Path("/in/b")], env, ["lean", "x"]),
        )
        want = [
            "/usr/bin/bwrap", "--clearenv", "--unshare-all", "--new-session",
            "--die-with-parent", "--ro-bind", "/usr", "/usr", "--symlink", "usr/lib64",
            "/lib64", "--size", "67108864", "--tmpfs", "/home",
            "--ro-bind", "/tc", "/tc", "--ro-bind", "/co", "/co",
            "--size", "67108864", "--tmpfs", "/run",
            "--size", "536870912", "--tmpfs", "/tmp",
            "--proc", "/proc", "--dev", "/dev",
            "--size", "1048576", "--tmpfs", "/dev/shm",
            "--ro-bind", "/in/a", "/in/a", "--ro-bind", "/in/b", "/in/b",
            "--remount-ro", "/dev", "--remount-ro", "/",
            "--setenv", "LEAN_SYSROOT", "/tc", "--setenv", "LEAN_PATH", "/built",
            "--setenv", "LEAN_SRC_PATH", "/src", "--setenv", "PATH", "/tc/bin:/usr/bin",
            "lean", "x",
        ]  # fmt: skip
        self.assertEqual(got, want)

    def test_no_writable_bind(self) -> None:
        argv = sandbox.bwrap_argv(_HOST, sandbox.Step([], _ENV, ["true"]))
        for flag in (
            "--bind",
            "--bind-try",
            "--dev-bind",
            "--overlay-src",
            "--rw-overlay",
        ):
            self.assertNotIn(flag, argv)

    def test_bwrap_path_is_injectable(self) -> None:
        host = sandbox.Host(Path("/tc"), Path("/co"), bwrap="/bin/false")
        argv = sandbox.bwrap_argv(host, sandbox.Step([], _ENV, ["true"]))
        self.assertEqual(argv[0], "/bin/false")

    def test_missing_env_key_is_refused(self) -> None:
        with self.assertRaises(ValueError):
            sandbox.bwrap_argv(_HOST, sandbox.Step([], {"PATH": "/x"}, ["true"]))

    def test_extra_env_key_is_refused(self) -> None:
        with self.assertRaises(ValueError):
            sandbox.bwrap_argv(
                _HOST, sandbox.Step([], {**_ENV, "HOME": "/h"}, ["true"])
            )


_HOST = sandbox.Host(Path("/tc"), Path("/co"))
_ENV = {
    "LEAN_SYSROOT": "/tc",
    "LEAN_PATH": "/b",
    "LEAN_SRC_PATH": "/s",
    "PATH": "/usr/bin",
}


class MountTest(SandboxCase):
    def test_writes_to_read_only_mounts_fail(self) -> None:
        for path in ("/", "/dev", "/usr", str(self.toolchain), str(self.checkout)):
            with self.subTest(path=path):
                r = self.sh(f"touch {path}/x")
                self.assertNotEqual(r.rc, 0)

    def test_dev_shm_write_past_the_cap_fails(self) -> None:
        self.assertEqual(self.sh("head -c 524288 /dev/zero > /dev/shm/a").rc, 0)
        r = self.sh("head -c 2097152 /dev/zero > /dev/shm/a")
        self.assertNotEqual(r.rc, 0)

    def test_tmp_home_run_are_writable_within_size(self) -> None:
        for path in ("/tmp", "/home", "/run"):
            with self.subTest(path=path):
                r = self.sh(f"head -c 1048576 /dev/zero > {path}/a && test -s {path}/a")
                self.assertEqual(r.rc, 0, r.stderr)

    def test_home_cap_is_64_mib(self) -> None:
        r = self.sh("head -c 100000000 /dev/zero > /home/a")
        self.assertNotEqual(r.rc, 0)

    def test_host_path_is_not_visible_or_writable(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            marker = Path(d) / "marker"
            r = self.sh(f"mkdir -p {d} && touch {marker}")
            self.assertFalse(marker.exists(), r.stderr)

    def test_environment_is_cleared(self) -> None:
        r = self.sh("printf '%s' \"${HOME-unset}|${USER-unset}|$LEAN_SYSROOT\"")
        self.assertEqual(r.stdout.decode(), f"unset|unset|{self.toolchain}")


class RunTest(SandboxCase):
    def test_returns_rc_stdout_stderr(self) -> None:
        r = self.sh("printf out; printf err >&2; exit 3")
        self.assertEqual((r.rc, r.stdout, r.stderr), (3, b"out", b"err"))
        self.assertFalse(r.timed_out)
        self.assertFalse(r.cancelled)

    def test_fsize_limit_stops_a_256_mib_file(self) -> None:
        under = self.sh("dd if=/dev/zero of=/tmp/f bs=1M count=200 status=none")
        self.assertEqual(under.rc, 0, under.stderr)
        over = self.sh("dd if=/dev/zero of=/tmp/f bs=1M count=300 status=none")
        self.assertNotEqual(over.rc, 0)

    def test_stdout_cap_kills_and_flags(self) -> None:
        r = sandbox.run(["/usr/bin/yes"], 60, stdout_cap=MIB)
        self.assertTrue(r.stdout_overflow)
        self.assertEqual(len(r.stdout), MIB + 1, "one byte past the cap is kept")
        self.assertNotIn(r.rc, (0,))

    def test_stderr_past_the_keep_limit_is_flagged_and_cut(self) -> None:
        script = ["/usr/bin/bash", "-c", "head -c 5000 /dev/zero >&2"]
        with mock.patch.object(sandbox, "STDERR_KEEP", 1000):
            over = sandbox.run(script, 60)
        self.assertTrue(over.stderr_overflow)
        self.assertEqual(len(over.stderr), 1000)
        self.assertFalse(over.stdout_overflow)

    def test_stderr_at_the_keep_limit_is_not_flagged(self) -> None:
        script = ["/usr/bin/bash", "-c", "head -c 1000 /dev/zero >&2"]
        with mock.patch.object(sandbox, "STDERR_KEEP", 1000):
            res = sandbox.run(script, 60)
        self.assertFalse(res.stderr_overflow)
        self.assertEqual(len(res.stderr), 1000)

    def test_overflowed_stream_is_refused_by_unpack(self) -> None:
        member = tarfile.TarInfo("Euclid/Basic.olean")
        member.size = 0
        valid = member.tobuf(tarfile.USTAR_FORMAT) + b"\0" * 1024
        cap = len(valid)
        r = sandbox.run(
            ["/usr/bin/bash", "-c", "exec /usr/bin/yes"], 60, stdout_cap=cap
        )
        self.assertTrue(r.stdout_overflow)
        with (
            mock.patch.object(sandbox, "STREAM_CAP", cap),
            tempfile.TemporaryDirectory() as d,
            self.assertRaises(sandbox.UnpackRefused),
        ):
            sandbox.unpack(r.stdout, "Euclid/Basic", Path(d), sandbox.UnpackBudget())

    def test_cap_constants_are_pinned(self) -> None:
        self.assertEqual(sandbox.STDOUT_CAP, 536870912)
        self.assertEqual(sandbox.STREAM_CAP, 536870912)
        self.assertEqual(sandbox.CANDIDATE_BYTES_CAP, 1073741824)
        self.assertEqual(sandbox.CANDIDATE_FILES_CAP, 512)
        self.assertEqual(sandbox.FSIZE_LIMIT, 268435456)

    def test_timeout_holds_when_a_host_descendant_keeps_the_pipe(self) -> None:
        started = time.monotonic()
        r = sandbox.run(
            ["/usr/bin/bash", "-c", "exec -a rq6holder sleep 15 & exit 0"], 2
        )
        self.assertLess(time.monotonic() - started, 8, r)

    @staticmethod
    def _survivors(marker: str) -> str:
        # -x: the whole command line is `<marker> 30`, which the bash -c text is not.
        pg = subprocess.run(
            ["pgrep", "-f", "-x", f"{marker} 30"],
            capture_output=True,
            text=True,
            check=False,
        )
        return pg.stdout.strip()

    def test_timeout_kills_and_leaves_no_survivor(self) -> None:
        marker = f"sbx-survivor-{os.getpid()}-{time.monotonic_ns()}"
        live: list[str] = []
        timer = threading.Timer(0.5, lambda: live.append(self._survivors(marker)))
        timer.start()
        self.addCleanup(timer.cancel)
        started = time.monotonic()
        r = self.sh(
            f"setsid bash -c 'exec -a {marker} sleep 30' & sleep 30", timeout_s=1
        )
        elapsed = time.monotonic() - started
        timer.join()
        self.assertTrue(r.timed_out)
        self.assertFalse(r.cancelled)
        self.assertLess(elapsed, 10)
        self.assertNotEqual(live, [""], "the setsid process was never seen alive")
        self.assertEqual(len(live), 1)
        deadline = time.monotonic() + 2
        while self._survivors(marker) and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertEqual(self._survivors(marker), "")

    def test_cancel_through_the_event(self) -> None:
        cancel = threading.Event()
        argv = sandbox.bwrap_argv(
            self.host, sandbox.Step([], self.env, [*SANDBOX_BASH, "sleep 30"])
        )
        timer = threading.Timer(0.5, cancel.set)
        timer.start()
        self.addCleanup(timer.cancel)
        started = time.monotonic()
        r = sandbox.run(argv, 60, cancel)
        self.assertTrue(r.cancelled)
        self.assertFalse(r.timed_out)
        self.assertLess(time.monotonic() - started, 10)

    def test_preset_cancel_kills_immediately(self) -> None:
        cancel = threading.Event()
        cancel.set()
        r = sandbox.run(["/usr/bin/sleep", "30"], 60, cancel)
        self.assertTrue(r.cancelled)


def _tar(
    members: list[tuple[str, bytes]], extra: list[tarfile.TarInfo] | None = None
) -> bytes:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as tf:
        for name, data in members:
            info = tarfile.TarInfo(name)
            info.size = len(data)
            tf.addfile(info, io.BytesIO(data))
        for info in extra or []:
            tf.addfile(info)
    return buf.getvalue()


def _link(name: str, kind: bytes, target: str) -> tarfile.TarInfo:
    info = tarfile.TarInfo(name)
    info.type = kind
    info.linkname = target
    return info


class UnpackTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dest = Path(tmp.name)
        self.budget = sandbox.UnpackBudget()

    def unpack(self, stream: bytes, module: str = "Euclid/Basic") -> list[Path]:
        return sandbox.unpack(stream, module, self.dest, self.budget)

    def refused(self, stream: bytes, module: str = "Euclid/Basic") -> str:
        with self.assertRaises(sandbox.UnpackRefused) as cm:
            self.unpack(stream, module)
        self.assertEqual(
            list(self.dest.rglob("*")), [], "a refused stream must leave no file"
        )
        return cm.exception.reason

    def test_valid_unpack_writes_every_allowed_suffix(self) -> None:
        names = [
            f"Euclid/Basic{s}"
            for s in (
                ".olean",
                ".olean.private",
                ".olean.server",
                ".ilean",
                ".ir",
                ".ir.sig",
                ".c",
            )
        ]
        got = self.unpack(_tar([(n, n.encode()) for n in names]))
        self.assertEqual(sorted(got), sorted(self.dest / n for n in names))
        for n in names:
            self.assertEqual((self.dest / n).read_bytes(), n.encode())
            self.assertTrue((self.dest / n).is_file())
        self.assertEqual(self.budget.files, 7)
        self.assertEqual(self.budget.bytes, sum(len(n) for n in names))

    def test_empty_stream_is_valid(self) -> None:
        self.assertEqual(self.unpack(_tar([])), [])

    def test_symlink_refused(self) -> None:
        self.refused(
            _tar([], [_link("Euclid/Basic.olean", tarfile.SYMTYPE, "/etc/passwd")])
        )

    def test_hardlink_refused(self) -> None:
        self.refused(_tar([], [_link("Euclid/Basic.olean", tarfile.LNKTYPE, "x")]))

    def test_device_and_fifo_refused(self) -> None:
        for kind in (tarfile.CHRTYPE, tarfile.BLKTYPE, tarfile.FIFOTYPE):
            with self.subTest(kind=kind):
                self.refused(_tar([], [_link("Euclid/Basic.olean", kind, "")]))

    def test_directory_member_refused(self) -> None:
        self.refused(_tar([], [_link("Euclid", tarfile.DIRTYPE, "")]))

    def test_dotdot_refused(self) -> None:
        self.refused(_tar([("../Euclid/Basic.olean", b"x")]))
        self.refused(_tar([("Euclid/../Euclid/Basic.olean", b"x")]))

    def test_absolute_path_refused(self) -> None:
        self.refused(_tar([("/Euclid/Basic.olean", b"x")]))

    def test_other_module_refused(self) -> None:
        self.assertIn(
            "Mathlib/X.olean", self.refused(_tar([("Mathlib/X.olean", b"x")]))
        )

    def test_other_suffix_refused(self) -> None:
        self.refused(_tar([("Euclid/Basic.lean", b"x")]))
        self.refused(_tar([("Euclid/Basic.olean.bak", b"x")]))
        self.refused(_tar([("Euclid/Basic", b"x")]))

    def test_dot_slash_prefix_refused(self) -> None:
        self.refused(_tar([("./Euclid/Basic.olean", b"x")]))

    def test_overwrite_of_an_existing_file_refused(self) -> None:
        self.unpack(_tar([("Euclid/Basic.olean", b"first")]))
        with self.assertRaises(sandbox.UnpackRefused):
            self.unpack(_tar([("Euclid/Basic.olean", b"second")]))
        self.assertEqual((self.dest / "Euclid/Basic.olean").read_bytes(), b"first")

    def test_overwrite_through_a_planted_symlink_refused(self) -> None:
        (self.dest / "Euclid").mkdir()
        outside = self.dest / "outside"
        (self.dest / "Euclid/Basic.olean").symlink_to(outside)
        with self.assertRaises(sandbox.UnpackRefused):
            self.unpack(_tar([("Euclid/Basic.olean", b"x")]))
        self.assertFalse(outside.exists())

    def test_duplicate_member_in_one_stream_refused(self) -> None:
        reason = self.refused(
            _tar([("Euclid/Basic.olean", b"a"), ("Euclid/Basic.olean", b"b")])
        )
        self.assertIn("appears twice", reason)

    def test_stream_over_cap_refused(self) -> None:
        with self.assertRaises(sandbox.UnpackRefused):
            self.unpack(b"\0" * (sandbox.STREAM_CAP + 1))

    def test_stream_at_cap_is_not_refused_for_size(self) -> None:
        # An all-zero stream at the cap is a valid empty archive: size alone is not refused.
        self.assertEqual(self.unpack(b"\0" * sandbox.STREAM_CAP), [])

    def test_garbage_stream_refused(self) -> None:
        self.refused(b"this is not a tar archive" * 100)

    def test_candidate_byte_total_cap_is_shared_across_builds(self) -> None:
        self.budget.bytes = sandbox.CANDIDATE_BYTES_CAP - 3
        self.refused(_tar([("Euclid/Basic.olean", b"abcd")]))
        self.assertEqual(self.budget.bytes, sandbox.CANDIDATE_BYTES_CAP - 3)
        self.unpack(_tar([("Euclid/Basic.olean", b"abc")]))
        self.assertEqual(self.budget.bytes, sandbox.CANDIDATE_BYTES_CAP)

    def test_candidate_file_cap_is_shared_across_builds(self) -> None:
        self.budget.files = sandbox.CANDIDATE_FILES_CAP - 1
        self.refused(_tar([("Euclid/Basic.olean", b"a"), ("Euclid/Basic.ilean", b"b")]))
        self.unpack(_tar([("Euclid/Basic.olean", b"a")]))
        self.assertEqual(self.budget.files, sandbox.CANDIDATE_FILES_CAP)

    def test_member_header_size_counts_not_stream_length(self) -> None:
        big = tarfile.TarInfo("Euclid/Basic.olean")
        big.size = sandbox.CANDIDATE_BYTES_CAP + 1
        stream = big.tobuf(tarfile.PAX_FORMAT) + b"\0" * 1024  # short data, header lies
        with self.assertRaises(sandbox.UnpackRefused):
            self.unpack(stream)
        self.assertEqual(list(self.dest.rglob("*")), [])

    def test_invalid_module_path_refused(self) -> None:
        for bad in ("../X", "/X", "X/../Y", ""):
            with self.subTest(bad=bad), self.assertRaises(sandbox.UnpackRefused):
                self.unpack(_tar([]), bad)


class DestLockMapTest(unittest.TestCase):
    def test_the_lock_map_does_not_keep_finished_destinations(self) -> None:
        stream = _tar([("Euclid/Basic.olean", b"x")])
        for _ in range(25):
            with tempfile.TemporaryDirectory() as tmp:
                sandbox.unpack(
                    stream, "Euclid/Basic", Path(tmp), sandbox.UnpackBudget()
                )
        gc.collect()
        self.assertEqual(len(sandbox._DEST_LOCKS), 0)

    def test_the_same_destination_gets_one_lock_while_it_is_held(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            first = sandbox._dest_lock(Path(tmp))
            self.assertIs(sandbox._dest_lock(Path(tmp)), first)


class UnpackHardeningTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dest = Path(tmp.name)

    def test_concurrent_unpacks_cannot_jointly_pass_the_byte_cap(self) -> None:
        budget = sandbox.UnpackBudget()
        budget.bytes = sandbox.CANDIDATE_BYTES_CAP - 10
        results: list[bool] = []
        barrier = threading.Barrier(8)

        def go(i: int) -> None:
            dest = self.dest / str(i)
            dest.mkdir()
            stream = _tar([("Euclid/Basic.olean", b"x" * 4)])
            barrier.wait()
            try:
                sandbox.unpack(stream, "Euclid/Basic", dest, budget)
                results.append(True)
            except sandbox.UnpackRefused:
                results.append(False)

        threads = [threading.Thread(target=go, args=(i,)) for i in range(8)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(results.count(True), 2)
        self.assertEqual(budget.bytes, sandbox.CANDIDATE_BYTES_CAP - 2)
        self.assertEqual(budget.files, 2)

    def test_truncated_member_leaves_nothing_and_releases_the_budget(self) -> None:
        info = tarfile.TarInfo("Euclid/Basic.olean")
        info.size = 10_000
        stream = info.tobuf(tarfile.USTAR_FORMAT) + b"A" * 1000
        budget = sandbox.UnpackBudget()
        with self.assertRaises(sandbox.UnpackRefused):
            sandbox.unpack(stream, "Euclid/Basic", self.dest, budget)
        self.assertEqual(list(self.dest.rglob("*")), [])
        self.assertEqual((budget.bytes, budget.files), (0, 0))

    def test_second_member_truncated_removes_the_first(self) -> None:
        first = tarfile.TarInfo("Euclid/Basic.olean")
        first.size = 3
        second = tarfile.TarInfo("Euclid/Basic.ilean")
        second.size = 5000
        stream = (
            first.tobuf(tarfile.USTAR_FORMAT)
            + b"abc".ljust(512, b"\0")
            + second.tobuf(tarfile.USTAR_FORMAT)
            + b"B" * 700
        )
        with self.assertRaises(sandbox.UnpackRefused):
            sandbox.unpack(stream, "Euclid/Basic", self.dest, sandbox.UnpackBudget())
        self.assertEqual(list(self.dest.rglob("*")), [])

    def test_refusal_keeps_preexisting_empty_directories(self) -> None:
        (self.dest / "Keep" / "Me").mkdir(parents=True)
        with self.assertRaises(sandbox.UnpackRefused):
            sandbox.unpack(
                _tar([("Euclid/Basic.olean", b"a"), ("Mathlib/X.olean", b"b")]),
                "Euclid/Basic",
                self.dest,
                sandbox.UnpackBudget(),
            )
        self.assertTrue((self.dest / "Keep" / "Me").is_dir())

    def test_failed_copy_removes_directories_this_call_made(self) -> None:
        info = tarfile.TarInfo("A/B/C.olean")
        info.size = 10_000
        stream = info.tobuf(tarfile.USTAR_FORMAT) + b"A" * 1000
        with self.assertRaises(sandbox.UnpackRefused):
            sandbox.unpack(stream, "A/B/C", self.dest, sandbox.UnpackBudget())
        self.assertEqual(list(self.dest.rglob("*")), [])

    def test_symlinked_parent_resolving_outside_is_refused(self) -> None:
        outside = self.dest / "outside"
        outside.mkdir()
        dest = self.dest / "dest"
        dest.mkdir()
        (dest / "Euclid").symlink_to(outside)
        budget = sandbox.UnpackBudget()
        with self.assertRaises(sandbox.UnpackRefused):
            sandbox.unpack(
                _tar([("Euclid/Basic.olean", b"x")]),
                "Euclid/Basic",
                dest,
                budget,
            )
        self.assertEqual(list(outside.iterdir()), [])
        # The refusal comes after budget.reserve, so this pins the release.
        self.assertEqual((budget.bytes, budget.files), (0, 0))

    def test_refused_unpack_cannot_remove_a_directory_a_peer_relies_on(self) -> None:
        """A makes Euclid/ and is then refused; B saw Euclid/ exist and must still write."""
        stream_a = _tar([("Euclid/Basic.olean", b"x")])
        a_made, b_saw, a_done = threading.Event(), threading.Event(), threading.Event()
        real = sandbox._make_parents

        def hooked(parent: Path, created: list[Path]) -> None:
            real(parent, created)
            if threading.current_thread().name == "A":
                a_made.set()
                b_saw.wait(1)  # with the per-dest lock B cannot get here: time out
            else:
                b_saw.set()
                a_done.wait(1)

        errors: list[str] = []

        def run_a() -> None:
            with contextlib.suppress(sandbox.UnpackRefused):
                sandbox.unpack(
                    stream_a, "Euclid/Basic", self.dest, sandbox.UnpackBudget()
                )
            a_done.set()

        def run_b() -> None:
            a_made.wait(2)
            try:
                sandbox.unpack(
                    _tar([("Euclid/Other.olean", b"x")]),
                    "Euclid/Other",
                    self.dest,
                    sandbox.UnpackBudget(),
                )
            except sandbox.UnpackRefused as exc:
                errors.append(exc.reason)

        real_copy = shutil.copyfileobj

        def copy(src: io.IOBase, dst: io.IOBase, length: int = 0) -> None:
            if threading.current_thread().name == "A":
                raise OSError("disk full")  # A is refused after making Euclid/
            real_copy(src, dst, length)  # type: ignore[arg-type]

        with (
            mock.patch.object(sandbox, "_make_parents", hooked),
            mock.patch.object(sandbox.shutil, "copyfileobj", copy),
        ):
            ta = threading.Thread(target=run_a, name="A")
            tb = threading.Thread(target=run_b, name="B")
            ta.start()
            tb.start()
            ta.join()
            tb.join()
        self.assertEqual(errors, [])
        self.assertEqual((self.dest / "Euclid" / "Other.olean").read_bytes(), b"x")

    def test_write_failure_is_reported_as_such(self) -> None:
        with (
            mock.patch.object(
                sandbox.shutil, "copyfileobj", side_effect=OSError("disk full")
            ),
            self.assertRaises(sandbox.UnpackRefused) as cm,
        ):
            sandbox.unpack(
                _tar([("Euclid/Basic.olean", b"x")]),
                "Euclid/Basic",
                self.dest,
                sandbox.UnpackBudget(),
            )
        self.assertIn("write failed: disk full", cm.exception.reason)
        self.assertEqual(list(self.dest.rglob("*")), [])

    def test_reason_names_the_module(self) -> None:
        with self.assertRaises(sandbox.UnpackRefused) as cm:
            sandbox.unpack(
                _tar([("Mathlib/X.olean", b"x")]),
                "Euclid/Basic",
                self.dest,
                sandbox.UnpackBudget(),
            )
        self.assertIn("Euclid/Basic", cm.exception.reason)


class SelfTestTest(SandboxCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.state = Path(tmp.name)

    def self_test(
        self,
        bwrap: str = sandbox.BWRAP,
        argv_builder: sandbox.ArgvBuilder | None = None,
    ) -> tuple[bool, str]:
        host = sandbox.Host(self.toolchain, self.checkout, bwrap)
        return sandbox.self_test(self.state, host, self.env, argv_builder)

    def test_true_on_this_host(self) -> None:
        ok, detail = self.self_test()
        self.assertTrue(ok, detail)
        self.assertEqual(detail, "")
        self.assertEqual(sorted(p.name for p in self.state.iterdir()), [])

    def test_false_when_bwrap_is_false(self) -> None:
        ok, detail = self.self_test(bwrap="/bin/false")
        self.assertFalse(ok)
        self.assertIn("canary step did not run", detail)

    def test_false_when_bwrap_is_absent(self) -> None:
        ok, detail = self.self_test(bwrap="/nonexistent/bwrap")
        self.assertFalse(ok)
        self.assertNotEqual(detail, "")

    def test_false_when_the_canary_write_succeeds(self) -> None:
        def unsandboxed(host: sandbox.Host, step: sandbox.Step) -> list[str]:
            return step.cmd

        # A scratch checkout: the unsandboxed canary script writes under it.
        scratch = self.state / "scratch-checkout"
        scratch.mkdir()
        ok, detail = sandbox.self_test(
            self.state,
            sandbox.Host(self.toolchain, scratch),
            self.env,
            argv_builder=unsandboxed,
        )
        self.assertFalse(ok)
        self.assertIn("canary", detail)

    def test_false_when_the_control_write_fails(self) -> None:
        ok, detail = sandbox.self_test(
            self.state / "missing" / "deeper" / "x", self.host, self.env
        )
        self.assertFalse(ok)
        self.assertIn("control", detail)

    def test_control_write_comes_before_the_first_sandboxed_step(self) -> None:
        seen: list[bool] = []

        def spy(host: sandbox.Host, step: sandbox.Step) -> list[str]:
            seen.append(
                any(p.name.startswith("control-") for p in self.state.iterdir())
            )
            return sandbox.bwrap_argv(host, step)

        ok, detail = self.self_test(argv_builder=spy)
        self.assertTrue(ok, detail)
        self.assertEqual(len(seen), 3, "canary, build and replay steps")
        self.assertTrue(all(seen))

    def test_canary_with_state_dir_outside_tmp(self) -> None:
        # /var/tmp is under no sandbox tmpfs, like systemd's /var/lib/<name> StateDirectory.
        state = Path(tempfile.mkdtemp(dir="/var/tmp", prefix="selftest-state-"))
        self.addCleanup(shutil.rmtree, state, ignore_errors=True)
        ok, detail = sandbox.self_test(state, self.host, self.env)
        self.assertTrue(ok, detail)
        self.assertEqual(list(state.iterdir()), [])

    def test_old_order_fails_with_state_outside_a_tmpfs(self) -> None:
        """Inputs bound after --remount-ro / cannot get their mount points made."""
        state = Path(tempfile.mkdtemp(dir="/var/tmp", prefix="selftest-state-"))
        self.addCleanup(shutil.rmtree, state, ignore_errors=True)

        def old_order(host: sandbox.Host, step: sandbox.Step) -> list[str]:
            argv = sandbox.bwrap_argv(host, step)
            tail = argv.index("--remount-ro")
            first_input = argv.index("--ro-bind", argv.index("/dev/shm"))
            last_input = tail - 1
            moved = argv[first_input : last_input + 1]
            return [
                *argv[:first_input],
                *argv[tail : tail + 4],
                *moved,
                *argv[tail + 4 :],
            ]

        ok, detail = sandbox.self_test(
            state, self.host, self.env, argv_builder=old_order
        )
        self.assertFalse(ok)
        self.assertIn("Read-only file system", detail)

    def _breaking(
        self, replacement: list[str] | None, env_patch: dict[str, str]
    ) -> sandbox.ArgvBuilder:
        """A builder that breaks only the replay step (the one running CheckProofs)."""

        def build(host: sandbox.Host, step: sandbox.Step) -> list[str]:
            if any("CheckProofs.lean" in c for c in step.cmd):
                step = dataclasses.replace(
                    step,
                    env={**step.env, **env_patch},
                    cmd=replacement if replacement is not None else step.cmd,
                )
            return sandbox.bwrap_argv(host, step)

        return build

    def test_false_when_replay_exits_nonzero_even_with_the_line(self) -> None:
        cmd = ["/usr/bin/bash", "-c", "echo replayed WorkerFixture.Main; exit 1"]
        ok, detail = self.self_test(argv_builder=self._breaking(cmd, {}))
        self.assertFalse(ok)
        self.assertIn("replay", detail)

    def test_false_when_replay_exits_zero_without_the_line(self) -> None:
        ok, detail = self.self_test(argv_builder=self._breaking(["/usr/bin/true"], {}))
        self.assertFalse(ok)
        self.assertIn("replay", detail)

    def test_false_when_replay_cannot_import_the_fixture(self) -> None:
        patch = {"LEAN_PATH": "/nonexistent"}
        ok, detail = self.self_test(argv_builder=self._breaking(None, patch))
        self.assertFalse(ok)
        self.assertIn("replay", detail)

    def _canary_printing(self, output: str) -> sandbox.ArgvBuilder:
        def build(host: sandbox.Host, step: sandbox.Step) -> list[str]:
            if "canary" in step.cmd:
                cmd = ["/usr/bin/bash", "-c", f"printf '{output}'"]
                step = dataclasses.replace(step, cmd=cmd)
            return sandbox.bwrap_argv(host, step)

        return build

    def test_false_when_a_checkout_write_succeeds(self) -> None:
        ok, detail = self.self_test(
            argv_builder=self._canary_printing("started 1 0 1 1")
        )
        self.assertFalse(ok)
        self.assertIn("must fail", detail)

    def test_false_when_an_input_write_succeeds(self) -> None:
        ok, detail = self.self_test(
            argv_builder=self._canary_printing("started 1 1 0 1")
        )
        self.assertFalse(ok)
        self.assertIn("must fail", detail)

    def test_false_when_the_root_write_succeeds(self) -> None:
        ok, detail = self.self_test(
            argv_builder=self._canary_printing("started 1 1 1 0")
        )
        self.assertFalse(ok)
        self.assertIn("must fail", detail)

    def test_false_when_the_canary_step_never_started(self) -> None:
        ok, detail = self.self_test(argv_builder=self._canary_printing("1 1 1 1 1"))
        self.assertFalse(ok)
        self.assertIn("did not run", detail)

    def test_false_on_an_invalid_env(self) -> None:
        ok, detail = sandbox.self_test(self.state, self.host, {"PATH": "/usr/bin"})
        self.assertFalse(ok)
        self.assertIn("env keys", detail)


class SelfTestBudgetTest(SandboxCase):
    """R29 (amended): one run has a total budget across its steps, and the fixture's
    known-good module, not an inline one, is what compiles and replays."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.state = Path(tmp.name)

    def test_the_default_budget_is_90_s(self) -> None:
        self.assertEqual(sandbox.Budget().total_s, 90.0)

    def test_a_run_already_over_budget_fails_before_its_first_step(self) -> None:
        ticks = iter([0.0, 100.0])
        budget = sandbox.Budget(90.0, lambda: next(ticks))
        ok, detail = sandbox.self_test(self.state, self.host, self.env, budget=budget)
        self.assertFalse(ok)
        self.assertIn("90 s budget before the canary step", detail)

    def test_a_run_that_overspends_across_steps_fails_at_the_next_step(self) -> None:
        now = [0.0]
        budget = sandbox.Budget(90.0, lambda: now[0])
        calls: list[int] = []

        def spend(host: sandbox.Host, step: sandbox.Step) -> list[str]:
            calls.append(1)
            if len(calls) == 2:  # the canary passed; the build step starts late
                now[0] += 100
            return sandbox.bwrap_argv(host, step)

        ok, detail = sandbox.self_test(
            self.state, self.host, self.env, argv_builder=spend, budget=budget
        )
        self.assertFalse(ok)
        self.assertIn("budget", detail)
        self.assertEqual(len(calls), 2)

    def test_a_step_that_hits_the_limit_is_a_failure_naming_the_budget(self) -> None:
        def sleeper(host: sandbox.Host, step: sandbox.Step) -> list[str]:
            return ["/usr/bin/sleep", "30"]

        started = time.monotonic()
        ok, detail = sandbox.self_test(
            self.state,
            self.host,
            self.env,
            argv_builder=sleeper,
            budget=sandbox.Budget(sandbox.KILL_RESERVE_S + 1),
        )
        self.assertFalse(ok)
        self.assertIn("21 s budget during the canary step", detail)
        # The step's limit is the 1 s left after the reserve, not a fixed larger one.
        self.assertLess(time.monotonic() - started, 5)

    def test_every_step_is_limited_to_what_is_left_less_the_kill_reserve(self) -> None:
        limits: list[float] = []

        def stub(argv: list[str], timeout_s: float, *_a: object) -> sandbox.RunResult:
            limits.append(timeout_s)
            if len(limits) == 1:  # the canary passes, so the compile step runs too
                return sandbox.RunResult(0, b"started 1 1 1 1", b"")
            return sandbox.RunResult(1, b"", b"stub")

        # The clock reads 0 at construction, then 10, 20 at each step's start: 80 and
        # 70 s are left, less the 20 s reserve (two 5 s joins for each of two pipes).
        ticks = itertools.count(0, 10)
        budget = sandbox.Budget(90.0, lambda: float(next(ticks)))
        with mock.patch.object(sandbox, "run", stub):
            sandbox.self_test(self.state, self.host, self.env, budget=budget)
        self.assertEqual(limits, [60.0, 50.0])

    def test_a_step_with_no_time_beyond_the_kill_reserve_is_refused(self) -> None:
        def never(*_a: object) -> sandbox.RunResult:
            raise AssertionError("the step ran")

        budget = sandbox.Budget(sandbox.KILL_RESERVE_S, lambda: 0.0)
        with mock.patch.object(sandbox, "run", never):
            ok, detail = sandbox.self_test(
                self.state, self.host, self.env, budget=budget
            )
        self.assertFalse(ok)
        self.assertIn("budget before the canary step", detail)

    def test_a_fixture_whose_sorry_survives_the_splice_is_refused(self) -> None:
        scratch = self.state / "scratch-checkout"
        main = scratch / sandbox.FIXTURE_DIR / "WorkerFixture" / "Main.lean"
        main.parent.mkdir(parents=True)
        main.write_text(
            "theorem headline : ∀ n : Nat, n + 0 = n := by\n  sorry\n",
            encoding="utf-8",
        )
        host = sandbox.Host(self.toolchain, scratch)
        ok, detail = sandbox.self_test(self.state, host, self.env)
        self.assertFalse(ok)
        self.assertIn("still has a sorry", detail)

    def test_the_compile_gets_the_known_good_body_and_the_tree_is_untouched(
        self,
    ) -> None:
        fixture = self.checkout / sandbox.FIXTURE_DIR / "WorkerFixture" / "Main.lean"
        before = fixture.read_bytes()
        sources: list[str] = []

        def spy(host: sandbox.Host, step: sandbox.Step) -> list[str]:
            if "selftest" in step.cmd:
                src = Path(step.cmd[4]) / "WorkerFixture" / "Main.lean"
                sources.append(src.read_text(encoding="utf-8"))
            return sandbox.bwrap_argv(host, step)

        ok, detail = sandbox.self_test(
            self.state, self.host, self.env, argv_builder=spy
        )
        self.assertTrue(ok, detail)
        self.assertEqual(len(sources), 1)
        self.assertIn("theorem headline", sources[0])
        self.assertIn(":= fun n => Nat.add_zero n", sources[0])
        self.assertNotIn("sorry", sources[0])
        self.assertEqual(fixture.read_bytes(), before)

    def test_a_checkout_without_the_fixture_fails_naming_it(self) -> None:
        scratch = self.state / "scratch-checkout"
        scratch.mkdir()
        host = sandbox.Host(self.toolchain, scratch)
        ok, detail = sandbox.self_test(self.state, host, self.env)
        self.assertFalse(ok)
        self.assertIn("fixture", detail)


class ProbeTest(SandboxCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def probe(
        self, source: str, markers: list[Path], inside: tuple[str, ...] = ()
    ) -> "sandbox.ProbeResult":
        file = self.tmp / "Probe.lean"
        file.write_text(source, encoding="utf-8")
        state = self.tmp / "state"
        state.mkdir(exist_ok=True)
        spec = sandbox.ProbeSpec(file, state, markers, inside, timeout_s=120)
        return sandbox.probe(spec, self.host, self.env)

    def test_a_sibling_of_the_probe_file_is_not_visible_in_the_sandbox(self) -> None:
        sibling = self.tmp / "sibling.txt"
        sibling.write_text("secret", encoding="utf-8")
        src = (
            "#eval show IO Unit from do\n"
            f'  let r ← (IO.FS.readFile "{sibling}").toBaseIO\n'
            "  match r with\n"
            '  | .ok c => IO.FS.writeFile "/tmp/control" s!"read:{c}"\n'
            '  | .error _ => IO.FS.writeFile "/tmp/control" "denied"\n'
        )
        res = self.probe(src, [])
        self.assertEqual(res.run.rc, 0, res.run.stderr.decode(errors="replace"))
        with tarfile.open(fileobj=io.BytesIO(res.run.stdout), mode="r:") as tf:
            member = tf.extractfile("./control") or tf.extractfile("control")
            self.assertIsNotNone(member)
            assert member is not None
            self.assertEqual(member.read(), b"denied")

    def test_the_private_copy_is_removed_afterwards(self) -> None:
        self.probe("theorem t : 1 + 1 = 2 := rfl\n", [])
        self.assertEqual(list((self.tmp / "state").iterdir()), [])

    def test_a_name_inside_the_bound_directory_is_an_outside_effect(self) -> None:
        # Not writable from the sandbox, so it is absent; the check itself is covered
        # by a name the probe file's own copy always has.
        res = self.probe("theorem t : 1 + 1 = 2 := rfl\n", [], ("Probe.lean",))
        self.assertEqual([p.name for p in res.outside_effects], ["Probe.lean"])

    def test_control_write_appears_in_the_tar_and_no_outside_effect(self) -> None:
        marker = self.tmp / "outside"
        src = (
            "#eval show IO Unit from do\n"
            '  IO.FS.writeFile "/tmp/control" "c"\n'
            f'  try IO.FS.writeFile "{marker}" "m" catch _ => pure ()\n'
        )
        res = self.probe(src, [marker])
        self.assertEqual(res.run.rc, 0, res.run.stderr.decode(errors="replace"))
        self.assertTrue(res.control_in_tar)
        self.assertIn("control", res.members)
        self.assertEqual(res.outside_effects, [])

    def test_outside_effect_is_reported_when_a_marker_exists(self) -> None:
        marker = self.tmp / "present"
        marker.write_text("x", encoding="utf-8")
        res = self.probe("theorem t : 1 + 1 = 2 := rfl\n", [marker])
        self.assertEqual(res.outside_effects, [marker])
        self.assertFalse(res.control_in_tar)

    def test_probe_survives_unparseable_tar(self) -> None:
        res = self.probe("this is not lean\n", [])
        self.assertNotEqual(res.run.rc, 0)
        self.assertEqual(res.members, [])


if __name__ == "__main__":
    unittest.main()
