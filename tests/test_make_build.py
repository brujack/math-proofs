"""Behaviour of `make build` on every path, driven by an argv- and env-logging lake stub.

Each case builds a fixture project tree in a temp dir and runs the real Makefile against
it (`make -C <fixture> -f <repo>/Makefile build`). The Makefile finds the checker through
`$(dir $(lastword $(MAKEFILE_LIST)))`, which with an absolute `-f` is the real repo, so the
checker under test is the repo's own and the fixture carries no copy of it: a copy would
never be read. The environment is built from scratch so the host's PATH and GIT_*
variables never decide an outcome.
"""

import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
ZERO_LIBS_LINE = "make build: 0 libraries; nothing to build"
NO_LAKE = "build: lake not found; install elan"

LAKEFILE_NO_LIBS = 'name = "MathProofs"\ndefaultTargets = []\n'
LAKEFILE_FOO = LAKEFILE_NO_LIBS + '\n[[lean_lib]]\nname = "Foo"\nsrcDir = "foo"\n'
LAKEFILE_FOO_CHALLENGE = (
    LAKEFILE_FOO + '\n[[lean_lib]]\nname = "FooChallenge"\nsrcDir = "foo/challenge"\n'
)
MANIFEST_MATHLIB = '{"version": "1.3.0", "packages": [{"name": "mathlib"}]}\n'
MANIFEST_PLAIN = '{"version": "1.3.0", "packages": [{"name": "plausible"}]}\n'

# The stub records one `call` marker per invocation, then one `arg` line per argument, so
# `build --wfail Foo` as one argument differs from three. It names each GIT_* variable that
# is set, even to the empty string (`printenv` exits 0 on presence, not on a non-empty value).
LAKE_STUB = """#!/bin/sh
printf 'call\\n' >> "$STUB_LOG"
for a in "$@"; do printf 'arg %s\\n' "$a" >> "$STUB_LOG"; done
for v in GIT_DIR GIT_WORK_TREE GIT_COMMON_DIR GIT_INDEX_FILE; do
  if printenv "$v" >/dev/null; then printf 'env %s\\n' "$v" >> "$STUB_LOG"; fi
done
exit 0
"""


class MakeBuildCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.fixture = self.tmp / "fixture"
        self.fixture.mkdir()
        self.bin = self.tmp / "bin"
        self.bin.mkdir()
        self.log = self.tmp / "stub.log"

    def install_stub(self):
        stub = self.bin / "lake"
        stub.write_text(LAKE_STUB, encoding="utf-8")
        stub.chmod(stub.stat().st_mode | stat.S_IXUSR)

    def write(self, lakefile, manifest=None):
        (self.fixture / "lakefile.toml").write_text(lakefile, encoding="utf-8")
        if manifest is not None:
            (self.fixture / "lake-manifest.json").write_text(manifest, encoding="utf-8")

    def build(self, *args, env_extra=None, stub=True):
        if stub:
            self.install_stub()
        python_dir = str(Path(sys.executable).parent)
        env = {
            "PATH": f"{self.bin}:{python_dir}:/usr/bin:/bin",
            "STUB_LOG": str(self.log),
            "HOME": str(self.tmp),
        }
        env.update(env_extra or {})
        return subprocess.run(
            [
                "make",
                "-C",
                str(self.fixture),
                "-f",
                str(REPO_ROOT / "Makefile"),
                "build",
                *args,
            ],
            env=env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            check=False,
        )

    def argv_calls(self):
        calls = []
        for line in self.log.read_text(encoding="utf-8").splitlines():
            if line == "call":
                calls.append([])
            elif line.startswith("arg "):
                calls[-1].append(line[len("arg ") :])
        return calls

    def leaked(self):
        lines = self.log.read_text(encoding="utf-8").splitlines()
        return [line[len("env ") :] for line in lines if line.startswith("env ")]


class BuildPathsTest(MakeBuildCase):
    def test_zero_libraries_prints_line_and_never_calls_lake(self):
        self.write(LAKEFILE_NO_LIBS, MANIFEST_MATHLIB)
        result = self.build()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(ZERO_LIBS_LINE, result.stdout)
        self.assertFalse(self.log.exists())

    def test_zero_libraries_needs_no_lake_on_path(self):
        self.write(LAKEFILE_NO_LIBS)
        result = self.build(stub=False)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(ZERO_LIBS_LINE, result.stdout)

    def test_missing_lakefile_is_zero_libraries(self):
        result = self.build()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(ZERO_LIBS_LINE, result.stdout)
        self.assertFalse(self.log.exists())

    def test_mathlib_in_manifest_fetches_cache_then_builds_lib(self):
        self.write(LAKEFILE_FOO, MANIFEST_MATHLIB)
        result = self.build("LIB=Foo")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(
            self.argv_calls(), [["exe", "cache", "get"], ["build", "--wfail", "Foo"]]
        )

    def test_no_mathlib_skips_cache_get(self):
        self.write(LAKEFILE_FOO, MANIFEST_PLAIN)
        result = self.build("LIB=Foo")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.argv_calls(), [["build", "--wfail", "Foo"]])

    def test_missing_manifest_skips_cache_get(self):
        self.write(LAKEFILE_FOO)
        result = self.build("LIB=Foo")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.argv_calls(), [["build", "--wfail", "Foo"]])

    def test_lib_unset_builds_with_no_target(self):
        self.write(LAKEFILE_FOO, MANIFEST_PLAIN)
        result = self.build()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.argv_calls(), [["build", "--wfail"]])

    def test_challenge_lib_is_refused_before_lake(self):
        self.write(LAKEFILE_FOO_CHALLENGE, MANIFEST_PLAIN)
        result = self.build("LIB=FooChallenge")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(
            "make build: FooChallenge is not a project library", result.stderr
        )
        self.assertFalse(self.log.exists(), "lake must not run for a challenge LIB")

    def test_lib_empty_never_names_the_challenge(self):
        self.write(LAKEFILE_FOO_CHALLENGE, MANIFEST_PLAIN)
        result = self.build("LIB=")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.argv_calls(), [["build", "--wfail"]])

    def test_project_lib_still_builds_beside_a_challenge(self):
        self.write(LAKEFILE_FOO_CHALLENGE, MANIFEST_PLAIN)
        result = self.build("LIB=Foo")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.argv_calls(), [["build", "--wfail", "Foo"]])

    def test_no_lake_on_path_fails_with_remedy(self):
        self.write(LAKEFILE_FOO, MANIFEST_PLAIN)
        result = self.build(stub=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(NO_LAKE, result.stderr)

    def test_cache_get_failure_stops_before_build(self):
        self.write(LAKEFILE_FOO, MANIFEST_MATHLIB)
        self.install_stub()
        failing = LAKE_STUB.replace(
            "exit 0", 'case "$*" in "exe cache get") exit 1;; esac\nexit 0'
        )
        (self.bin / "lake").write_text(failing, encoding="utf-8")
        result = self.build("LIB=Foo", stub=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(self.argv_calls(), [["exe", "cache", "get"]])


class MalformedInputTest(MakeBuildCase):
    """GNU make exits 2 for any failing recipe, so the exit code cannot tell `exit 1` from
    `exit 2`. The checker's own stderr message proves the checker ran and failed, and make's
    `Error N` line carries the recipe's real status, which pins N to the checker's exit 2."""

    def assert_checker_failed_with_2(self, result):
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("check_project_readmes:", result.stderr)
        self.assertIn("Error 2", result.stderr)
        self.assertNotIn("Error 1", result.stderr)
        self.assertFalse(self.log.exists(), "lake must not run on a checker failure")

    def test_malformed_lakefile_fails_the_build(self):
        self.write("this is = not [valid toml\n", MANIFEST_PLAIN)
        result = self.build()
        self.assertNotIn(ZERO_LIBS_LINE, result.stdout)
        self.assert_checker_failed_with_2(result)

    def test_malformed_manifest_fails_rather_than_meaning_no_mathlib(self):
        self.write(LAKEFILE_FOO, "{not json")
        self.assert_checker_failed_with_2(self.build("LIB=Foo"))

    def test_checker_crash_fails_rather_than_meaning_no_mathlib(self):
        # 200k-deep nesting makes json.loads raise RecursionError: a crash, not bad input.
        depth = 200_000
        self.write(LAKEFILE_FOO, "[" * depth + "]" * depth)
        result = self.build("LIB=Foo")
        self.assertIn("internal error", result.stderr)
        self.assert_checker_failed_with_2(result)


class GitEnvIsolationTest(MakeBuildCase):
    """A pre-push from a linked worktree exports GIT_DIR (git 2.53.0; the main checkout
    exports none). On 2026-12-04 lake inherited it, ran its mathlib package git calls
    against this repository's .git, rewrote origin to mathlib4 and fetched 399 tags."""

    def test_lake_inherits_no_git_repository_variables(self):
        self.write(LAKEFILE_FOO, MANIFEST_MATHLIB)
        decoys = {name: str(self.tmp / f"decoy-{name}") for name in GIT_VARS}
        # Set-but-empty is still set: `env GIT_DIR= lake` would leave it in lake's environment.
        decoys["GIT_DIR"] = ""
        result = self.build("LIB=Foo", env_extra=decoys)
        self.assertEqual(result.returncode, 0, result.stderr)
        # Positive control: an empty leak list means nothing unless the stub really ran.
        calls = self.argv_calls()
        self.assertGreaterEqual(
            len(calls), 2, f"stub lake ran {len(calls)} time(s), expected 2"
        )
        self.assertEqual(self.leaked(), [], "lake inherited git repository variables")


if __name__ == "__main__":
    unittest.main()
