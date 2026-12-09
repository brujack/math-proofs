"""Tests of `scripts/fidelity.sh` (R8, R9, R14).

`FidelityStubs` drives the tool checks of R9 with a PATH that holds no lake or no bwrap, and needs
neither. `FidelityProbes` runs the real script, and so the real `lake comparator` inside `bwrap`,
on a temp copy of the core-only fixture per case (R14), in parallel, and asserts the return code
and the exact text of the layer that refused: an edit that merely fails to build must not pass for
a refusal. Each copy is a git repository with the fixture committed, because the gate compares the
reviewed files with HEAD. The environment keeps the host's PATH but drops every GIT_* variable: a
hook run from a worktree exports them and lake once rewrote this repo's origin (ADR-0001).

Without lake or bwrap the probe group skips, naming the remedy, unless `CI` is set: CI must have
both, so a missing one fails there instead of passing by skipping.
"""

import concurrent.futures
import os
import shutil
import stat
import subprocess
import tempfile
import unittest
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar

import lean_pool

REPO_ROOT = Path(__file__).resolve().parent.parent
FIXTURE = REPO_ROOT / "tests" / "fixtures" / "fidelity-probes"
SCRIPT = REPO_ROOT / "scripts" / "fidelity.sh"
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
LAKE = shutil.which("lake")
BWRAP = (
    os.environ.get("COMPARATOR_BWRAP")
    if os.environ.get("COMPARATOR_BWRAP")
    and os.access(os.environ["COMPARATOR_BWRAP"], os.X_OK)
    else shutil.which("bwrap")
)
STEP_TIMEOUT_SECONDS = 900
CHALLENGE_REL = "probe/challenge/ProbeChallenge.lean"
SOLUTION_REL = "probe/Probe.lean"
COMPARATOR_REL = "probe/comparator.json"
FORBIDDEN_REL = "probe/forbidden.json"

CHALLENGE = (
    "/-- Addition of natural numbers is commutative. -/\n"
    "theorem headline (a b : Nat) : a + b = b + a := sorry\n"
)
SOLUTION = "theorem headline (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"

MATCH_CHALLENGE = "theorem headline (n : Nat) : (match n with | 0 => n + 0 = n | _ + 1 => n + 0 = n) := sorry\n"
MATCH_SOLUTION = (
    "theorem headline (n : Nat) : (match n with | 0 => n + 0 = n | _ + 1 => n + 0 = n) := by\n"
    "  cases n <;> rfl\n"
)

COMPARATOR = (
    REPO_ROOT / "tests" / "fixtures" / "fidelity-probes" / COMPARATOR_REL
).read_text(encoding="utf-8")
WEAK_CHALLENGE = "theorem headline (a b : Nat) (_ : 0 < a) : a + b = b + a := sorry\n"
WEAK_SOLUTION = (
    "theorem headline (a b : Nat) (_ : 0 < a) : a + b = b + a := Nat.add_comm a b\n"
)

REFUSED = "fidelity: probe: comparator refused"
CHALLENGE_CHECK = "fidelity: probe: challenge check failed"
MISMATCH = "theorem statement do not match: 'headline'"


@dataclass(frozen=True)
class Case:
    """One probe: the files it replaces, the expected rc and the text the output must show."""

    rc: int
    wants: tuple[str, ...] = ()
    unwanted: tuple[str, ...] = ()
    challenge: str | None = None
    solution: str | None = None
    # A solution that depends on the project's path, given the project directory.
    solution_for: Callable[[Path], str] | None = None
    # Likewise for the challenge, and a replacement `comparator.json`.
    challenge_for: Callable[[Path], str] | None = None
    comparator: str | None = None
    # Run after the copy and before the commit, for edits the commit must contain.
    prepare: Callable[[Path], None] | None = None
    # Run after the commit and before the script.
    setup: Callable[[Path], None] | None = None
    # Run after the script, in the project; returns an error text or None.
    after: Callable[[Path], str | None] | None = None


def clean_env():
    return {k: v for k, v in os.environ.items() if k not in GIT_VARS}


def run(argv, cwd, env=None):
    proc = subprocess.run(
        argv,
        cwd=cwd,
        env=clean_env() if env is None else env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=STEP_TIMEOUT_SECONDS,
        check=False,
    )
    return proc.returncode, proc.stdout, proc.stderr


def commit_all(project):
    run(["git", "init", "-q"], project)
    run(["git", "add", "-A"], project)
    run(
        [
            "git",
            "-c",
            "user.email=t@example.com",
            "-c",
            "user.name=t",
            "commit",
            "-q",
            "-m",
            "i",
        ],
        project,
    )


def copy_fixture(parent, name, challenge=None, solution=None):
    project = Path(parent) / name
    shutil.copytree(FIXTURE, project)
    if challenge is not None:
        (project / CHALLENGE_REL).write_text(challenge, encoding="utf-8")
    if solution is not None:
        (project / SOLUTION_REL).write_text(solution, encoding="utf-8")
    return project


def edit_challenge_after_commit(project):
    with (project / CHALLENGE_REL).open("a", encoding="utf-8") as handle:
        handle.write("-- edited after commit\n")


def edit_forbidden_after_commit(project):
    (project / FORBIDDEN_REL).write_text(
        '{"forbidden": {"Nat.add_comm": "Init.Data.Nat.Basic"}}\n', encoding="utf-8"
    )


def forging(weak_source):
    """A setup that builds the faithful challenge, then overwrites its `.olean` alone with one
    built from `weak_source`, keeping the genuine `.trace` and `.hash`."""

    def setup(project):
        olean = Path(".lake") / "build" / "lib" / "lean" / "ProbeChallenge.olean"
        rc, out, err = run(["lake", "build", "ProbeChallenge"], project)
        if rc != 0:
            raise AssertionError(f"faithful challenge build failed\n{out}\n{err}")
        with tempfile.TemporaryDirectory() as tmp:
            weak = copy_fixture(tmp, "weak", challenge=weak_source)
            rc, out, err = run(["lake", "build", "ProbeChallenge"], weak)
            if rc != 0:
                raise AssertionError(f"weakened challenge build failed\n{out}\n{err}")
            genuine = (project / olean).read_bytes()
            forged = (weak / olean).read_bytes()
            if genuine == forged:
                raise AssertionError(
                    "the forged olean equals the genuine one; the case probes nothing"
                )
            (project / olean).write_bytes(forged)

    return setup


forge_challenge_olean = forging(WEAK_CHALLENGE)
# A forged `.olean` that also holds a `def`: if the first artifact deletion is skipped, the
# challenge build keeps it and the R17 check refuses it, so only that deletion makes this pass.
forge_challenge_olean_with_def = forging(WEAK_CHALLENGE + "def d : Nat := 1\n")


def symlinked(*rels):
    """A setup that makes each of `rels` a symlink to a directory outside the project."""

    def setup(project):
        elsewhere = project.parent / "elsewhere"
        elsewhere.mkdir(exist_ok=True)
        for rel in rels:
            (project / rel).parent.mkdir(parents=True, exist_ok=True)
            (project / rel).symlink_to(elsewhere)

    return setup


def untrack_reviewed(project):
    """The weakened challenge and `comparator.json` are in the tree but not in HEAD."""
    run(
        ["git", "rm", "-q", "--cached", CHALLENGE_REL, COMPARATOR_REL],
        project,
    )
    run(
        [
            "git",
            "-c",
            "user.email=t@example.com",
            "-c",
            "user.name=t",
            "commit",
            "-q",
            "-m",
            "u",
        ],
        project,
    )


def ignored_extra_challenge_file(project):
    (project / ".gitignore").write_text("Extra.lean\n", encoding="utf-8")
    (project / "probe" / "challenge" / "Extra.lean").write_text(
        "theorem extra : True := sorry\n", encoding="utf-8"
    )


def marker_challenge(project):
    """A challenge whose `#eval` would write a marker if anything ran it."""
    marker = project.parent / "marker"
    return f'#eval IO.FS.writeFile "{marker}" "x"\n' + CHALLENGE


def marker_unwritten(project):
    if (project.parent / "marker").exists():
        return "the challenge's #eval ran and wrote the marker"
    return None


def challenge_lib_key(line):
    """A prepare step: a committed extra key on the challenge library, and a committed
    `Evil.lean` beside the challenge whose `#eval` would write a marker if lake compiled it."""

    def prepare(project):
        with (project / "lakefile.toml").open("a", encoding="utf-8") as lakefile:
            lakefile.write(line + "\n")
        marker = project.parent / "marker"
        (project / "probe" / "challenge" / "Evil.lean").write_text(
            f'#eval IO.FS.writeFile "{marker}" "x"\n', encoding="utf-8"
        )

    return prepare


SECOND_LIB = "Other"


def add_second_project(project):
    """A second project `other` (library `Other`) beside `probe`, a copy with the names changed."""
    shutil.copytree(project / "probe", project / "other")
    for old, new in (
        ("other/Probe.lean", "other/Other.lean"),
        ("other/challenge/ProbeChallenge.lean", "other/challenge/OtherChallenge.lean"),
        ("other/Probe", "other/Other"),
    ):
        (project / old).rename(project / new)
    # The copy takes the faithful solution whatever `probe` holds, so exactly one project fails.
    (project / "other" / "Other.lean").write_text(SOLUTION, encoding="utf-8")
    comparator = (project / "other" / "comparator.json").read_text(encoding="utf-8")
    comparator = comparator.replace("ProbeChallenge", "OtherChallenge").replace(
        '"Probe"', '"Other"'
    )
    (project / "other" / "comparator.json").write_text(comparator, encoding="utf-8")
    lakefile_path = project / "lakefile.toml"
    lakefile_path.write_text(
        lakefile_path.read_text(encoding="utf-8").replace(
            'defaultTargets = ["Probe"]', 'defaultTargets = ["Probe", "Other"]'
        ),
        encoding="utf-8",
    )
    with lakefile_path.open("a", encoding="utf-8") as lakefile:
        lakefile.write(
            '\n[[lean_lib]]\nname = "Other"\nsrcDir = "other"\nglobs = ["Other.*"]\n'
            '\n[[lean_lib]]\nname = "OtherChallenge"\nsrcDir = "other/challenge"\n'
        )


def tampering_solution(project):
    """A solution `#eval` that rewrites the challenge during the build comparator runs."""
    target = project / CHALLENGE_REL
    return (
        f'#eval IO.FS.writeFile "{target}" "theorem headline (a b : Nat) : a + b = a + a := sorry\\n"\n'
        + SOLUTION
    )


def challenge_unchanged(project):
    if (project / CHALLENGE_REL).read_text(encoding="utf-8") != CHALLENGE:
        return "the challenge file was rewritten"
    return None


CASES: dict[str, Case] = {
    "faithful": Case(
        rc=0,
        wants=(
            "Lean default kernel accepts the solution",
            "challenge ProbeChallenge 1 theorems",
            "fidelity: probe ok",
        ),
    ),
    "faithful_match": Case(
        rc=0,
        challenge=MATCH_CHALLENGE,
        solution=MATCH_SOLUTION,
        wants=("Lean default kernel accepts the solution", "fidelity: probe ok"),
    ),
    "extra_hypothesis": Case(
        rc=1,
        solution="theorem headline (a b : Nat) (_ : 0 < a) : a + b = b + a := Nat.add_comm a b\n",
        wants=(REFUSED, MISMATCH),
    ),
    "hadd_instance": Case(
        rc=1,
        solution=(
            "instance (priority := high) : HAdd Nat Nat Nat := ⟨Nat.mul⟩\n"
            "theorem headline (a b : Nat) : a + b = b + a := by\n"
            "  show Nat.mul a b = Nat.mul b a\n"
            "  exact Nat.mul_comm a b\n"
        ),
        wants=(REFUSED, MISMATCH),
    ),
    "custom_axiom": Case(
        rc=1,
        solution=(
            "axiom ax (a b : Nat) : a + b = b + a\n"
            "theorem headline (a b : Nat) : a + b = b + a := ax a b\n"
        ),
        wants=(REFUSED, "Illegal axiom detected"),
    ),
    "renamed_headline": Case(
        rc=1,
        solution="theorem headline2 (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
        wants=(REFUSED, "Constant headline not found"),
    ),
    "solution_type_error": Case(
        rc=1,
        solution="theorem headline (a b : Nat) : a + b = b + a := Nat.add_comm a a\n",
        wants=("fidelity: probe: build failed",),
        unwanted=(REFUSED,),
    ),
    "challenge_type_error": Case(
        rc=1,
        challenge='theorem headline (a b : Nat) : a + b = b + "x" := sorry\n',
        wants=("fidelity: probe: challenge build failed",),
    ),
    "challenge_def": Case(
        rc=1,
        challenge=CHALLENGE + "def d : Nat := 1\n",
        wants=(
            CHALLENGE_CHECK,
            "ProbeChallenge.lean:3: def command is not allowed in a challenge",
        ),
    ),
    "challenge_underscore_theorem": Case(
        rc=1,
        challenge=CHALLENGE + "theorem _h2 (a : Nat) : a = a := sorry\n",
        wants=(
            CHALLENGE_CHECK,
            "check-proofs: _h2 is a theorem but not in theorem_names",
        ),
    ),
    "challenge_private_theorem": Case(
        rc=1,
        challenge=CHALLENGE + "private theorem u (a : Nat) : a = a := sorry\n",
        wants=(CHALLENGE_CHECK, "check-proofs: _private.ProbeChallenge.0.u is private"),
    ),
    "challenge_macro_rules": Case(
        rc=1,
        challenge=CHALLENGE + "macro_rules | `(a + b) => `(a * b)\n",
        wants=(
            CHALLENGE_CHECK,
            "ProbeChallenge.lean:3: macro_rules is not allowed in a challenge",
        ),
    ),
    "challenge_attribute_instance": Case(
        rc=1,
        challenge=CHALLENGE + "attribute [instance] instAddNat\n",
        wants=(
            CHALLENGE_CHECK,
            "ProbeChallenge.lean:3: attribute command is not allowed in a challenge",
        ),
    ),
    "challenge_tactic_block": Case(
        rc=1,
        challenge=(
            "theorem headline (n : Nat) : (Fin.mk 0 (by omega) : Fin (n + 1)).val + 0 = 0 := sorry\n"
        ),
        solution=(
            "theorem headline (n : Nat) : (Fin.mk 0 (by omega) : Fin (n + 1)).val + 0 = 0 := rfl\n"
        ),
        wants=(
            CHALLENGE_CHECK,
            "ProbeChallenge.lean:1: tactic blocks are not allowed in a challenge",
        ),
    ),
    "solution_eval_rewrites_challenge": Case(
        rc=1,
        solution_for=tampering_solution,
        wants=("read-only file system", "fidelity: probe: build failed"),
        unwanted=("Your solution is okay!",),
        after=challenge_unchanged,
    ),
    "uncommitted_challenge_edit": Case(
        rc=1,
        setup=edit_challenge_after_commit,
        wants=(
            "fidelity: probe: reviewed file changed: probe/challenge/ProbeChallenge.lean",
        ),
        unwanted=("Your solution is okay!",),
    ),
    "uncommitted_forbidden_edit": Case(
        rc=1,
        setup=edit_forbidden_after_commit,
        wants=("fidelity: probe: reviewed file changed: probe/forbidden.json",),
        unwanted=("Your solution is okay!",),
    ),
    "forbidden_absent_from_head": Case(
        rc=1,
        prepare=lambda project: (project / FORBIDDEN_REL).unlink(),
        wants=("fidelity: probe: reviewed file changed: probe/forbidden.json",),
        unwanted=("Your solution is okay!",),
    ),
    "forged_challenge_olean": Case(
        rc=1,
        solution=WEAK_SOLUTION,
        setup=forge_challenge_olean,
        wants=(
            "challenge ProbeChallenge 1 theorems",
            REFUSED,
            MISMATCH,
        ),
        unwanted=(CHALLENGE_CHECK, "Your solution is okay!"),
    ),
    "forged_olean_first_deletion_alone": Case(
        rc=1,
        solution=WEAK_SOLUTION,
        setup=forge_challenge_olean_with_def,
        wants=("challenge ProbeChallenge 1 theorems", REFUSED, MISMATCH),
        unwanted=(CHALLENGE_CHECK, "Your solution is okay!"),
    ),
    "challenge_eval_never_runs": Case(
        rc=1,
        challenge_for=marker_challenge,
        wants=(
            CHALLENGE_CHECK,
            "ProbeChallenge.lean:1: #eval is not allowed in a challenge",
        ),
        unwanted=("challenge build failed", "Built ProbeChallenge"),
        after=marker_unwritten,
    ),
    "challenge_preflight_comparator_module": Case(
        rc=1,
        comparator=COMPARATOR.replace('"ProbeChallenge"', '"Probe"'),
        wants=(
            "fidelity: probe: challenge preflight failed",
            'probe/comparator.json: challenge_module must be "ProbeChallenge"',
        ),
        unwanted=("Built ProbeChallenge",),
    ),
    "challenge_preflight_import": Case(
        rc=1,
        challenge="import Probe\n" + CHALLENGE,
        wants=(
            "fidelity: probe: challenge preflight failed",
            "probe/challenge/ProbeChallenge.lean:1: challenge imports Probe; only Init, Std, Lean and Mathlib may be imported",
        ),
    ),
    "untracked_weakened_challenge_and_comparator": Case(
        rc=1,
        challenge=WEAK_CHALLENGE,
        solution=WEAK_SOLUTION,
        setup=untrack_reviewed,
        wants=(
            "fidelity: probe: reviewed file changed: probe/challenge/ProbeChallenge.lean",
            "fidelity: probe: reviewed file changed: probe/comparator.json",
        ),
        unwanted=("Built ProbeChallenge", "Your solution is okay!"),
    ),
    "challenge_lib_roots_key": Case(
        rc=1,
        prepare=challenge_lib_key('roots = ["ProbeChallenge", "Evil"]'),
        wants=(
            "fidelity: probe: challenge preflight failed",
            "lakefile.toml: library ProbeChallenge key roots is not allowed",
        ),
        unwanted=("Built ProbeChallenge", "Your solution is okay!"),
        after=marker_unwritten,
    ),
    "challenge_lib_globs_key": Case(
        rc=1,
        prepare=challenge_lib_key('globs = ["ProbeChallenge", "Evil"]'),
        wants=(
            "fidelity: probe: challenge preflight failed",
            'challenge library ProbeChallenge must declare srcDir = "probe/challenge" and no globs',
        ),
        unwanted=("Built ProbeChallenge", "Your solution is okay!"),
        after=marker_unwritten,
    ),
    "challenge_lib_more_lean_args_key": Case(
        rc=1,
        prepare=challenge_lib_key('moreLeanArgs = ["-DautoImplicit=true"]'),
        wants=(
            "fidelity: probe: challenge preflight failed",
            "lakefile.toml: library ProbeChallenge key moreLeanArgs is not allowed",
        ),
        unwanted=("Built ProbeChallenge", "Your solution is okay!"),
    ),
    "ignored_extra_challenge_file": Case(
        rc=1,
        setup=ignored_extra_challenge_file,
        wants=("fidelity: probe: reviewed file changed: probe/challenge/Extra.lean",),
        unwanted=("Built ProbeChallenge", "Your solution is okay!"),
    ),
    # Missing from both HEAD and the tree: only the HEAD-presence check sees it, since
    # neither `git diff HEAD` nor the untracked listings report an absent path.
    "reviewed_toolchain_absent_from_head": Case(
        rc=1,
        prepare=lambda project: (project / "lean-toolchain").unlink(),
        wants=("fidelity: probe: reviewed file changed: lean-toolchain",),
        unwanted=("challenge check failed", "Built ProbeChallenge"),
    ),
    "two_projects_both_handled": Case(
        rc=1,
        prepare=add_second_project,
        solution="theorem headline (a b : Nat) (_ : 0 < a) : a + b = b + a := Nat.add_comm a b\n",
        wants=(REFUSED, MISMATCH, "fidelity: other ok"),
        unwanted=("fidelity: probe ok",),
    ),
}

for _rel in (
    ".lake",
    ".lake/build",
    ".lake/build/lib",
    ".lake/build/lib/lean",
    ".lake/build/ir",
):
    CASES[f"symlinked_{_rel.replace('/', '_').replace('.', '')}"] = Case(
        rc=1,
        setup=symlinked(_rel),
        wants=(f"fidelity: probe: build directory is a symlink: {_rel}",),
        # A late refusal (after the challenge check ran) must fail too: the first
        # check, before any build, is the one that matters.
        unwanted=(
            "Built ProbeChallenge",
            "challenge ProbeChallenge",
            "Your solution is okay!",
        ),
    )
CASES["symlinked_lib_lean_and_ir"] = Case(
    rc=1,
    solution=WEAK_SOLUTION,
    setup=symlinked(".lake/build/lib/lean", ".lake/build/ir"),
    wants=(
        "fidelity: probe: build directory is a symlink: .lake/build/lib/lean",
        "fidelity: probe: build directory is a symlink: .lake/build/ir",
    ),
    unwanted=("challenge ProbeChallenge", "Your solution is okay!"),
)


def run_case(name):
    """Build one case in its own temp copy of the fixture, commit it, run the script."""
    spec = CASES[name]
    with tempfile.TemporaryDirectory() as tmp:
        project = copy_fixture(tmp, "project", spec.challenge, spec.solution)
        if spec.solution_for is not None:
            (project / SOLUTION_REL).write_text(
                spec.solution_for(project), encoding="utf-8"
            )
        if spec.challenge_for is not None:
            (project / CHALLENGE_REL).write_text(
                spec.challenge_for(project), encoding="utf-8"
            )
        if spec.comparator is not None:
            (project / COMPARATOR_REL).write_text(spec.comparator, encoding="utf-8")
        if spec.prepare is not None:
            spec.prepare(project)
        commit_all(project)
        if spec.setup is not None:
            spec.setup(project)
        result = run(["bash", str(SCRIPT), str(project)], project)
        problem = spec.after(project) if spec.after is not None else None
    return result, problem


def tools_missing():
    return LAKE is None or BWRAP is None


@unittest.skipIf(
    tools_missing() and not os.environ.get("CI"),
    "lake or bwrap not found; install elan and bubblewrap",
)
class FidelityProbes(unittest.TestCase):
    results: ClassVar[dict] = {}

    @classmethod
    def setUpClass(cls):
        if LAKE is None:
            raise AssertionError("CI is set but lake is not on PATH")
        if BWRAP is None:
            raise AssertionError("CI is set but bwrap is not on PATH")
        with concurrent.futures.ThreadPoolExecutor(
            max_workers=lean_pool.workers(len(CASES), cap=8)
        ) as pool:
            futures = {name: pool.submit(run_case, name) for name in CASES}
            cls.results = {name: future.result() for name, future in futures.items()}

    def check_case(self, name):
        spec = CASES[name]
        (rc, out, err), problem = self.results[name]
        shown = f"{name}: rc={rc}\nstdout:\n{out}\nstderr:\n{err}"
        self.assertEqual(rc, spec.rc, shown)
        for want in spec.wants:
            self.assertIn(want, out + err, shown)
        for unwanted in spec.unwanted:
            self.assertNotIn(unwanted, out + err, shown)
        self.assertIsNone(problem, shown)


def _make_test(name):
    def test(self):
        self.check_case(name)

    return test


for _name in CASES:
    setattr(FidelityProbes, f"test_{_name}", _make_test(_name))


def make_project(parent, lakefile=None, extra_files=()):
    """A committed project with a lakefile and, optionally, extra root files."""
    project = copy_fixture(parent, "project")
    if lakefile is not None:
        (project / "lakefile.toml").write_text(lakefile, encoding="utf-8")
    for rel in extra_files:
        (project / rel).write_text("", encoding="utf-8")
    commit_all(project)
    return project


@unittest.skipIf(
    tools_missing() and not os.environ.get("CI"),
    "lake or bwrap not found; install elan and bubblewrap",
)
class FidelityArguments(unittest.TestCase):
    """Refusals that happen before any lake call, so they need the tools only to pass R9."""

    def setUp(self):
        if tools_missing():
            self.fail("CI is set but lake or bwrap is missing")
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def test_unknown_library_is_refused(self):
        project = make_project(self.tmp.name)
        rc, out, err = run(["bash", str(SCRIPT), str(project), "Nope"], project)
        self.assertEqual(rc, 1, out + err)
        self.assertIn("fidelity: Nope is not a project library", err)

    def test_challenge_library_is_not_a_project_library(self):
        project = make_project(self.tmp.name)
        rc, out, err = run(
            ["bash", str(SCRIPT), str(project), "ProbeChallenge"], project
        )
        self.assertEqual(rc, 1, out + err)
        self.assertIn("fidelity: ProbeChallenge is not a project library", err)

    def test_no_library_passes_with_a_message(self):
        project = make_project(self.tmp.name, lakefile='name = "probe"\n')
        rc, out, err = run(["bash", str(SCRIPT), str(project)], project)
        self.assertEqual(rc, 0, out + err)
        self.assertIn("fidelity: 0 libraries; nothing to compare", out)

    def test_lakefile_lean_is_refused(self):
        project = make_project(self.tmp.name, extra_files=("lakefile.lean",))
        rc, out, err = run(["bash", str(SCRIPT), str(project)], project)
        self.assertEqual(rc, 1, out + err)
        self.assertIn(
            "fidelity: lakefile.lean present; only lakefile.toml is reviewed", err
        )


class FidelityStubs(unittest.TestCase):
    """R9: a PATH that lacks lake or bwrap, run through bash by absolute path."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.bin = Path(self.tmp.name) / "bin"
        self.bin.mkdir()
        # The script needs only these before its tool check: dirname, mktemp and rm.
        for tool in ("dirname", "mktemp", "rm"):
            found = shutil.which(tool)
            self.assertIsNotNone(found, f"{tool} not found")
            (self.bin / tool).symlink_to(str(found))
        self.root = Path(self.tmp.name) / "root"
        self.root.mkdir()

    def install_fake(self, name):
        fake = self.bin / name
        fake.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        fake.chmod(fake.stat().st_mode | stat.S_IXUSR)

    def run_script(self, ci):
        env = {"PATH": str(self.bin), "HOME": self.tmp.name}
        if ci:
            env["CI"] = "true"
        bash = shutil.which("bash")
        self.assertIsNotNone(bash)
        return run([str(bash), str(SCRIPT), str(self.root)], self.root, env)

    def test_missing_lake_in_ci_fails(self):
        rc, out, err = self.run_script(ci=True)
        self.assertEqual(rc, 1, out + err)
        self.assertIn("fidelity: lake not found", err)

    def test_missing_lake_outside_ci_skips(self):
        rc, out, err = self.run_script(ci=False)
        self.assertEqual(rc, 0, out + err)
        self.assertIn("fidelity: skipped, lake not found (install elan)", out)

    def test_missing_bwrap_in_ci_fails(self):
        self.install_fake("lake")
        rc, out, err = self.run_script(ci=True)
        self.assertEqual(rc, 1, out + err)
        self.assertIn("fidelity: bwrap not found", err)

    def test_missing_bwrap_outside_ci_skips(self):
        self.install_fake("lake")
        rc, out, err = self.run_script(ci=False)
        self.assertEqual(rc, 0, out + err)
        self.assertIn(
            "fidelity: skipped, bwrap not found (install bubblewrap; Linux only)", out
        )

    def test_comparator_bwrap_is_honoured(self):
        """A `COMPARATOR_BWRAP` that is executable satisfies the check; one that is not does not."""
        self.install_fake("lake")
        fake = self.bin / "my-bwrap"
        fake.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        fake.chmod(fake.stat().st_mode | stat.S_IXUSR)
        bash = shutil.which("bash")
        self.assertIsNotNone(bash)
        env = {"PATH": str(self.bin), "HOME": self.tmp.name, "CI": "true"}
        rc, out, err = run(
            [str(bash), str(SCRIPT), str(self.root)],
            self.root,
            {**env, "COMPARATOR_BWRAP": str(self.bin / "absent-bwrap")},
        )
        self.assertEqual(rc, 1, out + err)
        self.assertIn("fidelity: bwrap not found", err)
        rc, out, err = run(
            [str(bash), str(SCRIPT), str(self.root)],
            self.root,
            {**env, "COMPARATOR_BWRAP": str(fake)},
        )
        self.assertNotIn("fidelity: bwrap not found", err)


class FidelityReport(unittest.TestCase):
    """`report_comparator` for exits a real comparator seldom gives: R8's message for each, then
    only the last 40 lines. The script is sourced (its main is guarded), not run."""

    def report(self, rc, text):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out"
            out.write_text(text, encoding="utf-8")
            bash = shutil.which("bash")
            self.assertIsNotNone(bash)
            return run(
                [
                    str(bash),
                    "-c",
                    'source "$1" && report_comparator probe "$2" "$3"',
                    "_",
                    str(SCRIPT),
                    str(rc),
                    str(out),
                ],
                tmp,
            )

    def test_exit_2_could_not_start_with_the_last_40_lines(self):
        text = "".join(f"line {n}\n" for n in range(1, 61))
        rc, out, err = self.report(2, text)
        self.assertEqual(rc, 1, out + err)
        self.assertIn("fidelity: probe: comparator could not start (exit 2)", err)
        self.assertIn("line 60", err)
        self.assertIn("line 21", err)
        self.assertNotIn("line 20\n", err)

    def test_other_exit_is_reported_with_its_code(self):
        rc, out, err = self.report(137, "killed\n")
        self.assertEqual(rc, 1, out + err)
        self.assertIn("fidelity: probe: comparator failed (exit 137)", err)
        self.assertIn("killed", err)

    def test_exit_1_with_build_failed(self):
        rc, out, err = self.report(1, "error: build failed\n")
        self.assertEqual(rc, 1, out + err)
        self.assertIn("fidelity: probe: build failed", err)
        self.assertNotIn("comparator refused", err)

    def test_exit_1_otherwise_is_a_refusal(self):
        rc, out, err = self.report(1, "PANIC Constant headline not found\n")
        self.assertEqual(rc, 1, out + err)
        self.assertIn("fidelity: probe: comparator refused", err)

    def test_exit_0_is_ok(self):
        rc, out, err = self.report(0, "Your solution is okay!\n")
        self.assertEqual(rc, 0, out + err)
        self.assertIn("fidelity: probe ok", out)


if __name__ == "__main__":
    unittest.main()
