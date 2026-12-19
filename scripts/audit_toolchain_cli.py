"""`make audit-toolchain`: build a Lean toolchain from pinned source in a container (R3 to R9).

The one place the host side is wired together: it runs `audit_toolchain.preflight` and
`clone_all` with `audit_external`'s git functions, drives the three docker steps, checks
what the build reports against the pins (R6), and installs the tree and its MANIFEST.json
(R8) with one rename. `docker` is named only in `audit_toolchain.py`'s argv builders, never
in `audit_external.py` (R9), and no `make audit` path reaches this module.

Exit codes: 0 built and installed, 1 a build step or a post-build check failed (the message
names it), 2 usage, 3 setup (a pin, a clone or the preflight refused before the build).
"""

from __future__ import annotations

import argparse
import contextlib
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import TextIO

import audit_external
import audit_toolchain

REPO_ROOT = Path(__file__).resolve().parent.parent
PREFIX = "prefix"


class BuildFailure(Exception):
    """A build step or a post-build check failed (exit 1)."""


@dataclass(frozen=True)
class Request:
    toolchain: str
    cache_root: Path
    tools_path: Path


def _env() -> dict[str, str]:
    return {k: v for k, v in os.environ.items() if k not in audit_external.GIT_ENV}


@contextlib.contextmanager
def _setup_io(operation: str, path: Path) -> Iterator[None]:
    """A host OSError before the first docker step is a setup error naming what failed."""
    try:
        yield
    except OSError as exc:
        raise audit_toolchain.ToolchainError(
            f"cannot {operation} {path}: {exc.strerror or exc}"
        ) from exc


def run_step(step: str, argv: list[str], log: TextIO) -> None:
    """Run one docker call, streaming its output to the terminal and the build log."""
    try:
        log.write(f"== {step}: {' '.join(argv)}\n")
        with subprocess.Popen(
            argv,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            env=_env(),
        ) as proc:
            for line in proc.stdout or ():
                sys.stdout.write(line)
                log.write(line)
            code = proc.wait()
    except OSError as exc:
        raise BuildFailure(f"{step}: {exc}") from exc
    if code != 0:
        raise BuildFailure(f"{step}: exited {code}")


def _untrusted(path: Path, kind: int, what: str) -> None:
    """Container output is untrusted: it must be the plain file or directory asked for."""
    try:
        mode = path.lstat().st_mode
    except FileNotFoundError as exc:
        raise BuildFailure(f"build output: no {what}") from exc
    except OSError as exc:
        raise BuildFailure(f"build output: {what}: {exc.strerror}") from exc
    if stat.S_ISLNK(mode):
        raise BuildFailure(f"build output: {what} is a symbolic link")
    if stat.S_IFMT(mode) != kind:
        raise BuildFailure(f"build output: {what} is not the expected kind of file")


def _read_facts(rw: Path) -> dict[str, object]:
    _untrusted(rw / "facts.json", stat.S_IFREG, "facts.json")
    try:
        facts = json.loads((rw / "facts.json").read_text(encoding="utf-8"))
    except (OSError, ValueError, RecursionError) as exc:
        raise BuildFailure(f"facts.json: cannot read: {exc}") from exc
    if not isinstance(facts, dict):
        raise BuildFailure("facts.json: not an object")
    return facts


def _finish(plan: audit_toolchain.Plan, work: Path, final: Path) -> str:
    """Check the build against the pins, write the manifest beside the output, install."""
    rw = work / "rw"
    facts = _read_facts(rw)
    root = facts.get("root")
    if not isinstance(root, str):
        raise BuildFailure("facts.json: root is missing or not a string")
    _untrusted(rw / PREFIX, stat.S_IFDIR, f"{PREFIX}/")
    tree_tmp: Path | None = None
    try:
        final.parent.mkdir(parents=True, exist_ok=True)
        tree_tmp = Path(tempfile.mkdtemp(prefix=f"{final.name}.new-", dir=final.parent))
        audit_toolchain.check_facts(plan, facts)
        shutil.move(rw / PREFIX, tree_tmp / PREFIX)
        digest = audit_toolchain.write_manifest(tree_tmp, root, facts, plan)
        leftover = audit_toolchain.install(tree_tmp, final)
    except audit_toolchain.ToolchainError as exc:
        raise BuildFailure(f"check: {exc}") from exc
    except OSError as exc:
        raise BuildFailure(f"install: {exc}") from exc
    finally:
        if tree_tmp is not None:
            shutil.rmtree(tree_tmp, ignore_errors=True)
    if leftover is not None:
        print(
            f"audit_toolchain: warning: the replaced tree could not be removed; "
            f"delete {leftover} by hand",
            file=sys.stderr,
        )
    return digest


def _docker_steps(plan: audit_toolchain.Plan, work: Path, log: TextIO) -> None:
    run_step(
        "image build",
        audit_toolchain.image_argv(plan.builder, plan.dockerfile.parent),
        log,
    )
    run_step("fetch", audit_toolchain.fetch_argv(plan, work), log)
    run_step("build", audit_toolchain.build_argv(plan, work, plan.v4330_root), log)


def _prepare(plan: audit_toolchain.Plan, work: Path) -> None:
    with _setup_io("prepare the work directory", work):
        audit_toolchain.clone_all(plan, work, audit_external.toolchain_clone)
        audit_toolchain.git_config(plan, work)
        audit_toolchain.write_job(plan, work, os.cpu_count() or 1)


def _run(plan: audit_toolchain.Plan, work: Path, final: Path) -> str:
    _prepare(plan, work)
    log_path = final.parent / f"{final.name}.build.log"
    with _setup_io("open the build log", log_path):
        log = log_path.open("w", encoding="utf-8")
    with log:
        _docker_steps(plan, work, log)
    return _finish(plan, work, final)


def build(request: Request) -> str:
    """Build one toolchain; return the manifest's sha256.

    The work directory is removed on exit. A removal that fails is reported naming the path;
    after an otherwise successful build it still fails the build (the tree stays installed).
    """
    plan = audit_toolchain.preflight(
        request.toolchain,
        request.tools_path,
        request.cache_root,
        audit_external.toolchain_git,
    )
    final = audit_toolchain.tree_dir(request.cache_root, request.toolchain)
    work_root = final.parent / "work"
    with _setup_io("create the work directory under", work_root):
        work_root.mkdir(parents=True, exist_ok=True)
        work = Path(tempfile.mkdtemp(dir=work_root))
    try:
        digest = _run(plan, work, final)
    except BaseException:
        for failure in audit_toolchain.remove_tree(work):
            print(f"audit_toolchain: cannot remove {failure}", file=sys.stderr)
        raise
    leftovers = audit_toolchain.remove_tree(work)
    if leftovers:
        raise BuildFailure(
            f"cannot remove the work directory {work}: {leftovers[0]}; the build "
            f"succeeded and the tree is installed (manifest sha256 {digest})"
        )
    return digest


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="audit_toolchain_cli.py")
    sub = parser.add_subparsers(dest="command", required=True)
    build_cmd = sub.add_parser("build", help="build a toolchain from pinned source")
    build_cmd.add_argument("--toolchain", required=True)
    build_cmd.add_argument(
        "--cache-root", type=Path, default=Path.home() / ".cache" / "math-proofs"
    )
    build_cmd.add_argument(
        "--tools", type=Path, default=REPO_ROOT / "audits" / "tools.json"
    )
    return parser


def main(argv: Sequence[str]) -> int:
    args = _parser().parse_args(argv)
    request = Request(args.toolchain, args.cache_root, args.tools)
    try:
        digest = build(request)
    except BuildFailure as exc:
        print(f"audit_toolchain: {exc}", file=sys.stderr)
        return 1
    except (audit_toolchain.ToolchainError, audit_external.SetupError) as exc:
        print(f"audit_toolchain: {exc}", file=sys.stderr)
        return 3
    print(f"manifest sha256 {digest}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
