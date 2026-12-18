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
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import TextIO

import audit_external
import audit_toolchain

REPO_ROOT = Path(__file__).resolve().parent.parent
PREFIX = "prefix"
GIT_VARIABLES = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")


class BuildFailure(Exception):
    """A build step or a post-build check failed (exit 1)."""


@dataclass(frozen=True)
class Request:
    toolchain: str
    cache_root: Path
    tools_path: Path


def _env() -> dict[str, str]:
    return {k: v for k, v in os.environ.items() if k not in GIT_VARIABLES}


def run_step(step: str, argv: list[str], log: TextIO) -> None:
    """Run one docker call, streaming its output to the terminal and the build log."""
    log.write(f"== {step}: {' '.join(argv)}\n")
    try:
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
        raise BuildFailure(f"{step}: cannot run {argv[0]}: {exc}") from exc
    if code != 0:
        raise BuildFailure(f"{step}: exited {code}")


def _read_facts(path: Path) -> dict[str, object]:
    try:
        facts = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError, RecursionError) as exc:
        raise BuildFailure(f"facts.json: cannot read {path}: {exc}") from exc
    if not isinstance(facts, dict):
        raise BuildFailure("facts.json: not an object")
    return facts


def _root(facts: dict[str, object]) -> str:
    """The driver's root is relative to /work, which is `rw/`; the tree keeps `prefix/`."""
    root = facts.get("root")
    parts = PurePosixPath(root).parts if isinstance(root, str) else ()
    if (
        not parts
        or parts[0] != PREFIX
        or ".." in parts
        or str(PurePosixPath(*parts)) != root
    ):
        raise BuildFailure(f"facts.json: root {root!r} is not under {PREFIX}/")
    return str(root)


def _finish(plan: audit_toolchain.Plan, work: Path, final: Path) -> str:
    """Check the build against the pins, write the manifest beside the output, install."""
    facts = _read_facts(work / "rw" / "facts.json")
    root = _root(facts)
    final.parent.mkdir(parents=True, exist_ok=True)
    tree_tmp = Path(tempfile.mkdtemp(prefix=f"{final.name}.new-", dir=final.parent))
    try:
        audit_toolchain.check_facts(plan, facts)
        shutil.move(work / "rw" / PREFIX, tree_tmp / PREFIX)
        digest = audit_toolchain.write_manifest(tree_tmp, root, facts, plan)
        audit_toolchain.install(tree_tmp, final)
    except audit_toolchain.ToolchainError as exc:
        raise BuildFailure(f"check: {exc}") from exc
    except OSError as exc:
        raise BuildFailure(f"install: {exc}") from exc
    finally:
        shutil.rmtree(tree_tmp, ignore_errors=True)
    return digest


def _docker_steps(plan: audit_toolchain.Plan, work: Path, log: TextIO) -> None:
    audit_toolchain.git_config(plan, work)
    audit_toolchain.write_job(plan, work, os.cpu_count() or 1)
    run_step(
        "image build",
        audit_toolchain.image_argv(plan.builder, plan.dockerfile.parent),
        log,
    )
    run_step("fetch", audit_toolchain.fetch_argv(plan, work), log)
    run_step("build", audit_toolchain.build_argv(plan, work, plan.v4330_root), log)


def build(request: Request) -> str:
    """Build one toolchain; return the manifest's sha256."""
    plan = audit_toolchain.preflight(
        request.toolchain,
        request.tools_path,
        request.cache_root,
        audit_external.toolchain_git,
    )
    final = audit_toolchain.tree_dir(request.cache_root, request.toolchain)
    work_root = final.parent / "work"
    work_root.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(dir=work_root))
    try:
        audit_toolchain.clone_all(plan, work, audit_external.toolchain_clone)
        log_path = final.parent / f"{final.name}.build.log"
        with log_path.open("w", encoding="utf-8") as log:
            _docker_steps(plan, work, log)
        return _finish(plan, work, final)
    finally:
        shutil.rmtree(work, ignore_errors=True)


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
