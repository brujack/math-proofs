"""`make audit-toolchain`: build a Lean toolchain from pinned source in a container (R3 to R9).

The one place the host side is wired together: it runs `audit_toolchain.preflight` and
`clone_all` with `audit_external`'s git functions, drives the three docker steps, checks
what the build reports against the pins (R6), and installs the tree and its MANIFEST.json
(R8) with one rename. `docker` is named only in `audit_toolchain.py`'s argv builders and in
this module's `docker_info` platform probe, never in `audit_external.py` (R9), and no
`make audit` path reaches this module.

Subcommands: `build` (the default flow above; a stage-2 toolchain is also checked against
the installed release), `release-digest` (prints `<count> <digest>` of the release's
`lib/lean` listing, the form a `release_lib_sha256` pin is copied from) and `parity`
(compares an existing stage-2 tree with the release and builds nothing), over
`audit_toolchain`'s release listing and parity functions.

Exit codes: 0 built and installed, 1 a build step or a post-build check failed, or `parity`
or a stage-2 build found a release-parity difference (the message names it), 2 usage, 3
setup (a pin, a clone or the preflight refused before the build).
"""

from __future__ import annotations

import argparse
import contextlib
import dataclasses
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import TextIO

import audit_external
import audit_toolchain

REPO_ROOT = Path(__file__).resolve().parent.parent
PREFIX = "prefix"
DOCKER_INFO_TIMEOUT = 30


def default_elan_dir() -> Path:
    """`~/.elan`, resolved when asked so a HOME set after import is honoured."""
    return Path.home() / ".elan"


class BuildFailure(Exception):
    """A build step or a post-build check failed (exit 1)."""


@dataclass(frozen=True)
class Request:
    toolchain: str
    cache_root: Path
    tools_path: Path
    jobs: int
    elan_dir: Path | None = None


def docker_info() -> tuple[int, str]:
    """Ask the daemon its architecture: (exit code, stdout); an absent docker is exit 127.

    A hung daemon raises subprocess.TimeoutExpired, which `check_platform` refuses.
    """
    try:
        proc = subprocess.run(
            ["docker", "info", "--format", "{{.Architecture}}"],
            capture_output=True,
            text=True,
            errors="replace",
            env=_env(),
            check=False,
            timeout=DOCKER_INFO_TIMEOUT,
        )
    except OSError:
        return 127, ""
    return proc.returncode, proc.stdout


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


def _finish(
    plan: audit_toolchain.Plan,
    work: Path,
    final: Path,
    prov: audit_toolchain.Provenance,
    elan_dir: Path,
) -> str:
    """Check the build against the pins, write the manifest beside the output, install.

    A stage-2 tree is compared with the release first (R5); a refusal raises
    `ParityMismatch` before anything is installed.
    """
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
        audit_toolchain.check_facts(plan, facts, prov.patch_sha256)
        shutil.move(rw / PREFIX, tree_tmp / PREFIX)
        if plan.source.stage == 2:
            prov = dataclasses.replace(
                prov,
                release_parity=audit_toolchain.compare_with_release(
                    plan.toolchain,
                    plan.source,
                    audit_toolchain.built_lib(tree_tmp, root),
                    elan_dir,
                ),
            )
        digest = audit_toolchain.write_manifest(tree_tmp, root, facts, plan, prov)
        leftover = audit_toolchain.install(tree_tmp, final)
    except audit_toolchain.ParityMismatch:
        raise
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


def _docker_steps(
    plan: audit_toolchain.Plan, work: Path, log: TextIO, epoch: int
) -> None:
    run_step(
        "image build",
        audit_toolchain.image_argv(plan.builder, plan.dockerfile.parent),
        log,
    )
    run_step("fetch", audit_toolchain.fetch_argv(plan, work), log)
    run_step(
        "build", audit_toolchain.build_argv(plan, work, plan.v4330_root, epoch), log
    )


def _prepare(
    plan: audit_toolchain.Plan, work: Path, request: Request
) -> audit_toolchain.Provenance:
    """Clone, stage the patch, write the job; return what the manifest must record."""
    with _setup_io("prepare the work directory", work):
        audit_toolchain.clone_all(plan, work, audit_external.toolchain_clone)
        audit_toolchain.git_config(plan, work)
        staged = audit_toolchain.stage_lean_patch(plan, request.tools_path, work)
        audit_toolchain.write_job(plan, work, request.jobs, staged is not None)
    epoch = audit_toolchain.source_date_epoch(
        work, plan.source.commit, audit_external.toolchain_git
    )
    return audit_toolchain.Provenance(epoch, staged)


def _run(plan: audit_toolchain.Plan, work: Path, final: Path, request: Request) -> str:
    prov = _prepare(plan, work, request)
    log_path = final.parent / f"{final.name}.build.log"
    with _setup_io("open the build log", log_path):
        log = log_path.open("w", encoding="utf-8")
    with log:
        log.write(f"jobs: {request.jobs}\n")
        _docker_steps(plan, work, log, prov.epoch)
    return _finish(plan, work, final, prov, request.elan_dir or default_elan_dir())


def build(request: Request, info: Callable[[], tuple[int, str]] | None = None) -> str:
    """Build one toolchain; return the manifest's sha256.

    The platform check runs first, before any pin is read or clone made.

    The work directory is removed on exit. A removal that fails is reported naming the path;
    after an otherwise successful build it still fails the build (the tree stays installed).
    """
    audit_toolchain.check_platform(info if info is not None else docker_info)
    plan = audit_toolchain.preflight(
        request.toolchain,
        request.tools_path,
        request.cache_root,
        audit_external.toolchain_git,
        request.elan_dir or default_elan_dir(),
    )
    final = audit_toolchain.tree_dir(request.cache_root, request.toolchain)
    work_root = final.parent / "work"
    with _setup_io("create the work directory under", work_root):
        work_root.mkdir(parents=True, exist_ok=True)
        work = Path(tempfile.mkdtemp(dir=work_root))
    try:
        digest = _run(plan, work, final, request)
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


def _jobs(text: str) -> int:
    try:
        value = int(text)
    except ValueError:
        raise argparse.ArgumentTypeError(f"{text!r} is not an integer") from None
    if value < 1:
        raise argparse.ArgumentTypeError(f"{text!r} is below 1")
    return value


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
    build_cmd.add_argument(
        "--jobs",
        type=_jobs,
        default=os.cpu_count() or 1,
        help="parallel build jobs (default: the CPU count)",
    )
    build_cmd.add_argument("--elan-dir", type=Path, default=None)
    digest_cmd = sub.add_parser(
        "release-digest", help="print the release lib/lean file count and digest"
    )
    digest_cmd.add_argument("--toolchain", required=True)
    digest_cmd.add_argument("--elan-dir", type=Path, default=None)
    parity_cmd = sub.add_parser(
        "parity", help="compare a built tree's lib/lean with the release"
    )
    parity_cmd.add_argument("--toolchain", required=True)
    parity_cmd.add_argument("--tree", type=Path, required=True)
    parity_cmd.add_argument("--elan-dir", type=Path, default=None)
    parity_cmd.add_argument(
        "--tools", type=Path, default=REPO_ROOT / "audits" / "tools.json"
    )
    return parser


def _refusal(exc: audit_toolchain.ToolchainError | audit_external.SetupError) -> str:
    """A release-parity refusal is already a whole line; the others take the module's prefix."""
    if isinstance(exc, audit_toolchain.ReleaseParityError):
        return str(exc)
    return f"audit_toolchain: {exc}"


def release_digest(toolchain: str, elan_dir: Path) -> str:
    """`<count> <digest>` of the release `lib/lean` listing; the digest is the value pinned as `release_lib_sha256`."""
    listing = audit_toolchain.load_release_listing(elan_dir, toolchain)
    return f"{len(listing)} {audit_toolchain.listing_digest(listing)}"


def check_parity(toolchain: str, tree: Path, elan_dir: Path, tools: Path) -> str:
    """Compare an existing tree with the release; build and publish nothing (R5).

    Setup problems (not stage 2, no release, a pin mismatch, no manifest) raise
    `ToolchainError`; a difference raises `ParityMismatch`.
    """
    pins = audit_toolchain.load_source_pins(tools, toolchain)
    if pins.stage != 2:
        raise audit_toolchain.ReleaseParityError(
            f"audit-toolchain: {toolchain}: release parity: not a stage 2 toolchain"
        )
    audit_toolchain.check_release(toolchain, pins, elan_dir)
    root = audit_toolchain.read_manifest(tree).root
    result = audit_toolchain.compare_with_release(
        toolchain, pins, audit_toolchain.built_lib(tree, root), elan_dir
    )
    allowed = ", ".join(result.allowed) or "none"
    return (
        f"audit-toolchain: {toolchain}: release parity: compared {result.compared}, "
        f"identical {result.identical}, allowed {allowed}"
    )


def main(argv: Sequence[str]) -> int:
    args = _parser().parse_args(argv)
    try:
        if args.command == "release-digest":
            print(release_digest(args.toolchain, args.elan_dir or default_elan_dir()))
            return 0
        if args.command == "parity":
            print(
                check_parity(
                    args.toolchain,
                    args.tree,
                    args.elan_dir or default_elan_dir(),
                    args.tools,
                )
            )
            return 0
        request = Request(
            args.toolchain, args.cache_root, args.tools, args.jobs, args.elan_dir
        )
        digest = build(request)
    except audit_toolchain.ParityMismatch as exc:
        print(exc, file=sys.stderr)
        return 1
    except BuildFailure as exc:
        print(f"audit_toolchain: {exc}", file=sys.stderr)
        return 1
    except (audit_toolchain.ToolchainError, audit_external.SetupError) as exc:
        print(_refusal(exc), file=sys.stderr)
        return 3
    print(f"manifest sha256 {digest}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
