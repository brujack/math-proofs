"""In-container driver of the source toolchain build (R5, R6, R7, N5).

Stdlib only, and self-contained: the container mounts this one file at /driver/inner.py, so
it cannot import `audit_toolchain`. Usage: `python3 /driver/inner.py fetch|build /job/job.json`.

Mounts (R13): `/in` (clones) and `/job` (job.json, gitconfig, lean.patch) are host-written and
read-only in both runs. `fetch` has no `/work`; its only writable mount is `/cargo`.
`build` has `/work` writable and `/cargo` read-only.

`fetch` runs `cargo fetch --locked` with network and nothing else. `build` runs with no
network: copy only `/cargo/registry/index` and sha256-verified `.crate` files into `/work/cargo` (never a config the
fetch run could have written), copy the host's clones (refusing a pre-existing destination), apply the job's `lean_patch` to the Lean clone (when it
names one), build `leantar`, build Lean, find the tree root, build the per-toolchain extra
binary, bundle every library outside the root and bind it with DT_RPATH, then write
`facts.json` for the host's post-build checks. Every step is a function that raises a
`StepError` whose message starts with the step's name (`<step>: exited <rc>` for a failed
command), so the host log names the step that failed.
`LD_LIBRARY_PATH` is never set anywhere.
"""

from __future__ import annotations

import filecmp
import hashlib
import json
import os
import shutil
import stat
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

import tomllib

GLIBC = frozenset(
    {
        "linux-vdso.so.1",
        "libc.so.6",
        "libm.so.6",
        "libdl.so.2",
        "libpthread.so.0",
        "librt.so.1",
        "ld-linux-x86-64.so.2",
    }
)
ELF_MAGIC = b"\x7fELF"
LEAN_CLONE = "lean4"
FETCH_ALWAYS = ("leangz",)
FETCH_FOR_CON_RON = ("nanoda", "con-ron")
TAIL_LINES = 20
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
NOT_DYNAMIC = ("not a dynamic executable", "statically linked")
LEAN_PATCH_PATH = "/job/lean.patch"
CON_LECHE_VERSION = "4.36.0"
LEAN4EXPORT_VERSION = "4.34.1"


class StepError(Exception):
    """A build step failed; the message names the step."""


@dataclass(frozen=True)
class Layout:
    """The container's fixed paths, injectable so tests can use a temp directory."""

    work: Path = Path("/work")
    inp: Path = Path("/in")
    v4330_bin: Path = Path("/v4330/bin")
    job: Path = Path("/job")
    cargo: Path = Path("/cargo")

    @property
    def src(self) -> Path:
        return self.work / "src"

    @property
    def prefix(self) -> Path:
        return self.work / "prefix"


DEFAULT_LAYOUT = Layout()


@dataclass(frozen=True)
class Job:
    toolchain: str
    version: str
    commit: str
    targets: tuple[str, ...]
    jobs: int
    lean_patch: str | None
    stage: int


def load_job(path: Path) -> Job:
    """Read the job file; a missing or malformed field is a StepError."""
    try:
        raw = json.loads(path.read_text(encoding="utf-8"))
        targets = raw["targets"]
        jobs = raw["jobs"]
        if not isinstance(targets, list) or not all(
            isinstance(t, str) for t in targets
        ):
            raise StepError("job: targets must be a list of strings")
        if isinstance(jobs, bool) or not isinstance(jobs, int) or jobs < 1:
            raise StepError("job: jobs must be a positive integer")
        lean_patch = raw["lean_patch"]
        if lean_patch is not None and lean_patch != LEAN_PATCH_PATH:
            raise StepError(f"job: lean_patch must be null or {LEAN_PATCH_PATH}")
        stage = raw["stage"]
        if isinstance(stage, bool) or not isinstance(stage, int) or stage not in (1, 2):
            raise StepError("job: stage must be the integer 1 or 2")
        return Job(
            toolchain=str(raw["toolchain"]),
            version=str(raw["version"]),
            commit=str(raw["commit"]),
            targets=tuple(targets),
            jobs=jobs,
            lean_patch=lean_patch,
            stage=stage,
        )
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise StepError(f"job: cannot read {path}: {exc!r}") from exc


def clean_env() -> dict[str, str]:
    """The inherited environment without the git variables a hook could export."""
    return {k: v for k, v in os.environ.items() if k not in GIT_VARS}


def tail(text: str) -> str:
    """The last TAIL_LINES lines of captured output, for an error message."""
    lines = text.strip().splitlines()[-TAIL_LINES:]
    return "\n".join(lines)


def _finish_run(
    step: str, argv: list[str], code: int, output: str, capture: bool
) -> str:
    """Turn a finished program into its output, or a StepError naming the step."""
    if code != 0:
        detail = f"\n{tail(output)}" if capture and output.strip() else ""
        raise StepError(f"{step}: exited {code}{detail}")
    return output


def run(
    step: str,
    argv: list[str],
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    capture: bool = False,
) -> str:
    """Run argv (no shell) and return stdout, which is stdout and stderr merged when captured.

    stdin is /dev/null. A non-zero exit is a StepError naming the step; so is a program
    that cannot start.
    """
    try:
        done = subprocess.run(
            argv,
            cwd=cwd,
            env=env if env is not None else clean_env(),
            stdin=subprocess.DEVNULL,
            text=True,
            check=False,
            stdout=subprocess.PIPE if capture else None,
            stderr=subprocess.STDOUT if capture else None,
        )
    except OSError as exc:
        raise StepError(f"{step}: cannot run {argv[0]}: {exc}") from exc
    return _finish_run(step, argv, done.returncode, done.stdout or "", capture)


def run_bytes(
    step: str, argv: list[str], cwd: Path | None, env: dict[str, str], data: bytes
) -> str:
    """Run argv (no shell) with `data` on stdin; the output is not captured.

    Errors are the same as `run`'s.
    """
    try:
        done = subprocess.run(
            argv, cwd=cwd, env=env, input=data, check=False, stdout=None, stderr=None
        )
    except OSError as exc:
        raise StepError(f"{step}: cannot run {argv[0]}: {exc}") from exc
    return _finish_run(step, argv, done.returncode, "", False)


def parse_ldd(text: str) -> list[tuple[str, str | None]]:
    """Parse `ldd` output into (soname, resolved path); None means `not found`.

    Lines with no path (linux-vdso) and the static-executable notice are dropped.
    """
    found: list[tuple[str, str | None]] = []
    for raw in text.splitlines():
        line = raw.strip()
        if "=>" in line:
            name, _, rest = line.partition("=>")
            rest = rest.strip()
            if rest.startswith("not found"):
                found.append((name.strip(), None))
            elif rest.startswith("/"):
                found.append((name.strip(), rest.split(" (")[0]))
        elif line.startswith("/"):
            path = line.split(" (")[0]
            found.append((Path(path).name, path))
    return found


def copy_inputs(layout: Layout) -> None:
    """Copy every host clone into the writable work tree, keeping `.git`."""
    layout.src.mkdir(parents=True, exist_ok=True)
    for clone in sorted(layout.inp.iterdir()):
        if clone.is_dir():
            dest = layout.src / clone.name
            if os.path.lexists(dest):
                raise StepError(f"copy_inputs: {dest} already exists")
            run("copy_inputs", ["cp", "-a", str(clone), str(dest)])


def lock_checksums(layout: Layout) -> dict[str, str]:
    """Map `<name>-<version>.crate` to its sha256 from every Cargo.lock under the clones.

    Two lock files pinning the same name and version to different checksums are refused:
    the cache holds one file per name and version, so either choice would serve one
    project a crate its own lock never pinned.
    """
    sums: dict[str, str] = {}
    origin: dict[str, str] = {}
    for dirpath, dirnames, filenames in os.walk(layout.inp):
        dirnames.sort()
        if ".git" in dirnames:
            dirnames.remove(".git")
        if "Cargo.lock" not in filenames:
            continue
        lock = Path(dirpath) / "Cargo.lock"
        try:
            document = tomllib.loads(lock.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            rel = lock.relative_to(layout.inp)
            raise StepError(
                f"cargo_cache: {rel}: cannot read lock file: {exc}"
            ) from exc
        for package in document.get("package", []):
            checksum = package.get("checksum")
            if isinstance(checksum, str):
                key = f"{package['name']}-{package['version']}.crate"
                rel = str(lock.relative_to(layout.inp))
                if sums.get(key, checksum) != checksum:
                    raise StepError(
                        f"cargo_cache: {key}: conflicting Cargo.lock checksums "
                        f"({origin[key]}, {rel})"
                    )
                sums[key] = checksum
                origin.setdefault(key, rel)
    return sums


def read_regular(path: Path, rel: str) -> bytes:
    """Read a regular file once, never through a symlink or a FIFO."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as exc:
        raise StepError(f"cargo_cache: {rel}: cannot open: {exc.strerror}") from exc
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise StepError(f"cargo_cache: {rel}: not a regular file")
        with os.fdopen(fd, "rb", closefd=False) as handle:
            return handle.read()
    except OSError as exc:
        raise StepError(f"cargo_cache: {rel}: cannot read: {exc.strerror}") from exc
    finally:
        os.close(fd)


def write_bytes(dest: Path, body: bytes) -> None:
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(body)


def copy_index(source: Path, dest: Path, rel: str) -> None:
    """Copy `registry/index` as directories and regular files only."""
    for entry in sorted(os.scandir(source), key=lambda e: e.name):
        here = f"{rel}/{entry.name}"
        mode = entry.stat(follow_symlinks=False).st_mode
        if stat.S_ISDIR(mode):
            (dest / entry.name).mkdir(parents=True, exist_ok=True)
            copy_index(Path(entry.path), dest / entry.name, here)
        elif stat.S_ISREG(mode):
            write_bytes(dest / entry.name, read_regular(Path(entry.path), here))
        else:
            raise StepError(f"cargo_cache: {here}: not a regular file or directory")


def copy_crates(source: Path, dest: Path, layout: Layout) -> None:
    """Copy `registry/cache/<registry dir>/*.crate` whose sha256 the Cargo.lock files pin."""
    sums: dict[str, str] | None = None
    for registry in sorted(os.scandir(source), key=lambda e: e.name):
        rel = f"registry/cache/{registry.name}"
        if not stat.S_ISDIR(registry.stat(follow_symlinks=False).st_mode):
            raise StepError(f"cargo_cache: {rel}: not a directory")
        for crate in sorted(os.scandir(registry.path), key=lambda e: e.name):
            here = f"{rel}/{crate.name}"
            if sums is None:
                sums = lock_checksums(layout)
            if crate.name not in sums:
                raise StepError(f"cargo_cache: {here}: no matching Cargo.lock checksum")
            body = read_regular(Path(crate.path), here)
            if hashlib.sha256(body).hexdigest() != sums[crate.name]:
                raise StepError(f"cargo_cache: {here}: sha256 differs from Cargo.lock")
            write_bytes(dest / registry.name / crate.name, body)


# Cargo's own state, written by a real `cargo fetch`; the build re-creates it, so it is
# neither copied nor refused. Everything else not on the allow-list is refused.
CARGO_STATE_TOP = frozenset(
    {".global-cache", ".package-cache", ".package-cache-mutate"}
)
CARGO_STATE_REGISTRY = frozenset({"CACHEDIR.TAG", "src"})


def copy_cargo_cache(layout: Layout) -> None:
    """Copy only verified registry data into the build's CARGO_HOME (R13).

    Allowed: `registry/index` (directories and regular files) and `registry/cache/*/*.crate`
    regular files whose sha256 equals a pinned Cargo.lock checksum. Cargo's own state
    (`.global-cache`, `.package-cache`, `.package-cache-mutate`, `registry/CACHEDIR.TAG`,
    `registry/src`) is skipped: cargo re-creates it and re-extracts sources from the verified
    crates. Anything else (`git`, `config.toml`, a symlink) is refused, so nothing the
    networked fetch run could have planted reaches the offline build.
    """
    home = layout.work / "cargo"
    home.mkdir(parents=True, exist_ok=True)
    if not layout.cargo.is_dir():
        return
    for entry in sorted(os.scandir(layout.cargo), key=lambda e: e.name):
        if entry.name in CARGO_STATE_TOP:
            continue
        if entry.name != "registry":
            raise StepError(f"cargo_cache: {entry.name}: not allowed")
        if not stat.S_ISDIR(entry.stat(follow_symlinks=False).st_mode):
            raise StepError("cargo_cache: registry: not a directory")
        for part in sorted(os.scandir(entry.path), key=lambda e: e.name):
            rel = f"registry/{part.name}"
            if part.name in CARGO_STATE_REGISTRY:
                continue
            if part.name not in ("index", "cache") or not stat.S_ISDIR(
                part.stat(follow_symlinks=False).st_mode
            ):
                raise StepError(f"cargo_cache: {rel}: not allowed")
            dest = home / "registry" / part.name
            dest.mkdir(parents=True, exist_ok=True)
            if part.name == "index":
                copy_index(Path(part.path), dest, rel)
            else:
                copy_crates(Path(part.path), dest, layout)


def read_patch(path: Path) -> bytes:
    """Read the patch once: a regular file, not a symbolic link, never a FIFO that blocks."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as exc:
        raise StepError(f"lean_patch: cannot read {path}: {exc.strerror}") from exc
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise StepError(f"lean_patch: {path} is not a regular file")
        with os.fdopen(fd, "rb", closefd=False) as handle:
            return handle.read()
    except OSError as exc:
        raise StepError(f"lean_patch: cannot read {path}: {exc.strerror}") from exc
    finally:
        os.close(fd)


def apply_lean_patch(layout: Layout, job: Job, env: dict[str, str]) -> str | None:
    """Apply the job's lean patch to the Lean clone; return the sha256 of the bytes applied.

    The file is read once, hashed, and those same bytes are given to `git apply` on stdin,
    so the digest the host compares with the one it staged is of exactly what was applied
    (a path git re-opened could differ from the bytes hashed).
    `git apply --check` runs first so a patch that does not apply names itself.
    """
    if job.lean_patch is None:
        return None
    data = read_patch(layout.job / "lean.patch")
    digest = hashlib.sha256(data).hexdigest()
    lean = layout.src / LEAN_CLONE
    try:
        run_bytes(
            "lean_patch",
            ["git", "apply", "--whitespace=nowarn", "--check", "-"],
            lean,
            env,
            data,
        )
    except StepError as exc:
        detail = str(exc).removeprefix("lean_patch: ")
        raise StepError(f"lean_patch: does not apply ({detail})") from exc
    run_bytes(
        "lean_patch", ["git", "apply", "--whitespace=nowarn", "-"], lean, env, data
    )
    return digest


def build_leantar(layout: Layout, env: dict[str, str]) -> None:
    """Build leantar offline and put it first on PATH, ahead of Lean's CMake configure."""
    leangz = layout.src / "leangz"
    run(
        "build_leantar",
        ["cargo", "build", "--release", "--locked", "--offline"],
        cwd=leangz,
        env=env,
    )
    env["PATH"] = f"{leangz / 'target' / 'release'}{os.pathsep}{env['PATH']}"


def build_lean(layout: Layout, job: Job, env: dict[str, str]) -> None:
    lean = layout.src / LEAN_CLONE
    jobs = f"-j{job.jobs}"
    steps = [
        [
            "cmake",
            "--preset",
            "release",
            "-B",
            "build/release",
            f"-DCMAKE_INSTALL_PREFIX={layout.prefix}",
            "-DCMAKE_C_COMPILER=gcc",
            "-DCMAKE_CXX_COMPILER=g++",
        ],
    ]
    # Stage 2 builds the second-stage compiler and installs from it; stage 1 is the
    # original three-command build.
    stage2 = job.stage == 2
    build_dir = "build/release/stage2" if stage2 else "build/release/stage1"
    install_dir = "build/release/stage2" if stage2 else "build/release"
    steps.append(["make", "-C", "build/release", jobs, *(["stage2"] if stage2 else [])])
    if job.targets:
        steps.append(["make", "-C", build_dir, jobs, *job.targets])
    steps.append(["make", "-C", install_dir, "install"])
    for argv in steps:
        run("build_lean", argv, cwd=lean, env=env)


def find_root(prefix: Path) -> Path:
    """The one directory at depth 0 or 1 under prefix that holds bin/lean."""
    if not prefix.is_dir():
        raise StepError(f"find_root: {prefix} is not a directory")
    candidates = [prefix, *sorted(p for p in prefix.iterdir() if p.is_dir())]
    roots = [p for p in candidates if (p / "bin" / "lean").is_file()]
    if len(roots) != 1:
        raise StepError(
            f"find_root: expected one directory holding bin/lean under {prefix}, "
            f"found {len(roots)}"
        )
    return roots[0]


def path_without_lake(path: str) -> str:
    """PATH with every directory that holds a `lake` or `elan` removed."""
    keep = [
        d
        for d in path.split(os.pathsep)
        if not ((Path(d) / "lake").exists() or (Path(d) / "elan").exists())
    ]
    return os.pathsep.join(keep)


def con_leche(layout: Layout, root: Path, env: dict[str, str]) -> None:
    """Build con-leche with the v4.33.0 `lake` only, then copy it into the root's bin."""
    source = layout.src / "con-leche"
    leche_env = dict(env)
    leche_env["PATH"] = (
        f"{layout.v4330_bin}{os.pathsep}{path_without_lake(env['PATH'])}"
    )
    run("con_leche", ["lake", "build", "con-leche"], cwd=source, env=leche_env)
    shutil.copy2(
        source / ".lake" / "build" / "bin" / "con-leche", root / "bin" / "con-leche"
    )


def lean4export(layout: Layout, root: Path, env: dict[str, str]) -> None:
    """Build lean4export against the new root and copy it to <root>/lean4export/."""
    source = layout.src / "lean4export"
    export_env = dict(env)
    export_env["PATH"] = f"{root / 'bin'}{os.pathsep}{env['PATH']}"
    run("lean4export", ["lake", "build"], cwd=source, env=export_env)
    target = root / "lean4export"
    target.mkdir(exist_ok=True)
    shutil.copy2(
        source / ".lake" / "build" / "bin" / "lean4export", target / "lean4export"
    )


def is_elf(path: Path) -> bool:
    if path.is_symlink() or not path.is_file():
        return False
    with path.open("rb") as handle:
        return handle.read(len(ELF_MAGIC)) == ELF_MAGIC


def elf_files(root: Path) -> list[Path]:
    return sorted(p for p in root.rglob("*") if is_elf(p))


def ldd_text(elf: Path) -> str | None:
    """Run `ldd` on one ELF; None means a static ELF (nothing to bind), failure raises."""
    try:
        done = subprocess.run(
            ["ldd", str(elf)],
            env=clean_env(),
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            check=False,
        )
    except OSError as exc:
        raise StepError(f"bundle_libraries: cannot run ldd: {exc}") from exc
    if any(line.strip() in NOT_DYNAMIC for line in done.stdout.splitlines()):
        return None
    if done.returncode != 0:
        raise StepError(
            f"bundle_libraries: ldd {elf} exited {done.returncode}\n{tail(done.stdout)}"
        )
    return done.stdout


def ldd_closure(root: Path) -> dict[Path, list[tuple[str, str | None]]]:
    """`ldd` every ELF under root; static ELF files are left out."""
    result: dict[Path, list[tuple[str, str | None]]] = {}
    for elf in elf_files(root):
        text = ldd_text(elf)
        if text is not None:
            result[elf] = parse_ldd(text)
    return result


def bundle_round(root: Path, bundled: Path) -> bool:
    """Copy each outside library needed by an ELF under root; True when any was new."""
    root_prefix = os.path.realpath(root) + os.sep
    added = False
    for elf, libs in ldd_closure(root).items():
        for name, path in libs:
            if path is None:
                raise StepError(f"bundle_libraries: {elf}: {name} not found")
            if name in GLIBC or os.path.realpath(path).startswith(root_prefix):
                continue
            target = bundled / name
            if target.exists():
                if not filecmp.cmp(path, target, shallow=False):
                    raise StepError(
                        f"bundle_libraries: {name} resolves to {path}, which differs "
                        f"from the bundled {target}"
                    )
                continue
            bundled.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, target)
            added = True
    return added


def rpath_value(elf: Path, bundled: Path, old: str) -> str:
    rel = os.path.relpath(bundled, elf.parent)
    entry = "$ORIGIN" if rel == "." else f"$ORIGIN/{rel}"
    return f"{entry}:{old}" if old else entry


def bundle_libraries(root: Path) -> None:
    """R7: copy every library outside root (except glibc) into lib/bundled, then bind it.

    Repeats until a pass copies nothing new, because a bundled library has needs of its own.
    Every dynamic ELF under root then gets a DT_RPATH naming lib/bundled, ahead of its old one.
    """
    bundled = root / "lib" / "bundled"
    while bundle_round(root, bundled):
        pass
    for elf in ldd_closure(root):
        old = run(
            "bundle_libraries", ["patchelf", "--print-rpath", str(elf)], capture=True
        )
        value = rpath_value(elf, bundled, old.strip())
        run(
            "bundle_libraries",
            ["patchelf", "--force-rpath", "--set-rpath", value, str(elf)],
        )


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_text(step: str, repo: Path, *args: str) -> str:
    return run(step, ["git", "-C", str(repo), *args], capture=True).strip()


def facts(layout: Layout, root: Path, patch_sha256: str | None) -> None:
    """Write /work/facts.json for the host's R6 checks and the manifest (R8)."""
    checkouts: dict[str, set[str]] = {}
    locks: dict[str, str] = {}
    for dirpath, dirnames, filenames in os.walk(layout.src):
        dirnames.sort()
        here = Path(dirpath)
        if ".git" in dirnames or ".git" in filenames:
            if ".git" in dirnames:
                dirnames.remove(".git")
            url = git_text("facts", here, "config", "remote.origin.url")
            checkouts.setdefault(url, set()).add(
                git_text("facts", here, "rev-parse", "HEAD")
            )
        if "Cargo.lock" in filenames:
            locks[str((here / "Cargo.lock").relative_to(layout.work))] = sha256_file(
                here / "Cargo.lock"
            )
    lean = str(root / "bin" / "lean")
    packages = run("facts", ["dpkg-query", "-W"], capture=True)
    document = {
        "root": str(root.relative_to(layout.work)),
        "githash": run("facts", [lean, "--githash"], capture=True).strip(),
        "version": run("facts", [lean, "--version"], capture=True).strip(),
        "checkouts": {
            url: sorted(commits) for url, commits in sorted(checkouts.items())
        },
        "cargo_locks": dict(sorted(locks.items())),
        "lean_patch_sha256": patch_sha256,
        "packages_sha256": hashlib.sha256(packages.encode("utf-8")).hexdigest(),
    }
    (layout.work / "facts.json").write_text(
        json.dumps(document, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )


def fetch(job: Job, layout: Layout) -> None:
    """`cargo fetch --locked` against the read-only host clones under /in, into /cargo.

    leangz is always fetched; nanoda and con-ron only for the toolchain that builds them.
    A missing clone fails here, before the offline build could.
    """
    env = clean_env()
    env["CARGO_HOME"] = str(layout.cargo)
    names = FETCH_ALWAYS + (
        FETCH_FOR_CON_RON if job.version == CON_LECHE_VERSION else ()
    )
    for name in names:
        manifest = layout.inp / name / "Cargo.toml"
        if not manifest.is_file():
            raise StepError(f"fetch: {manifest} is missing")
        run(
            "fetch",
            ["cargo", "fetch", "--locked", "--manifest-path", str(manifest)],
            cwd=manifest.parent,
            env=env,
        )


def build(job: Job, layout: Layout) -> None:
    env = clean_env()
    env["CARGO_HOME"] = str(layout.work / "cargo")
    copy_cargo_cache(layout)
    copy_inputs(layout)
    patch_sha256 = apply_lean_patch(layout, job, env)
    build_leantar(layout, env)
    build_lean(layout, job, env)
    root = find_root(layout.prefix)
    if job.version == CON_LECHE_VERSION:
        con_leche(layout, root, env)
    if job.version == LEAN4EXPORT_VERSION:
        lean4export(layout, root, env)
    bundle_libraries(root)
    facts(layout, root, patch_sha256)


def main(argv: list[str], layout: Layout = DEFAULT_LAYOUT) -> int:
    if len(argv) != 2 or argv[0] not in ("fetch", "build"):
        print("usage: inner.py fetch|build JOB.json", file=sys.stderr)
        return 2
    try:
        job = load_job(Path(argv[1]))
        if argv[0] == "fetch":
            fetch(job, layout)
        else:
            build(job, layout)
    except StepError as exc:
        print(f"audit_toolchain_inner: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
