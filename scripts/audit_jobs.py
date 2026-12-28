"""A movable audit job as data: its text, its hash and its file name.

The hash compares runs made on different machines, so `render` is deterministic and
`parse` accepts exactly what `render` writes. Every path is a fixed name under `ROOT`.
Pure: no file system, no subprocess, standard library only.
"""

from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass
from pathlib import PurePosixPath

ROOT = PurePosixPath("/audit")
TOOLCHAIN = ROOT / "toolchain"  # the release
SOURCE = ROOT / "source"  # the source-built tree
PACKAGES = ROOT / "packages"  # one library root per package
SOL = ROOT / "sol"  # the solution's library root
LEAN4LEAN = ROOT / "bin" / "lean4lean"
MOVABLE_CHECKS = ("C9", "C15")

HEADER = "math-proofs audit job 1"
# `+` is for the toolchain's `libc++` libraries
PATH_CHARS = re.compile(r"[A-Za-z0-9_./+-]+", re.ASCII)
DOTTED = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
VARIABLE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
DIGEST = re.compile(r"[0-9a-f]{64}")


class JobError(ValueError):
    """A job, a job's text or a job's name that is refused."""


def _require(holds: object, reason: str) -> None:
    if not holds:
        raise JobError(reason)


def _check_name(name: str) -> None:
    _require(
        name in MOVABLE_CHECKS or DOTTED.fullmatch(name),
        f"not a check or a module: {name!r}",
    )


def _check_path(path: str) -> None:
    pure = PurePosixPath(path)
    _require(
        PATH_CHARS.fullmatch(path)
        and str(pure) == path
        and ".." not in pure.parts
        and ROOT in pure.parents,
        f"not a plain path under {ROOT}: {path!r}",
    )


def _check_value(value: str) -> None:
    """A printable value holds no line break, so it stays on its own line."""
    _require(value.isprintable(), f"not one printable line: {value!r}")


def _by_key(pairs: tuple[tuple[str, str], ...]) -> tuple[tuple[str, str], ...]:
    _require(len(dict(pairs)) == len(pairs), "a repeated path or variable")
    return tuple(sorted(pairs))


@dataclass(frozen=True)
class Job:
    """One checker process. `files` and `env` are kept sorted."""

    name: str
    checker: str
    args: tuple[str, ...]
    search_path: tuple[str, ...]
    env: tuple[tuple[str, str], ...]
    files: tuple[tuple[str, str], ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "env", _by_key(self.env))
        object.__setattr__(self, "files", _by_key(self.files))
        _check_name(self.name)
        self._check_command()
        self._check_files()

    def _check_command(self) -> None:
        for arg in self.args:
            _require(arg, "an empty argument")
            _check_value(arg)
        for name, value in self.env:
            _require(VARIABLE.fullmatch(name), f"not a variable name: {name!r}")
            _check_value(value)
        _require(self.search_path, "no search path")
        for entry in self.search_path:
            _check_path(entry)
        _require(
            dict(self.env).get("LEAN_PATH") == ":".join(self.search_path),
            "LEAN_PATH is not the search path",
        )

    def _check_files(self) -> None:
        for path, digest in self.files:
            _check_path(path)
            _require(DIGEST.fullmatch(digest), f"not a sha256: {digest!r}")
        _require(self.checker in dict(self.files), "the checker is not listed")


def render(job: Job) -> str:
    lines = [
        HEADER,
        f"name {job.name}",
        f"checker {job.checker}",
        *(f"arg {arg}" for arg in job.args),
        *(f"search {entry}" for entry in job.search_path),
        *(f"env {name}={value}" for name, value in job.env),
        *(f"{digest}  {path}" for path, digest in job.files),
    ]
    return "".join(f"{line}\n" for line in lines)


def _read(text: str) -> Job:
    """Sort the lines by key; `parse` judges their order and everything else."""
    keyed: dict[str, list[str]] = {
        key: [] for key in ("name", "checker", "arg", "search", "env")
    }
    files = []
    for line in text.split("\n")[1:-1]:
        key, _, value = line.partition(" ")
        if key in keyed:
            keyed[key].append(value)
        else:
            digest, _, path = line.partition("  ")
            files.append((path, digest))
    pairs = (value.partition("=") for value in keyed["env"])
    return Job(
        name="".join(keyed["name"][:1]),
        checker="".join(keyed["checker"][:1]),
        args=tuple(keyed["arg"]),
        search_path=tuple(keyed["search"]),
        env=tuple((name, value) for name, _, value in pairs),
        files=tuple(files),
    )


def parse(text: str) -> Job:
    """The job `text` describes, if `render` writes exactly `text` for it."""
    job = _read(text)
    _require(render(job) == text, "not the text of a job")
    return job


def job_hash(job: Job) -> str:
    return hashlib.sha256(render(job).encode()).hexdigest()


def _entries(job: Job) -> dict[str, object]:
    return {
        "name": job.name,
        "checker": job.checker,
        "args": job.args,
        "search_path": job.search_path,
        **{f"env {name}": value for name, value in job.env},
        **dict(job.files),
    }


def differences(a: Job, b: Job) -> list[str]:
    """The entries that differ: a field, `env <variable>` or a file's path."""
    one, other = _entries(a), _entries(b)
    fields = ["name", "checker", "args", "search_path"]
    rest = sorted((one.keys() | other.keys()) - set(fields))
    return [key for key in fields + rest if one.get(key) != other.get(key)]


def file_name(name: str) -> str:
    _check_name(name)
    return f"{name}.job.txt"
