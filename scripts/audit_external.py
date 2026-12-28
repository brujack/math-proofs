"""Audit an externally published Lean proof family (spec 2026-12-16-external-proof-audit).

Scope so far: load and validate the reviewed inputs (`audits/<family>/audit.json`,
`audits/tools.json`), parse Lean module headers, compute the solution closure, build
the bwrap wrapper (R6), run commands under it with a timeout and peak-RSS capture
(R19, host cgroup), the S0 sandbox self-test (R7), checks C1 to C19 (C15 to C17 after the
source-toolchain attestation) and the runner that sequences them and writes `results.json`, `--pins` (S0, the fetches and the closure
only) and `--record` (publish a finished run into `docs/audits/`). Standard library only
(R24).

Exit codes of `main` (R1): 0 pass, 1 fail or a `--checks` subset, 2 invalid input or
usage, 3 error, 4 away (everything run here passed, something was not run here).
`--partial` only validates a partial `audit.json`.
"""

from __future__ import annotations

import argparse
import contextlib
import dataclasses
import datetime
import errno
import hashlib
import itertools
import json
import math
import os
import posixpath
import re
import resource
import shlex
import shutil
import signal
import socket
import stat
import subprocess
import sys
import tempfile
import threading
import time
from collections import deque
from collections.abc import Callable, Iterable, Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from typing import Any, NamedTuple

import audit_jobs
import audit_mathlib
import audit_sources
import audit_toolchain
from audit_jobs import MOVABLE_CHECKS
from audit_toolchain import HEX40, HEX64, HTTPS_URL, file_sha256

PLACEHOLDER = "<64 hex>"
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
DOTTED = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
OPTION_STRING = re.compile(r"[A-Za-z0-9_.:-]*", re.ASCII)
INT_LIMIT = 2**63
FAMILY = re.compile(r"[a-z0-9][a-z0-9-]*")
TOOLCHAIN = re.compile(
    r"leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+(?:-rc[0-9]+)?", re.ASCII
)

TOP_REQUIRED = (
    "family",
    "repo",
    "sha",
    "subdir",
    "module_prefix",
    "closure_roots",
    "toolchain",
    "mathlib_rev",
    "mathlib_packages",
    "lean_options",
    "expected_modules",
    "comparators",
    "sanity",
    "sanity_theorems",
)
TOP_OPTIONAL = (
    "expected_dupskips",
    "expected_dupproofs",
    "expected_empty_modules",
    "statement_sources",
    "manifest",
    "library_options",
    "time_limits",
    "needs_memory_gib",
)
MANIFEST_NAME = "lake-manifest.json"
TOP_PARTIAL = (
    "family",
    "repo",
    "sha",
    "subdir",
    "module_prefix",
    "closure_roots",
    "comparators",
)
CMP_REQUIRED = (
    "name",
    "config",
    "config_sha256",
    "challenge",
    "challenge_sha256",
    "challenge_module",
    "solution_module",
    "theorem_names",
    "targets",
)
CMP_OPTIONAL = (
    "reference_challenge_export_sha256",
    "reference_solution_export_sha256",
    "challenge_source",
)
CMP_PARTIAL = ("name", "config", "challenge")
CMP_HASHES = (
    "config_sha256",
    "challenge_sha256",
    "reference_challenge_export_sha256",
    "reference_solution_export_sha256",
)
ALLOWED_TOP = ("Mathlib", "Init", "Std", "Lean")
TOOL_NAMES = ("lean4export", "lean4lean")
TOOL_KEYS = ("url", "commit", "patch", "patch_sha256")


class ConfigError(Exception):
    """A reviewed input is missing, unreadable or invalid."""


class SetupError(Exception):
    """The fetched source tree cannot be audited (R4)."""


class ToolError(SetupError):
    """A tool could not start or timed out: no judgment was reached (R18)."""


def first_items(items: Sequence[str], limit: int, sep: str = ", ") -> str:
    """The first `limit` items, and how many a message leaves out, so that a cut list
    never reads as a whole one."""
    more = f" (and {len(items) - limit} more)" if len(items) > limit else ""
    return (sep.join(items[:limit]) or "none") + more


class Away(Exception):
    """Everything that ran here passed; something was not run here."""


@dataclass(frozen=True)
class Comparator:
    name: str
    config: str
    challenge: str
    config_sha256: str | None = None
    challenge_sha256: str | None = None
    challenge_module: str | None = None
    solution_module: str | None = None
    theorem_names: tuple[str, ...] = ()
    targets: str | None = None
    reference_challenge_export_sha256: str | None = None
    reference_solution_export_sha256: str | None = None
    # "audits": config and challenge are this repo's, under audits/<family>/
    challenge_source: str = "repo"


@dataclass(frozen=True)
class AuditConfig:
    family: str
    repo: str
    sha: str
    subdir: str
    module_prefix: str
    closure_roots: tuple[str, ...]
    comparators: tuple[Comparator, ...]
    toolchain: str | None = None
    mathlib_rev: str | None = None
    mathlib_packages: int | None = None
    lean_options: tuple[tuple[str, bool | int | str], ...] | None = None
    expected_modules: int | None = None
    sanity: str | None = None
    sanity_theorems: tuple[str, ...] = ()
    expected_dupskips: tuple[str, ...] = ()
    expected_dupproofs: tuple[str, ...] = ()
    expected_empty_modules: tuple[str, ...] = ()
    statement_sources: tuple[audit_sources.StatementSource, ...] = ()
    manifest: str | None = None
    library_options: tuple[
        tuple[str, tuple[tuple[str, bool | int | str], ...]], ...
    ] = ()
    time_limits: tuple[tuple[str, int], ...] = ()
    # by C9, C15 or module: the GiB it is run with, or recorded `away` without
    needs_memory_gib: tuple[tuple[str, int], ...] = ()


@dataclass(frozen=True)
class Tool:
    url: str
    commit: str
    patch: str | None = None
    patch_sha256: str | None = None


@dataclass(frozen=True)
class ToolPins:
    lean4export: Tool | None
    lean4lean: Tool


def _read_object(path: Path, where: str) -> dict[str, Any]:
    return audit_toolchain.read_json_object(path, where, ConfigError)


def _require(
    obj: dict[str, Any], required: Sequence[str], optional: Sequence[str], where: str
) -> None:
    for key in required:
        if key not in obj:
            raise ConfigError(f"{where}: missing key {key}")
    allowed = set(required) | set(optional)
    for key in obj:
        if key not in allowed:
            raise ConfigError(f"{where}: unknown key {key}")


def _text(obj: dict[str, Any], key: str, where: str) -> str:
    value = obj[key]
    if not isinstance(value, str) or not value:
        raise ConfigError(f"{where}: {key} must be a non-empty string")
    return value


def _matching(
    obj: dict[str, Any], key: str, pattern: re.Pattern[str], what: str, where: str
) -> str | None:
    if key not in obj:
        return None
    value = _text(obj, key, where)
    if not pattern.fullmatch(value):
        raise ConfigError(f"{where}: {key} {value!r} is not {what}")
    return value


def _rel_path(obj: dict[str, Any], key: str, where: str) -> str | None:
    """A relative POSIX path of printable ASCII with no empty, `.` or `..` part."""
    if key not in obj:
        return None
    value = _text(obj, key, where)
    printable = all(0x20 <= ord(c) <= 0x7E for c in value)
    parts = value.split("/")
    bad = (
        PurePosixPath(value).is_absolute()
        or "\\" in value
        or not printable
        or any(part in ("", ".", "..") or part.startswith("-") for part in parts)
    )
    if bad:
        raise ConfigError(f"{where}: {key} {value!r} is not a plain relative path")
    return value


def _manifest_path(raw: dict[str, Any], where: str) -> str | None:
    """The optional `manifest` key: a plain relative path whose last part is `lake-manifest.json`."""
    value = _rel_path(raw, "manifest", where)
    if value is not None and value.split("/")[-1] != MANIFEST_NAME:
        raise ConfigError(
            f"{where}: manifest {value!r} does not end in {MANIFEST_NAME}"
        )
    return value


def _int(obj: dict[str, Any], key: str, where: str, minimum: int = 0) -> int | None:
    if key not in obj:
        return None
    value = obj[key]
    if isinstance(value, bool) or not isinstance(value, int) or value < minimum:
        raise ConfigError(f"{where}: {key} must be an integer of at least {minimum}")
    return value


def _strings(obj: dict[str, Any], key: str, where: str) -> tuple[str, ...] | None:
    if key not in obj:
        return None
    value = obj[key]
    if not isinstance(value, list) or not all(isinstance(v, str) and v for v in value):
        raise ConfigError(f"{where}: {key} must be a list of non-empty strings")
    return tuple(value)


def _dotted_list(obj: dict[str, Any], key: str, where: str) -> tuple[str, ...] | None:
    names = _strings(obj, key, where)
    for name in names or ():
        if not DOTTED.fullmatch(name):
            raise ConfigError(f"{where}: {key} entry {name!r} is not a Lean name")
    return names


def _hash(obj: dict[str, Any], key: str, where: str, *, partial: bool) -> str | None:
    if key not in obj:
        return None
    value = obj[key]
    if value == PLACEHOLDER:
        if not partial:
            raise ConfigError(f"{where}: {key} is still the {PLACEHOLDER} placeholder")
        return value
    if not isinstance(value, str) or not HEX64.fullmatch(value):
        raise ConfigError(f"{where}: {key} must be 64 lowercase hex characters")
    return value


def _hex40(obj: dict[str, Any], key: str, where: str) -> str | None:
    return _matching(obj, key, HEX40, "40 lowercase hex characters", where)


def _check_roots(prefix: str, roots: tuple[str, ...], where: str) -> None:
    for root in roots:
        head = root.partition(".")[0]
        if head != prefix or not DOTTED.fullmatch(root):
            raise ConfigError(
                f"{where}: closure root {root!r} is not a module under {prefix}"
            )


def _check_solution_module(prefix: str, module: str | None, where: str) -> None:
    if module is not None and module != prefix and not module.startswith(prefix + "."):
        raise ConfigError(f"{where}: solution_module {module!r} is not under {prefix}")


def _full_comparator_checks(cmp: Comparator, where: str) -> None:
    if not cmp.theorem_names:
        raise ConfigError(f"{where}: theorem_names must not be empty")


PRISTINE_TOOL_MODULES = ("Sanity", "lakefile", "AuditAxioms")
PRISTINE_TOOL_FILES = (
    "lakefile.toml",
    "lean-toolchain",
    "lake-manifest.json",
    "Sanity.lean",
)
DEPENDENCY_NAMESPACES = (
    "Mathlib",
    "Init",
    "Lean",
    "Std",
    "Lake",
    "Archive",
    "Counterexamples",
    "Batteries",
    "Aesop",
    "Qq",
    "ProofWidgets",
    "Plausible",
    "ImportGraph",
    "LeanSearchClient",
    "Cli",
)


def _challenge_source(raw: dict[str, Any], where: str) -> str:
    """ "repo" when the key is absent; the only value it may hold is "audits"."""
    if "challenge_source" not in raw:
        return "repo"
    if raw["challenge_source"] != "audits":
        raise ConfigError(f'{where}: challenge_source must be "audits" when given')
    return "audits"


def _check_audits_paths(cfg: AuditConfig, where: str) -> None:
    """An `audits` comparator's files are plain files directly in `audits/<family>/`."""
    for index, cmp in enumerate(cfg.comparators):
        if cmp.challenge_source != "audits":
            continue
        for key, rel in (("config", cmp.config), ("challenge", cmp.challenge)):
            if PurePosixPath(rel).parent != PurePosixPath("audits", cfg.family):
                raise ConfigError(
                    f"{where}: comparators[{index}]: {key} must be one file "
                    f"in audits/{cfg.family}/"
                )


def _load_comparator(
    raw: Any, index: int, prefix: str, file: str, *, partial: bool
) -> Comparator:
    where = f"{file}: comparators[{index}]"
    if not isinstance(raw, dict):
        raise ConfigError(f"{where}: not an object")
    _require(
        raw, CMP_PARTIAL if partial else CMP_REQUIRED, _cmp_optional(partial), where
    )
    hashes = {k: _hash(raw, k, where, partial=partial) for k in CMP_HASHES}
    cmp = Comparator(
        name=_matching(raw, "name", IDENT, "a plain identifier", where) or "",
        config=_rel_path(raw, "config", where) or "",
        challenge=_rel_path(raw, "challenge", where) or "",
        challenge_module=_matching(
            raw, "challenge_module", DOTTED, "a Lean name", where
        ),
        solution_module=_matching(raw, "solution_module", DOTTED, "a Lean name", where),
        theorem_names=_dotted_list(raw, "theorem_names", where) or (),
        targets=_rel_path(raw, "targets", where),
        challenge_source=_challenge_source(raw, where),
        **hashes,
    )
    _check_solution_module(prefix, cmp.solution_module, where)
    if cmp.challenge_module in PRISTINE_TOOL_MODULES:
        raise ConfigError(
            f"{where}: challenge_module {cmp.challenge_module!r} collides with a "
            "tool-written pristine file"
        )
    if (cmp.challenge_module or "").partition(".")[0] in DEPENDENCY_NAMESPACES:
        raise ConfigError(
            f"{where}: challenge_module {cmp.challenge_module!r} is in a dependency namespace"
        )
    if not partial:
        _full_comparator_checks(cmp, where)
    return cmp


def _cmp_optional(partial: bool) -> tuple[str, ...]:
    if partial:
        return tuple(k for k in CMP_REQUIRED if k not in CMP_PARTIAL) + CMP_OPTIONAL
    return CMP_OPTIONAL


def _load_comparators(
    raw: Any, prefix: str, file: str, *, partial: bool
) -> tuple[Comparator, ...]:
    if not isinstance(raw, list) or not raw:
        raise ConfigError(f"{file}: comparators must be a non-empty list")
    comparators = tuple(
        _load_comparator(c, i, prefix, file, partial=partial) for i, c in enumerate(raw)
    )
    names = [c.name for c in comparators]
    dupes = sorted({n for n in names if names.count(n) > 1})
    if dupes:
        dupe = dupes[0]
        raise ConfigError(f"{file}: duplicate comparator name {dupe}")
    _check_pristine_paths(comparators, file)
    return comparators


def _check_pristine_paths(comparators: tuple[Comparator, ...], file: str) -> None:
    """No two comparators share a challenge module or a config, and no config path is
    a file the tool writes into `pristine/` or a comparator's mapped challenge path."""
    modules = [c.challenge_module for c in comparators if c.challenge_module]
    for module in modules:
        if modules.count(module) > 1:
            raise ConfigError(f"{file}: duplicate challenge_module {module}")
    mapped = {m.replace(".", "/") + ".lean" for m in modules}
    configs = [c.config for c in comparators]
    for cfg in configs:
        if cfg in PRISTINE_TOOL_FILES or cfg in mapped or configs.count(cfg) > 1:
            raise ConfigError(
                f"{file}: config {cfg!r} collides with another pristine file"
            )


def _option_value(field: str, key: str, value: Any, where: str) -> bool | int | str:
    if isinstance(value, bool):
        return value
    if isinstance(value, int) and 0 <= value < INT_LIMIT:
        return value
    if isinstance(value, str) and OPTION_STRING.fullmatch(value):
        return value
    raise ConfigError(
        f"{where}: {field} value for {key} is not a bool, a 63-bit int or a plain string"
    )


def _refuse_nested(keys: Iterable[str], field: str, where: str) -> None:
    """No dotted key is under another."""
    for key in keys:
        under = sorted(other for other in keys if other.startswith(f"{key}."))
        if under:
            raise ConfigError(f"{where}: {field} key {under[0]} is under the key {key}")


def _options(
    options: Any, field: str, where: str
) -> tuple[tuple[str, bool | int | str], ...]:
    if not isinstance(options, dict):
        raise ConfigError(f"{where}: {field} must be an object")
    for key in options:
        if not DOTTED.fullmatch(key):
            raise ConfigError(f"{where}: {field} key {key!r} is not an option name")
    _refuse_nested(options, field, where)  # TOML cannot hold both
    return tuple(
        sorted((k, _option_value(field, k, v, where)) for k, v in options.items())
    )


def _load_options(
    raw: dict[str, Any], where: str
) -> tuple[tuple[str, bool | int | str], ...] | None:
    if "lean_options" not in raw:
        return None
    return _options(raw["lean_options"], "lean_options", where)


def _check_library_keys(keys: Iterable[str], where: str) -> None:
    """Module names, none under another: Lake gives a module one library's options."""
    for key in keys:
        if not DOTTED.fullmatch(key):
            raise ConfigError(
                f"{where}: library_options key {key!r} is not a module name"
            )
    _refuse_nested(keys, "library_options", where)


def _load_library_options(
    raw: dict[str, Any], where: str
) -> tuple[tuple[str, tuple[tuple[str, bool | int | str], ...]], ...]:
    libraries = raw.get("library_options", {})
    if not isinstance(libraries, dict):
        raise ConfigError(f"{where}: library_options must be an object")
    _check_library_keys(libraries, where)
    loaded = []
    for module in sorted(libraries):
        field = f"library_options[{module}]"
        options = _options(libraries[module], field, where)
        if not options:
            raise ConfigError(f"{where}: {field} must not be empty")
        loaded.append((module, options))
    return tuple(loaded)


def _under_prefix(name: str, prefix: str) -> bool:
    """A dotted module name at or below `prefix`."""
    under = name == prefix or name.startswith(f"{prefix}.")
    return under and DOTTED.fullmatch(name) is not None


def _check_limit_key(key: str, prefix: str, where: str) -> None:
    """A check that reads its deadline, or a module name."""
    if key in UNTIMED_CHECKS:
        raise ConfigError(
            f"{where}: time_limits key {key}: the check has no time limit"
        )
    if key not in CHECKS and not _under_prefix(key, prefix):
        raise ConfigError(
            f"{where}: time_limits key {key!r} is not a check id or a module"
        )


def _load_time_limits(
    raw: dict[str, Any], prefix: str, where: str
) -> tuple[tuple[str, int], ...]:
    limits = raw.get("time_limits", {})
    if not isinstance(limits, dict):
        raise ConfigError(f"{where}: time_limits must be an object")
    for key, seconds in limits.items():
        _check_limit_key(key, prefix, where)
        if type(seconds) is not int or not 0 < seconds < INT_LIMIT:
            raise ConfigError(
                f"{where}: time_limits value for {key} is not a positive integer"
            )
    return tuple(sorted(limits.items()))


def _load_needs(
    raw: dict[str, Any], prefix: str, where: str
) -> tuple[tuple[str, int], ...]:
    needs = raw.get("needs_memory_gib", {})
    if not isinstance(needs, dict):
        raise ConfigError(f"{where}: needs_memory_gib must be an object")
    for key, gib in needs.items():
        if key not in MOVABLE_CHECKS and not _under_prefix(key, prefix):
            raise ConfigError(
                f"{where}: needs_memory_gib key {key!r} is not C9, C15 or a module"
            )
        if type(gib) is not int or not 0 < gib < INT_LIMIT:
            raise ConfigError(
                f"{where}: needs_memory_gib value for {key} is not a positive integer"
            )
    return tuple(sorted(needs.items()))


def _immovable(cfg: AuditConfig, names: Iterable[str]) -> str:
    """Why one of `names` cannot be away from home, else ""."""
    wanted = set(names)
    checks = sorted(wanted & set(MOVABLE_CHECKS))
    solutions = len(set(_solution_modules(cfg)))
    if checks and solutions != 1:
        return (
            f"{checks[0]} can be away only in a family with one solution module, "
            f"not {solutions}"
        )
    listed = sorted(wanted & set(cfg.expected_empty_modules))
    if listed:
        return f"{listed[0]} is in expected_empty_modules and cannot be away"
    return ""


def _check_needs(cfg: AuditConfig, where: str) -> None:
    reason = _immovable(cfg, dict(cfg.needs_memory_gib))
    if reason:
        raise ConfigError(f"{where}: needs_memory_gib: {reason}")


def _load_sorted(raw: dict[str, Any], key: str, where: str) -> tuple[str, ...]:
    """A sorted list without repeats; an absent key is the empty list."""
    names = _strings(raw, key, where) or ()
    if list(names) != sorted(set(names)):
        raise ConfigError(f"{where}: {key} must be sorted and unique")
    return names


def _load_dupproofs(raw: dict[str, Any], prefix: str, where: str) -> tuple[str, ...]:
    """Entries `<module>: <name>`, split at the first `": "`."""
    entries = _load_sorted(raw, "expected_dupproofs", where)
    for entry in entries:
        module, _, name = entry.partition(": ")
        if not _under_prefix(module, prefix) or name.splitlines() != [name]:
            raise ConfigError(
                f"{where}: expected_dupproofs entry {entry!r} is not `<module>: <name>`"
            )
    return entries


def _load_empty_modules(
    raw: dict[str, Any], prefix: str, where: str
) -> tuple[str, ...]:
    """Module names; whether each is in the closure is C10's question."""
    modules = _load_sorted(raw, "expected_empty_modules", where)
    for module in modules:
        if not _under_prefix(module, prefix):
            raise ConfigError(
                f"{where}: expected_empty_modules entry {module!r} "
                f"is not a module under {prefix}"
            )
    return modules


def _load_family(raw: dict[str, Any], path: Path, where: str) -> str:
    family = _matching(raw, "family", FAMILY, "a lowercase slug", where) or ""
    if family != path.parent.name:
        raise ConfigError(f"{where}: family {family!r} differs from its directory name")
    return family


def _https(raw: dict[str, Any], key: str, where: str) -> str:
    value = _text(raw, key, where)
    if not HTTPS_URL.fullmatch(value):
        raise ConfigError(f"{where}: {key} must be an https:// URL of printable ASCII")
    return value


def load_config(path: Path, *, partial: bool = False) -> AuditConfig:
    """Load `audit.json`. `partial` is the `--pins` shape: placeholders allowed, few keys."""
    where = f"{path.parent.name}/{path.name}"
    raw = _read_object(path, where)
    optional = TOP_OPTIONAL + (
        tuple(k for k in TOP_REQUIRED if k not in TOP_PARTIAL) if partial else ()
    )
    _require(raw, TOP_PARTIAL if partial else TOP_REQUIRED, optional, where)
    roots = _strings(raw, "closure_roots", where) or ()
    if not roots:
        raise ConfigError(f"{where}: closure_roots must not be empty")
    prefix = _matching(raw, "module_prefix", IDENT, "a plain identifier", where) or ""
    _check_roots(prefix, roots, where)
    cfg = AuditConfig(
        family=_load_family(raw, path, where),
        repo=_https(raw, "repo", where),
        sha=_hex40(raw, "sha", where) or "",
        subdir=_rel_path(raw, "subdir", where) or "",
        module_prefix=prefix,
        closure_roots=roots,
        comparators=_load_comparators(
            raw["comparators"], prefix, where, partial=partial
        ),
        toolchain=_matching(
            raw, "toolchain", TOOLCHAIN, "a leanprover/lean4:vX.Y.Z toolchain", where
        ),
        mathlib_rev=_hex40(raw, "mathlib_rev", where),
        mathlib_packages=_int(raw, "mathlib_packages", where, 1),
        lean_options=_load_options(raw, where),
        expected_modules=_int(raw, "expected_modules", where, 1),
        sanity=_rel_path(raw, "sanity", where),
        sanity_theorems=_dotted_list(raw, "sanity_theorems", where) or (),
        expected_dupskips=_load_sorted(raw, "expected_dupskips", where),
        expected_dupproofs=_load_dupproofs(raw, prefix, where),
        expected_empty_modules=_load_empty_modules(raw, prefix, where),
        manifest=_manifest_path(raw, where),
        library_options=_load_library_options(raw, where),
        time_limits=_load_time_limits(raw, prefix, where),
        needs_memory_gib=_load_needs(raw, prefix, where),
        statement_sources=audit_sources.load_sources(
            raw.get("statement_sources"),
            [c["name"] for c in raw["comparators"]],
            where,
            partial=partial,
            error=ConfigError,
        ),
    )
    _check_audits_paths(cfg, where)
    if not partial:  # a partial one may not name its solution module yet
        _check_needs(cfg, where)
    return cfg


def _load_tool(raw: Any, name: str, where: str) -> Tool:
    where = f"{where}: {name}"
    if not isinstance(raw, dict):
        raise ConfigError(f"{where}: not an object")
    _require(raw, ("url", "commit"), ("patch", "patch_sha256"), where)
    if ("patch" in raw) != ("patch_sha256" in raw):
        raise ConfigError(f"{where}: patch and patch_sha256 come together")
    return Tool(
        url=_https(raw, "url", where),
        commit=_hex40(raw, "commit", where) or "",
        patch=_rel_path(raw, "patch", where),
        patch_sha256=_matching(
            raw, "patch_sha256", HEX64, "64 lowercase hex characters", where
        ),
    )


CORE_EXPORTER_FROM = (4, 35, 0)
MODULE_SYSTEM_ADVISORY_FROM = (4, 36, 0)
TOOLCHAIN_VERSION = re.compile(
    r"leanprover/lean4:v([0-9]+)\.([0-9]+)\.([0-9]+)(-rc[0-9]+)?", re.ASCII
)


def _release_version(toolchain: str) -> tuple[int, int, int]:
    """The (major, minor, patch) of a release toolchain; anything else is a ConfigError."""
    found = TOOLCHAIN_VERSION.fullmatch(toolchain)
    if found is None:
        raise ConfigError(
            f"toolchain {toolchain!r}: not leanprover/lean4:vMAJOR.MINOR.PATCH"
        )
    if found.group(4) is not None:
        raise ConfigError(
            f"{toolchain}: audits pin release toolchains only; an -rc toolchain is refused"
        )
    major, minor, patch = (int(part) for part in found.groups()[:3])
    return major, minor, patch


def _core_exporter(toolchain: str) -> bool:
    """True when Lean core ships `leanexport` (v4.35.0 and later)."""
    return _release_version(toolchain) >= CORE_EXPORTER_FROM


def _module_system_toolchain(toolchain: str) -> bool:
    """True when C3 accepts Lake's module-system advisory on a challenge (R19, v4.36.0+)."""
    return _release_version(toolchain) >= MODULE_SYSTEM_ADVISORY_FROM


def load_tools(path: Path, toolchain: str) -> ToolPins:
    """Return the validated tool pins for one audited toolchain from `tools.json`.

    `lean4export` is required below v4.35.0 and refused from v4.35.0, where Lean core
    ships `leanexport`.
    """
    where = f"{path.parent.name}/{path.name}"
    entry = _read_object(path, where).get(toolchain)
    if not isinstance(entry, dict):
        raise ConfigError(f"{where}: no tool pins for toolchain {toolchain}")
    core = _core_exporter(toolchain)
    if core and "lean4export" in entry:
        raise ConfigError(
            f"{where}: {toolchain}: lean4export is in core from v4.35.0; "
            "remove the lean4export pin"
        )
    names = ("lean4lean",) if core else TOOL_NAMES
    _require(entry, names, ("source",), f"{where}: {toolchain}")
    # `source` is validated by audit_toolchain.load_source_pins; C9, C11 and C12 never read it.
    if "source" in entry and not isinstance(entry["source"], dict):
        raise ConfigError(f"{where}: {toolchain}: source is not an object")
    pins = ToolPins(
        lean4export=None
        if core
        else _load_tool(entry["lean4export"], "lean4export", where),
        lean4lean=_load_tool(entry["lean4lean"], "lean4lean", where),
    )
    if pins.lean4lean.patch is None:
        raise ConfigError(f"{where}: lean4lean needs patch and patch_sha256")
    return pins


# ---- Lean header parser and solution closure (R4, R5) ----
#
# Lean v4.34.1 and v4.36.0 (611c117) have the same header grammar, `optional module >>
# optional prelude >> many import` with `import := [public] [meta] "import" [all] ident`
# (v4.36.0 Parser/Module/Syntax.lean). Anything else in the header is refused (fail
# closed); the first token that is not an import ends the header. Tests pin both
# euclid headers (test_euclid_headers_at_v4_36_0).

TOKEN = re.compile(r"(?:(?!--|/-)\S)+")
MODIFIER_ORDERS = ((), ("public",), ("meta",), ("public", "meta"))
MAX_SOURCE_BYTES = 16 * 1024 * 1024
MAX_MANIFEST_BYTES = 64 << 20  # manifest.txt only: the BSD build's is 30 MB
DOC_COMMENT_STARTS = ("/--", "/-!")


@dataclass(frozen=True)
class Header:
    imports: tuple[str, ...]
    has_commands: bool


def _block_end(text: str, pos: int) -> int:
    """Return the index after the (nested) block comment opening at `pos`."""
    depth = 0
    while pos < len(text):
        if text.startswith("/-", pos):
            depth += 1
            pos += 2
        elif text.startswith("-/", pos):
            depth -= 1
            pos += 2
            if depth == 0:
                return pos
        else:
            pos += 1
    raise SetupError("module header has an unterminated block comment (R5)")


def _skip_trivia(text: str, pos: int) -> int:
    """Skip spaces, line feeds, `--` comments and plain block comments."""
    while pos < len(text):
        char = text[pos]
        if char in " \n":
            pos += 1
        elif char.isspace() or char in "\r\ufeff":
            raise SetupError(
                f"module header has a character {char!r} Lean does not accept as whitespace (R5)"
            )
        elif text.startswith(DOC_COMMENT_STARTS, pos):
            break
        elif text.startswith("/-", pos):
            pos = _block_end(text, pos)
        elif text.startswith("--", pos):
            end = text.find("\n", pos)
            pos = len(text) if end < 0 else end
        else:
            break
    return pos


def _next_token(text: str, pos: int) -> tuple[str | None, int]:
    """Return the next header token (None at end of text) and the index after it."""
    start = _skip_trivia(text, pos)
    if start >= len(text):
        return None, start
    match = TOKEN.match(text, start)
    if match is None:
        return text[start : start + 2], start + 2
    if match.group().startswith("-/"):
        raise SetupError("module header has a stray block comment terminator (R5)")
    return match.group(), match.end()


def _import_name(text: str, pos: int) -> tuple[str, bool, int]:
    """Read `[all] ident` after an `import` keyword; return the name, the `all` flag, the end."""
    token, pos = _next_token(text, pos)
    is_all = token == "all"
    if is_all:
        token, pos = _next_token(text, pos)
    if token is None:
        raise SetupError("module header has an import without a module name (R5)")
    return token, is_all, pos


def _modifiers(
    text: str, token: str | None, pos: int
) -> tuple[tuple[str, ...], str | None, int]:
    mods: list[str] = []
    while token in ("public", "meta"):
        mods.append(token)
        token, pos = _next_token(text, pos)
    return tuple(mods), token, pos


def _check_import_rules(mods: tuple[str, ...], is_all: bool, module: bool) -> None:
    """Apply Lean's `Parser/Module.lean` rules for modifiers and `all`."""
    if mods not in MODIFIER_ORDERS:
        raise SetupError(
            f"module header has import modifiers {' '.join(mods)!r} in an order Lean rejects (R5)"
        )
    if (mods or is_all) and not module:
        raise SetupError("`public`, `meta` and `import all` require `module` (R5)")
    if is_all and "public" in mods:
        raise SetupError("`import all` cannot be `public` (R5)")


def parse_header(text: str) -> Header:
    """Parse the module header per Lean's grammar; refuse what Lean would refuse (R5)."""
    text = text.replace("\r\n", "\n")
    imports: list[str] = []
    seen_module = False
    pos = 0
    while True:
        token, after = _next_token(text, pos)
        if token is None:
            return Header(tuple(imports), False)
        if token == "prelude":
            raise SetupError("module header uses `prelude` (R5)")
        if token == "module" and not seen_module and not imports:
            seen_module, pos = True, after
            continue
        mods, token, after = _modifiers(text, token, after)
        if token != "import":
            return Header(tuple(imports), True)
        name, is_all, pos = _import_name(text, after)
        _check_import_rules(mods, is_all, seen_module)
        imports.append(name)


def _check_module_name(name: str, where: str) -> list[str]:
    parts = name.split(".")
    for part in parts:
        if IDENT.fullmatch(part) is None:
            raise SetupError(
                f"{where}: module name {name!r} has a component that is not a plain identifier"
            )
    return parts


def _lstat_dir(path: Path, rel: str) -> None:
    try:
        info = path.lstat()
    except OSError as exc:
        raise SetupError(f"{rel}: cannot be read: {exc.strerror}") from exc
    if stat.S_ISLNK(info.st_mode):
        raise SetupError(f"{rel} is a symlink")


def _read_fd(path: Path, rel: str, limit: int = MAX_SOURCE_BYTES) -> bytes:
    """Open without following a symlink or blocking, fstat the fd, then read it."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise SetupError(f"{rel} is a symlink") from exc
        raise SetupError(f"{rel}: cannot be read: {exc.strerror}") from exc
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode):
            raise SetupError(f"{rel} is not a regular file")
        if info.st_size > limit:
            raise SetupError(f"{rel} is larger than {limit >> 20} MiB")
        with os.fdopen(fd, "rb", closefd=False) as handle:
            return handle.read()
    finally:
        os.close(fd)


def _read_bytes(root: Path, names: list[str], limit: int = MAX_SOURCE_BYTES) -> bytes:
    """Read a file below root, refusing symlinks, non-regular files and oversize files."""
    rel = "/".join(names)
    current = root
    for part in names[:-1]:
        current = current / part
        _lstat_dir(current, rel)
    return _read_fd(current / names[-1], rel, limit)


def _read_source(src_root: Path, parts: list[str]) -> str:
    """Read a module file as UTF-8 text through `_read_bytes`."""
    names = [*parts[:-1], parts[-1] + ".lean"]
    rel = "/".join(names)
    data = _read_bytes(src_root, names)
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise SetupError(f"{rel}: cannot be read as UTF-8 text: {exc}") from exc


def _origin(name: str, importer: str | None) -> str:
    return f"root {name}" if importer is None else f"{importer} imports {name}"


def compute_closure(src_root: Path, roots: list[str], prefix: str) -> dict[str, Header]:
    """Walk the imports of `roots` through `prefix` modules and return every header (R4)."""
    allowed = (prefix, *ALLOWED_TOP)
    closure: dict[str, Header] = {}
    pending: deque[tuple[str, str | None]] = deque((root, None) for root in roots)
    while pending:
        name, importer = pending.popleft()
        if name in closure:
            continue
        where = _origin(name, importer)
        parts = _check_module_name(name, where)
        if parts[0] not in allowed:
            raise SetupError(f"{where}: top-level name {parts[0]!r} is not allowed")
        if parts[0] != prefix:
            if importer is None:
                raise SetupError(f"{where} is outside the module prefix {prefix}")
            continue
        try:
            header = parse_header(_read_source(src_root, parts))
        except SetupError as exc:
            raise SetupError(f"{where}: {exc}") from exc
        closure[name] = header
        pending.extend((imported, name) for imported in header.imports)
    return closure


# --- Sandbox (R6), process runner (R19) and S0 (R7) ---------------------------------

SANDBOX_PATH = "/home/audit/.elan/bin:/usr/bin:/bin"
GLIBC_TUNABLES = "glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1"
SYMLINKS = (
    ("usr/bin", "/bin"),
    ("usr/sbin", "/sbin"),
    ("usr/lib", "/lib"),
    ("usr/lib64", "/lib64"),
)
TMPFS_SIZES = (("/tmp", 4 * 2**30), ("/run", 64 * 2**20), ("/var", 64 * 2**20))
# First thing the in-sandbox shell prints: bwrap's own setup failures cannot produce it.
READY_LINE = "audit-sandbox-ready"
READY_WRAPPER = f'printf "%s\\n" {READY_LINE}; exec "$@"'
# Runs on the host inside the check's scope, after the command: the scope's cgroup
# holds the whole process tree, so memory.peak is a figure audited code cannot forge.
SCOPE_WRAPPER = (
    'out=$1; shift; "$@"; rc=$?; '
    "cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); "
    '{ printf "peak=%s\\n" "$(cat "$cg/memory.peak")"; '
    'printf "oom=%s\\n" "$(sed -n "s/^oom_kill //p" "$cg/memory.events")"; } '
    '> "$out"; exit $rc'
)
UNIT_LABEL = re.compile(r"[A-Za-z0-9]+")
UNIT_COUNTER = itertools.count(1)
HEAD_BYTES = 8 * 2**20
TAIL_BYTES = 2**20
KILL_WAIT = 10
FILE_SIZE_LIMIT = (
    16 * 2**30
)  # RLIMIT_FSIZE of every child: one file cannot fill the disk
SIGNAL_EXIT_RANGE = range(129, 193)  # 128 + n, as a shell reports a signalled child
S0_ENVIRONMENT = {"HOME", "PATH", "LANG", "GLIBC_TUNABLES", "PWD"}
CURL_PROBE = ["curl", "-sS", "-m5", "-o", "/dev/null", "http://1.1.1.1/"]
CURL_UNREACHABLE = 7
CLIENT_REFUSED = 3
NOT_RUNNABLE = (126, 127)
SCOPE_ALLOCATION = "b = bytearray(b'x' * (8 << 20))"


class ProbeError(Exception):
    """A step could not reach a judgment (tool missing, timeout): status `error`."""


class MeasurementError(ProbeError):
    """A step's memory could not be bounded or measured: the host cgroup measurement
    (R19) could not be taken, too little memory is available to start a step, or
    /proc/meminfo cannot be read."""


@dataclass(frozen=True)
class Sandbox:
    """What one sandboxed step may see and write (R6)."""

    run_dir: Path
    tools_dir: Path
    elan_dir: Path
    writable: tuple[str, ...] = ()
    overlay_tree: str | None = None
    tunables: bool = True
    share_net: bool = False
    scope: bool = True
    # R11: (host tree root, elan directory name) bound read-only at /src-tc/<name>
    src_trees: tuple[tuple[Path, str], ...] = ()
    # R11 amendment: C15 to C17 bind no elan directory, so no release binary is reachable
    bind_elan: bool = True
    # False: the run directory is not bound at /w, only the `writable` paths are (C19)
    bind_run: bool = True
    # further environment variables, after the fixed ones
    env: tuple[tuple[str, str], ...] = ()
    # the scope's MemoryMax; None: what is available when the step starts, less the reserve
    memory_max: int | None = None


def _tree_binds(sb: Sandbox) -> list[str]:
    """The elan, tools, run-directory and source-tree binds (R6, R11)."""
    opts: list[str] = []
    if sb.bind_elan:
        opts += ["--dir", "/home/audit"]
        opts += ["--ro-bind", str(sb.elan_dir), "/home/audit/.elan"]
    opts += ["--ro-bind", str(sb.tools_dir), "/tools"]
    if sb.bind_run:
        opts += ["--ro-bind", str(sb.run_dir), "/w"]
    for host_root, name in sb.src_trees:
        opts += ["--ro-bind", str(host_root), f"/src-tc/{name}"]
    return opts


def system_options(share_net: bool = False) -> list[str]:
    """The R6 wrapper's options that no audit tree is part of."""
    opts = ["--unshare-all"]
    if share_net:
        opts.append("--share-net")
    opts += ["--new-session", "--die-with-parent", "--clearenv", "--hostname", "audit"]
    opts += ["--ro-bind", "/usr", "/usr"]
    for target, link in SYMLINKS:
        opts += ["--symlink", target, link]
    for path in ("/etc/ld.so.cache", "/etc/ssl", "/etc/alternatives"):
        opts += ["--ro-bind", path, path]
    opts += ["--proc", "/proc", "--dev", "/dev"]
    for path, size in TMPFS_SIZES:
        opts += ["--size", str(size), "--tmpfs", path]
    return opts


def _fixed_env(tunables: bool) -> list[tuple[str, str]]:
    """The variables every step gets, before the sandbox's own."""
    env = [("HOME", "/home/audit"), ("PATH", SANDBOX_PATH), ("LANG", "C.UTF-8")]
    if tunables:
        env.append(("GLIBC_TUNABLES", GLIBC_TUNABLES))
    return env


def bwrap_options(sb: Sandbox) -> list[str]:
    """Every bwrap option of the R6 wrapper; no host path is a destination."""
    opts = system_options(sb.share_net)
    opts += _tree_binds(sb)
    for rel in sb.writable:
        opts += ["--bind", f"{sb.run_dir}/{rel}", f"/w/{rel}"]
    if sb.overlay_tree is not None:
        opts += ["--overlay-src", f"{sb.run_dir}/pristine/.lake/packages"]
        opts += ["--tmp-overlay", f"/w/{sb.overlay_tree}/.lake/packages"]
    for name, value in (*_fixed_env(sb.tunables), *sb.env):
        opts += ["--setenv", name, value]
    return opts


def bwrap_argv(sb: Sandbox) -> list[str]:
    """The R6 wrapper as one logical argv, ending in `--` (execution passes the
    options through `--args FD` instead, see `run_sandboxed`)."""
    return ["nice", "-n", "10", "bwrap", *bwrap_options(sb), "--"]


@dataclass
class Proc:
    rc: int
    out: str
    err: str
    peak_rss_kb: int | None
    timed_out: bool
    signal: int | None
    oom_killed: bool = False
    truncated_bytes: int = 0
    started: bool = True


def _read_bounded(stream: Any) -> tuple[str, int]:
    """First HEAD_BYTES and last TAIL_BYTES of a captured stream, and the bytes cut."""
    size = stream.seek(0, os.SEEK_END)
    stream.seek(0)
    if size <= HEAD_BYTES + TAIL_BYTES:
        data, cut = stream.read(), 0
    else:
        head = stream.read(HEAD_BYTES)
        stream.seek(size - TAIL_BYTES)
        data, cut = head + stream.read(), size - HEAD_BYTES - TAIL_BYTES
    return data.decode("utf-8", errors="replace"), cut


LIVE_GROUPS: set[int] = set()
LIVE_LOCK = threading.Lock()
STOPPING = threading.Event()


def _kill_groups() -> None:
    """SIGKILL every process group `run` has started and not yet finished."""
    with LIVE_LOCK:
        groups = list(LIVE_GROUPS)
    for pgid in groups:
        with contextlib.suppress(ProcessLookupError):  # group already gone
            os.killpg(pgid, signal.SIGKILL)


def kill_live_groups() -> None:
    """Stop the audit: refuse every later `run` and SIGKILL the live groups (interrupts)."""
    with LIVE_LOCK:
        STOPPING.set()
    _kill_groups()


def _kill_group(child: subprocess.Popen[bytes]) -> None:
    with contextlib.suppress(ProcessLookupError):  # group already gone
        os.killpg(child.pid, signal.SIGKILL)
    try:
        child.wait(timeout=KILL_WAIT)
    except subprocess.TimeoutExpired:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(child.pid, signal.SIGKILL)


@dataclass(frozen=True)
class Attach:
    """What a caller of `run` ties to the child besides its command."""

    pass_fds: tuple[int, ...] = ()
    # called with the child's pid when it timed out, before its group is killed
    before_kill: Callable[[int], None] | None = None


NO_ATTACH = Attach()


def _wait(child: subprocess.Popen[bytes], timeout: float, attach: Attach) -> bool:
    """True when the child had to be killed for running past the timeout."""
    try:
        child.wait(timeout=timeout)
    except subprocess.TimeoutExpired:
        if attach.before_kill is not None:
            attach.before_kill(child.pid)
        _kill_group(child)
        return True
    return False


def _limit_file_size(pid: int) -> None:
    """Cap every file the child (and what it spawns) may write. Applied right after the
    spawn: `preexec_fn` is unsafe with threads, and a write that already went past the
    limit simply fails on its next call."""
    with contextlib.suppress(ProcessLookupError):  # child already gone
        resource.prlimit(pid, resource.RLIMIT_FSIZE, (FILE_SIZE_LIMIT, FILE_SIZE_LIMIT))


def run(
    argv: list[str],
    *,
    timeout: float,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    attach: Attach = NO_ATTACH,
) -> Proc:
    """Run argv in its own session; output goes to files and is bounded on read.

    A timeout, or any exception while waiting, kills the whole process group.
    """
    with tempfile.TemporaryFile() as out_file, tempfile.TemporaryFile() as err_file:
        with LIVE_LOCK:
            if STOPPING.is_set():
                raise ToolError(f"{argv[0]}: not started, the audit is stopping")
            child = subprocess.Popen(
                argv,
                cwd=cwd,
                env=env,
                stdin=subprocess.DEVNULL,
                stdout=out_file,
                stderr=err_file,
                start_new_session=True,
                pass_fds=attach.pass_fds,
            )
            LIVE_GROUPS.add(child.pid)
        try:
            _limit_file_size(child.pid)
            timed_out = _wait(child, timeout, attach)
        except BaseException:
            _kill_group(child)
            raise
        finally:
            with LIVE_LOCK:
                LIVE_GROUPS.discard(child.pid)
        out, cut_out = _read_bounded(out_file)
        err, cut_err = _read_bounded(err_file)
    rc = child.returncode if child.returncode is not None else -int(signal.SIGKILL)
    return Proc(
        rc=rc,
        out=out,
        err=err,
        peak_rss_kb=None,
        timed_out=timed_out,
        signal=-rc if rc < 0 else None,
        truncated_bytes=cut_out + cut_err,
    )


def _parse_stats(text: str) -> tuple[int, bool]:
    """(peak KiB, any OOM kill) from the scope wrapper's `peak=`/`oom=` lines."""
    values = dict(line.split("=", 1) for line in text.splitlines() if "=" in line)
    try:
        peak, oom = int(values["peak"]), int(values["oom"])
    except (KeyError, ValueError) as exc:
        raise MeasurementError(f"unreadable cgroup measurement {text!r}") from exc
    return peak // 1024, oom > 0


def _scope_stats(pid: int, unit: str) -> str:
    """The scope wrapper's two lines, read from outside while the scope still exists;
    empty when `pid` is not in the scope of `unit`."""
    # `systemd-run --scope` replaces itself with the command, so its pid names the scope
    line = Path(f"/proc/{pid}/cgroup").read_text(encoding="ascii").strip()
    rel = line.rpartition(":")[2]
    if rel.rpartition("/")[2] != f"{unit}.scope":
        return ""
    root = Path("/sys/fs/cgroup") / rel.lstrip("/")
    events = (root / "memory.events").read_text(encoding="ascii")
    counts = dict(x.split() for x in events.splitlines())
    peak = (root / "memory.peak").read_text(encoding="ascii").strip()
    return f"peak={peak}\noom={counts['oom_kill']}\n"


MEMINFO = Path("/proc/meminfo")
STEP_RESERVE = 8 << 30  # left to the rest of the machine
STEP_MINIMUM = 1 << 30


def _meminfo_bytes(field_name: str, path: Path) -> int:
    """One `/proc/meminfo` figure in bytes; unreadable memory is no judgment (ToolError)."""
    try:
        text = path.read_text(encoding="ascii")
    except (OSError, UnicodeDecodeError) as exc:
        raise ToolError(f"{path} cannot be read: {exc}") from exc
    for line in text.splitlines():
        key, _, rest = line.partition(":")
        fields = rest.split()
        if key == field_name and len(fields) == 2 and fields[0].isdecimal():
            return int(fields[0]) * 1024
    raise ToolError(f"{path} has no {field_name}")


def mem_available_bytes(path: Path = MEMINFO) -> int:
    """MemAvailable in bytes."""
    return _meminfo_bytes("MemAvailable", path)


def mem_total_bytes(path: Path = MEMINFO) -> int:
    """MemTotal in bytes."""
    return _meminfo_bytes("MemTotal", path)


def _mem_available() -> int:
    return mem_available_bytes()


def _mem_total() -> int:
    return mem_total_bytes()


MEMORY_WAIT = 3600.0
MEMORY_POLL = 30.0


def _now() -> float:
    return time.monotonic()


def _pause(seconds: float) -> bool:
    """Sleep; True when the audit is stopping."""
    return STOPPING.wait(seconds)


def wait_for_memory(gib: int) -> None:
    """Wait up to an hour until a step's `MemoryMax` (R1) can reach `gib` GiB."""
    until = _now() + MEMORY_WAIT
    while _mem_available() - STEP_RESERVE < gib << 30:
        left = until - _now()
        if left <= 0:
            raise ToolError(
                f"waited {MEMORY_WAIT:.0f} s: the memory available less "
                f"{STEP_RESERVE >> 30} GiB never reached {gib} GiB"
            )
        if _pause(min(MEMORY_POLL, left)):
            raise ToolError("the audit is stopping")


def step_memory_max(available: int) -> int:
    """A step's MemoryMax (R1): what is available now, less the reserve."""
    limit = available - STEP_RESERVE
    if limit < STEP_MINIMUM:
        raise MeasurementError(
            f"ran out of resources: {available >> 20} MiB available, "
            f"a step needs {(STEP_RESERVE + STEP_MINIMUM) >> 20} MiB"
        )
    return limit


def _step_limit() -> int:
    """step_memory_max of the memory available now."""
    try:
        available = _mem_available()
    except ToolError as exc:
        raise MeasurementError(str(exc)) from exc
    return step_memory_max(available)


def _signal_from_status(proc: Proc) -> None:
    """A status of 128 + n is how a shell between us and a step reports signal n."""
    if proc.signal is None and proc.rc in SIGNAL_EXIT_RANGE:
        proc.signal = proc.rc - 128


def run_measured(
    argv: list[str],
    *,
    label: str | None,
    timeout: float,
    pass_fds: tuple[int, ...] = (),
    memory_max: int | None = None,
) -> Proc:
    """Run argv; with a `label`, inside its own user scope with no swap (R1), and read
    its cgroup peak (R19). `memory_max` defaults to what the machine can spare.

    A step that timed out keeps a peak of None when its scope could not be read."""
    if label is None:
        return run(argv, timeout=timeout, attach=Attach(pass_fds))
    if not UNIT_LABEL.fullmatch(label):
        raise ValueError(f"unit label must be alphanumeric: {label!r}")
    if memory_max is None:
        memory_max = _step_limit()
    unit = f"math-proofs-audit-{label}-{os.getpid()}-{next(UNIT_COUNTER)}"
    fd, stats = tempfile.mkstemp(prefix="audit-cgroup-")
    os.close(fd)
    scoped = [
        "systemd-run",
        "--user",
        "--scope",
        "--quiet",
        # a step's arguments reach it as written, `$HOME` included
        "--expand-environment=no",
        "-p",
        "MemoryAccounting=yes",
        "-p",
        "OOMPolicy=continue",
        "-p",
        # asks oomd to leave the step out; `pressure_killer` says why that is not enough
        "ManagedOOMPreference=omit",
        "-p",
        "MemorySwapMax=0",
        "-p",
        f"MemoryMax={memory_max}",
    ]
    scoped += [f"--unit={unit}", "/bin/sh", "-c", SCOPE_WRAPPER, "sh", stats, *argv]
    late: list[str] = []  # the figures of a timed-out step, read before the kill

    def read_before_kill(pid: int) -> None:
        # an unreadable figure leaves the peak unknown and never hides the timeout
        with contextlib.suppress(OSError, KeyError, ValueError):
            late.append(_scope_stats(pid, unit))

    try:
        try:
            attach = Attach(pass_fds, read_before_kill)
            proc = run(scoped, timeout=timeout, attach=attach)
        except FileNotFoundError as exc:
            raise MeasurementError("systemd-run is missing") from exc
        text = Path(stats).read_text(encoding="utf-8", errors="replace")
    finally:
        Path(stats).unlink(missing_ok=True)
    if proc.timed_out:
        with contextlib.suppress(MeasurementError):  # nothing was read
            proc.peak_rss_kb, proc.oom_killed = _parse_stats("".join(late))
        return proc
    try:
        proc.peak_rss_kb, proc.oom_killed = _parse_stats(text)
    except MeasurementError as exc:
        raise MeasurementError(
            f"systemd-run scope failed: {proc.err.strip()[:300]}"
        ) from exc
    _signal_from_status(proc)  # the scope's own shell reports it as a status
    return proc


@dataclass(frozen=True)
class Launch:
    options: list[str]  # bwrap options, delivered through --args
    cmd: list[str]  # what runs inside, ready-line wrapper first
    scope: bool


def sandboxed(cmd: list[str], *, cwd_inside: str, sandbox: Sandbox) -> Launch:
    options = [*bwrap_options(sandbox), "--chdir", cwd_inside]
    wrapped = ["/bin/sh", "-c", READY_WRAPPER, "sh", *cmd]
    return Launch(options=options, cmd=wrapped, scope=sandbox.scope)


def run_sandboxed(
    cmd: list[str], *, cwd_inside: str, sandbox: Sandbox, timeout: float, label: str
) -> Proc:
    """Run cmd under the R6 wrapper. The options reach bwrap through an `--args` file
    descriptor, so `/proc/1/cmdline` inside shows no host path."""
    launch = sandboxed(cmd, cwd_inside=cwd_inside, sandbox=sandbox)
    with tempfile.TemporaryFile() as args_file:
        args_file.write("".join(f"{opt}\0" for opt in launch.options).encode())
        args_file.flush()
        args_file.seek(0)
        fd = args_file.fileno()
        argv = ["nice", "-n", "10", "bwrap", "--args", str(fd), "--", *launch.cmd]
        proc = run_measured(
            argv,
            label=label if launch.scope else None,
            timeout=timeout,
            pass_fds=(fd,),
            memory_max=sandbox.memory_max,
        )
    ready = READY_LINE + "\n"
    proc.started = proc.out.startswith(ready)
    if proc.started:
        proc.out = proc.out[len(ready) :]
        if not launch.scope:  # a scoped step is mapped by `run_measured`
            _signal_from_status(proc)
    return proc


@dataclass
class CheckResult:
    id: str
    name: str
    status: str
    seconds: float
    peak_rss_kb: int | None
    counts: dict[str, int]
    log: str
    detail: str
    reason: str
    kernels: list[Any] | None = None
    sources: list[dict[str, Any]] | None = None
    c10: dict[str, Any] | None = None


@dataclass(frozen=True)
class S0Context:
    sandbox: Sandbox
    docker_sock: str = "/run/docker.sock"
    cwd_inside: str = "/w/pristine"
    probe_timeout: float = 60.0


@contextlib.contextmanager
def _listen_abstract(name: str) -> Iterator[socket.socket]:
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
        listener.bind(name)
        listener.listen(1)
        yield listener


def _connect_abstract(name: str) -> None:
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as client:
        client.settimeout(5)
        client.connect(name)


def _client_code(name: str) -> str:
    return (
        "import socket, sys\n"
        "s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)\n"
        "try:\n"
        f"    s.connect({name!r})\n"
        "except OSError:\n"
        f"    sys.exit({CLIENT_REFUSED})\n"
    )


class _S0Run:
    """One S0 execution: each probe appends to `failures` as it goes, so a failure
    found before a later ProbeError in the same probe is not lost."""

    def __init__(self, ctx: S0Context) -> None:
        self.ctx = ctx
        self.log: list[str] = []
        self.failures: list[str] = []
        self.rss: list[int] = []

    def outside(self, argv: list[str]) -> Proc:
        return self._finish(argv, run(argv, timeout=self.ctx.probe_timeout))

    def inside(self, cmd: list[str]) -> Proc:
        proc = self._finish(
            cmd,
            run_sandboxed(
                cmd,
                cwd_inside=self.ctx.cwd_inside,
                sandbox=self.ctx.sandbox,
                timeout=self.ctx.probe_timeout,
                label="S0",
            ),
        )
        if not proc.started:
            detail = proc.err.strip()[:300]
            raise ProbeError(f"sandbox did not start for {cmd[0]}: {detail}")
        if proc.rc in NOT_RUNNABLE:
            raise ProbeError(f"probe binary missing inside the sandbox: {cmd[0]}")
        return proc

    def _finish(self, cmd: list[str], proc: Proc) -> Proc:
        if proc.peak_rss_kb is not None:
            self.rss.append(proc.peak_rss_kb)
        # a killed probe's exit code is no outcome: 137 reads as "not there"
        if proc.timed_out or proc.oom_killed or proc.signal is not None:
            raise ProbeError(f"{cmd[0]}: {_not_run_reason(proc)}")
        self.log.append(f"{shlex.join(cmd)} -> rc {proc.rc}")
        return proc

    def scope_mechanism(self) -> None:
        """Positive control: a small allocation in a scope shows memory.peak > 0."""
        if not self.ctx.sandbox.scope:
            return
        cmd = ["python3", "-c", SCOPE_ALLOCATION]
        proc = run_measured(cmd, label="S0", timeout=self.ctx.probe_timeout)
        if proc.peak_rss_kb is not None:
            self.rss.append(proc.peak_rss_kb)
        why = _not_run_reason(proc)
        if why is not None:
            raise ProbeError(f"the scope's allocation: {why}")
        if not proc.peak_rss_kb:
            raise MeasurementError(
                "the scope's memory.peak did not register an allocation"
            )

    def network(self) -> None:
        if self.outside(CURL_PROBE).rc != 0:
            self.failures.append(
                "network outside the sandbox did not answer (positive control)"
            )
        if self.inside(CURL_PROBE).rc != CURL_UNREACHABLE:
            self.failures.append("network inside the sandbox is reachable")

    def abstract_socket(self) -> None:
        name = f"\0math-proofs-audit-{os.getpid()}"
        with _listen_abstract(name):
            try:
                _connect_abstract(name)
            except OSError as exc:
                self.failures.append(
                    f"abstract socket connect failed outside (positive control): {exc}"
                )
            proc = self.inside(["python3", "-I", "-c", _client_code(name)])
        if proc.rc != CLIENT_REFUSED:
            self.failures.append(
                f"abstract socket not refused inside the sandbox (rc {proc.rc})"
            )

    def lake(self) -> None:
        proc = self.inside(["lake", "--version"])
        if proc.rc != 0:
            self.failures.append(
                f"lake --version failed inside the sandbox (rc {proc.rc})"
            )
            # terminal only: S0's text is published, and elan quotes the audited
            # lean-toolchain in its errors (N5); repr keeps control characters inert
            tail = proc.err.strip()[-300:]
            print(f"audit: S0: lake --version stderr: {tail!r}", file=sys.stderr)

    def which_git(self) -> None:
        """Lake's comparator finds `git` and each kernel with `which`, a link into
        `/etc/alternatives`: a missing link must stop the run here, not in C12."""
        if self.inside(["which", "git"]).rc != 0:
            self.failures.append("which git failed inside the sandbox")

    def docker_socket(self) -> None:
        present = self.inside(
            ["/bin/sh", "-c", '[ -e "$1" ] || [ -h "$1" ]', "sh", self.ctx.docker_sock]
        )
        if present.rc == 0:
            self.failures.append("docker.sock is present inside the sandbox")

    def hostname(self) -> None:
        proc = self.inside(["uname", "-n"])
        if proc.rc != 0 or proc.out.strip() != "audit":
            self.failures.append(f"uname -n printed {proc.out.strip()!r}, not 'audit'")

    def environment(self) -> None:
        proc = self.inside(["env"])
        names = {
            line.partition("=")[0] for line in proc.out.splitlines() if "=" in line
        }
        if proc.rc != 0 or names != S0_ENVIRONMENT:
            self.failures.append(f"environment inside the sandbox is {sorted(names)}")


def _s0_tools(ctx: S0Context) -> list[str]:
    tools = ["nice", "bwrap", "curl"]
    return [*tools, "systemd-run"] if ctx.sandbox.scope else tools


def check_s0(ctx: S0Context) -> CheckResult:
    """S0 (R7): the sandbox contains what it claims to contain.

    `fail` when any probe's outcome was wrong, even if a later probe could not run;
    `error` when no probe failed but one could not reach a judgment.
    """
    started = time.monotonic()
    probes = _S0Run(ctx)
    error = ""
    try:
        for tool in _s0_tools(ctx):
            if shutil.which(tool) is None:
                raise ProbeError(f"probe binary missing: {tool}")
        for probe in (
            probes.scope_mechanism,
            probes.network,
            probes.abstract_socket,
            probes.lake,
            probes.which_git,
            probes.docker_socket,
            probes.hostname,
            probes.environment,
        ):
            probe()
    except (ProbeError, OSError) as exc:
        error = str(exc)
    failures = probes.failures
    status = "fail" if failures else "error" if error else "pass"
    return CheckResult(
        id="S0",
        name="sandbox self-test",
        status=status,
        seconds=time.monotonic() - started,
        peak_rss_kb=max(probes.rss, default=None),
        counts={},
        log="\n".join(probes.log),
        detail="; ".join([*failures, *([error] if error else [])]),
        reason=failures[0] if failures else error,
    )


# --- Workspace (R2, R8) and pinned tool builds (R14) ---------------------------------

REPO_ROOT = Path(__file__).resolve().parent.parent
GIT_ENV = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
GIT_EXTRA_ENV = {
    "GIT_LFS_SKIP_SMUDGE": "1",
    "GIT_TERMINAL_PROMPT": "0",
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_CONFIG_GLOBAL": "/dev/null",
}
GIT_DROPPED_ENV = ("GIT_SSH_COMMAND", "GIT_ASKPASS")
ROOT_PACKAGE = "audit"
NET_TIMEOUT = 3600.0
C14_GIT_TIMEOUT = 300.0
BUILD_TIMEOUT = 7200.0
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
LAKEFILE = "lakefile.toml"
CHALLENGE_LIB = "ComparatorChallenges"
SOLUTION_LIB = "AuditSolution"
PACKAGE_NAME = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", re.ASCII)
STAMP = ".built"
PRISTINE_MOUNTS = (
    "pristine/.lake/packages",
    "pristine/.lake/build",
    "pristine/.lake/config",
    "exports/challenge",
    "exports/solution",
    "cmp",
)
SOL_MOUNTS = ("sol/.lake/build", "sol/.lake/config", "sol/.lake/packages")


# the checkers of `results.json`, by the path under `/audit` a job names them with
CHECKER_FILES = {
    "lean4lean": str(audit_jobs.LEAN4LEAN.relative_to(audit_jobs.ROOT)),
    "leanchecker": "toolchain/bin/leanchecker",
    "source_leanchecker": "source/bin/leanchecker",
}


@dataclass
class Ctx:
    cfg: AuditConfig
    run_dir: Path
    cache_root: Path
    tools: dict[str, Path]
    closure: dict[str, Header]
    results: list[CheckResult]
    jobs: int | None
    timeout_scale: float
    pins: ToolPins | None = None
    repo_root: Path = REPO_ROOT
    elan_dir: Path | None = None
    scope: bool = True
    pristine_listing: str = ""
    solution_stats: dict[str, ExportStats] = field(default_factory=dict)
    deadline: float | None = None
    workers: int | None = None
    meta: dict[str, Any] = field(default_factory=dict)
    # frozen at attestation (`freeze_inputs`): checks never re-read these from the tree
    targets: dict[str, tuple[str, ...]] = field(default_factory=dict)
    sanity_bytes: bytes | None = None
    export_check_bytes: bytes | None = None
    # an `audits` comparator's config and challenge, by repo path
    challenge_bytes: dict[str, bytes] = field(default_factory=dict)
    # the Lake manifest's packages, read before any audited code runs
    lean_packages: tuple[str, ...] | None = None
    frozen_blobs: dict[str, str] = field(default_factory=dict)
    # R10: the source-toolchain attestation, run once before the first of C15 to C17
    source_attested: bool = False
    source_attestation: str | None = None
    source_manifests: dict[str, str] = field(default_factory=dict)
    source_roots: dict[str, Path] = field(default_factory=dict)
    away_requested: tuple[str, ...] = ()  # `--away`
    away_plan: frozenset[str] | None = None  # `planned_away`'s one answer
    # R23: what `_away_inputs` found for the away side
    dependencies: dict[str, Any] | None = None
    checkers: dict[str, str | None] = field(
        default_factory=lambda: dict.fromkeys(CHECKER_FILES)
    )
    job_hashes: dict[str, str] = field(default_factory=dict)


def _limit(ctx: Ctx, fallback: float) -> float:
    """Seconds left of the running check's deadline (R18), else the step's own constant.

    Every step of a check, and every C10 invocation, shares the one deadline, so a
    check's total time never exceeds its timeout.
    """
    if ctx.deadline is None:
        return fallback
    return max(1.0, ctx.deadline - _now())


def new_run_dir(
    cache_root: Path, family: str, now: datetime.datetime | None = None
) -> Path:
    """Create `audit/runs/<family>/<UTC stamp>` under cache_root; refuse an existing one."""
    moment = now or datetime.datetime.now(datetime.timezone.utc)
    stamp = moment.astimezone(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    path = cache_root / "audit" / "runs" / family / stamp
    path.parent.mkdir(parents=True, exist_ok=True)
    try:
        path.mkdir()
    except FileExistsError as exc:
        raise SetupError(f"run directory {stamp} already exists") from exc
    return path


def _toml_string(text: str) -> str:
    out = ['"']
    for ch in text:
        if ch in '"\\':
            out.append("\\" + ch)
        elif ord(ch) < 0x20 or ord(ch) == 0x7F:
            out.append(f"\\u{ord(ch):04x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _toml_value(value: bool | int | str | Sequence[str]) -> str:
    """The generated lakefiles' only value types: bool, int, string, list of strings."""
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        return _toml_string(value)
    return "[" + ", ".join(_toml_string(item) for item in value) + "]"


def _toolchain(cfg: AuditConfig) -> str:
    if cfg.toolchain is None:
        raise SetupError("audit.json has no toolchain")
    return cfg.toolchain


def _option_line(name: str, value: bool | int | str) -> str:
    """One `leanOptions` entry. Lake reads a quoted dotted key as one name part, so a
    dotted name is written bare: `DOTTED` allows only characters a bare key may hold."""
    key = name if "." in name else _toml_value(name)
    return f"{key} = {_toml_value(value)}"


def _lakefile_text(
    cfg: AuditConfig,
    name: str,
    lib: str,
    *,
    globs: Sequence[str] | None = None,
    roots: Sequence[str] | None = None,
) -> str:
    """Our own lakefile.toml: one mathlib require, the config's leanOptions, one library.

    The library is selected by `globs` or by explicit `roots`.
    """
    if cfg.mathlib_rev is None:
        raise SetupError("audit.json has no mathlib_rev")
    q = _toml_value
    lines = [f"name = {q(name)}", f"defaultTargets = {q([lib])}", ""]
    if cfg.lean_options:
        lines.append("[leanOptions]")
        lines += [_option_line(key, value) for key, value in cfg.lean_options]
        lines.append("")
    lines += ["[[require]]", f"name = {q('mathlib')}", f"git = {q(MATHLIB_URL)}"]
    lines += [f"rev = {q(cfg.mathlib_rev)}", ""]
    lines += ["[[lean_lib]]", f"name = {q(lib)}"]
    if roots is not None:
        lines.append(f"roots = {q(list(roots))}")
    if globs is not None:
        lines.append(f"globs = {q(list(globs))}")
    return "\n".join(lines) + "\n"


def _write(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def _mount_points(run_dir: Path, rels: tuple[str, ...]) -> None:
    """bwrap needs a mount point for each writable bind under the read-only /w."""
    for rel in rels:
        (run_dir / rel).mkdir(parents=True, exist_ok=True)


def _git_free_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    dropped = (*GIT_ENV, *GIT_DROPPED_ENV)
    env = {
        k: v
        for k, v in os.environ.items()
        if k not in dropped and not k.startswith("GIT_CONFIG")
    }
    env.update(extra or {})
    return env


# 128 + n of git's killed child; 129 is git's own usage error.
KILLED_CHILD_RANGE = range(130, 193)


def _outside(
    argv: list[str],
    *,
    cwd: Path | None = None,
    extra_env: dict[str, str] | None = None,
    judged: bool = False,
) -> Proc:
    """A network-capable step outside the sandbox: git, or Mathlib's own lake.

    A non-zero exit is no judgment about the artifact (ToolError), unless `judged`:
    then the exit is the answer to a question about it and a SetupError. A signal is
    never an answer (R2).
    """
    try:
        proc = run(argv, timeout=NET_TIMEOUT, cwd=cwd, env=_git_free_env(extra_env))
    except OSError as exc:
        raise ToolError(f"{argv[0]}: cannot start: {exc.strerror}") from exc
    tail = proc.err.strip()[-300:]
    if proc.timed_out:
        raise ToolError(
            f"{shlex.join(argv[:4])}: ran out of resources: timed out: {tail}"
        )
    killed = proc.signal
    if killed is None and proc.rc in KILLED_CHILD_RANGE:
        killed = proc.rc - 128
    if killed is not None:
        raise ToolError(f"{shlex.join(argv[:4])}: killed (signal {killed}): {tail}")
    if proc.rc != 0:
        failure = SetupError if judged else ToolError
        raise failure(f"{shlex.join(argv[:4])}: exited {proc.rc}: {tail}")
    return proc


def _git(dest: Path, *args: str, judged: bool = False) -> Proc:
    argv = ["git", "-C", str(dest), *args]
    return _outside(argv, extra_env=GIT_EXTRA_ENV, judged=judged)


def _clone_at(
    url: str,
    dest: Path,
    commit: str,
    subdir: str | None = None,
    *,
    blobless: bool = True,
) -> None:
    """Clone of url (blobless unless `blobless=False`), detached at commit, which HEAD must equal."""
    if not HEX40.fullmatch(commit):
        raise SetupError(f"{commit!r} is not a 40-hex commit")
    clone = [
        "git",
        "clone",
        *(["--filter=blob:none"] if blobless else []),
        "--no-checkout",
        "--",
    ]
    _outside([*clone, url, str(dest)], extra_env=GIT_EXTRA_ENV)
    if subdir is not None:
        _git(dest, "sparse-checkout", "set", "--cone", "--", subdir)
    _git(dest, "checkout", "--detach", commit)
    head = _git(dest, "rev-parse", "HEAD").out.strip()
    if head != commit:
        raise SetupError(f"{dest.name}: HEAD is {head!r}, expected {commit}")


def toolchain_git(argv: list[str]) -> str:
    """The `git ls-remote` runner audit_toolchain.preflight takes (stdout of a checked run)."""
    return _outside(argv, extra_env=GIT_EXTRA_ENV).out


def toolchain_clone(url: str, dest: Path, commit: str) -> None:
    """The clone audit_toolchain.clone_all takes: full, since the build re-clones it offline."""
    _clone_at(url, dest, commit, blobless=False)


def fetch_src(ctx: Ctx) -> None:
    """`src/`: sparse blobless clone at the pinned sha (network, after S0)."""
    cfg = ctx.cfg
    _clone_at(cfg.repo, ctx.run_dir / "src", cfg.sha, cfg.subdir)


def _source_blob(clone: Path, src: audit_sources.StatementSource) -> bytes:
    """The committed blob of `src`, byte for byte.

    `_git` returns decoded text, so invalid UTF-8 would come back replaced. The copied
    bytes are therefore trusted only when their git blob id equals the one git reports
    for `<commit>:<path>`, and only for a regular file (a symlink would yield its target).
    """
    spec = f"{src.commit}:{src.path}"
    listing = _git(clone, "ls-tree", src.commit, "--", src.path, judged=True).out
    entries = [line for line in listing.split("\n") if line]
    meta = entries[0].split("\t", 1)[0].split() if len(entries) == 1 else []
    if len(meta) != 3 or meta[0] not in ("100644", "100755") or meta[1] != "blob":
        raise SetupError(f"{spec}: not a regular file in the commit")
    expected = _git(clone, "rev-parse", spec, judged=True).out.strip()
    proc = _git(clone, "cat-file", "blob", spec, judged=True)
    data = proc.out.encode("utf-8")
    if proc.truncated_bytes or _git_blob_sha(data) != expected:
        raise SetupError(f"{spec}: copied bytes do not match blob id {expected}")
    return data


def fetch_sources(ctx: Ctx) -> None:
    """`sources/<i>.lean`: each independent statement source, from its own blobless clone.

    Every clone and file lives under the run directory (N4). A file is written only after
    its blob is verified, so a failure leaves no half-written `<i>.lean`.
    """
    for i, src in enumerate(ctx.cfg.statement_sources):
        parent = str(PurePosixPath(src.path).parent)
        clone = ctx.run_dir / "sources" / str(i)
        try:
            _clone_at(src.repo, clone, src.commit, None if parent == "." else parent)
            data = _source_blob(clone, src)
        except SetupError as exc:
            # keep the subclass: a ToolError is "no judgment", a SetupError is a refusal
            raise type(exc)(f"source {i} ({src.path}): {exc}") from exc
        _write(ctx.run_dir / "sources" / f"{i}.lean", data)


def write_pristine(ctx: Ctx) -> None:
    """The generated, non-executing part of `pristine/` plus the run's mount points."""
    cfg, root = ctx.cfg, ctx.run_dir / "pristine"
    _mount_points(ctx.run_dir, PRISTINE_MOUNTS)
    roots = [_challenge_module(cmp) for cmp in cfg.comparators]
    text = _lakefile_text(cfg, ROOT_PACKAGE, CHALLENGE_LIB, roots=roots)
    _write(root / LAKEFILE, text.encode())
    _write(root / "lean-toolchain", f"{_toolchain(cfg)}\n".encode())
    if cfg.sanity is not None:
        if ctx.sanity_bytes is None:
            raise SetupError(f"{cfg.sanity}: not frozen at attestation")
        _write(root / "Sanity.lean", ctx.sanity_bytes)


def src_root(ctx: Ctx) -> Path:
    """The audited source root `src/<subdir>`, refusing a symlink at any component."""
    current = ctx.run_dir / "src"
    rel = "src"
    for part in ctx.cfg.subdir.split("/"):
        current = current / part
        rel = f"{rel}/{part}"
        _lstat_dir(current, rel)
    return current


def _challenge_module(cmp: Comparator) -> str:
    if cmp.challenge_module is None:
        raise SetupError(f"{cmp.name}: no challenge_module")
    return cmp.challenge_module


def _pristine_challenge_rel(cmp: Comparator) -> str:
    """Where the challenge lives under `pristine/`: its module path, whatever its source path.

    Every reader of the pristine copy and the copy's destination use this one mapping.
    """
    return _challenge_module(cmp).replace(".", "/") + ".lean"


def _challenge_file(ctx: Ctx, root: Path, cmp: Comparator, rel: str) -> bytes:
    """A comparator's config or challenge: the frozen bytes of this repo's, or `root`'s."""
    if cmp.challenge_source != "audits":
        return _read_bytes(root, rel.split("/"))
    if rel not in ctx.challenge_bytes:
        raise SetupError(f"{rel} was not frozen at attestation")
    return ctx.challenge_bytes[rel]


def copy_challenges(ctx: Ctx) -> None:
    """Copy each comparator's pinned config and challenge into `pristine/`, from `src/`
    or, for an `audits` comparator, from the bytes frozen at attestation."""
    root = src_root(ctx)
    pristine = ctx.run_dir / "pristine"
    for cmp in ctx.cfg.comparators:
        _write(pristine / cmp.config, _challenge_file(ctx, root, cmp, cmp.config))
        data = _challenge_file(ctx, root, cmp, cmp.challenge)
        _write(pristine / _pristine_challenge_rel(cmp), data)


def update_pristine(ctx: Ctx) -> None:
    """Fetch Mathlib and its cache with network, outside: only Mathlib's code runs (R2)."""
    root = ctx.run_dir / "pristine"
    _outside(["lake", "-f", LAKEFILE, "update"], cwd=root)
    _outside(["lake", "-f", LAKEFILE, "exe", "cache", "get"], cwd=root)
    ctx.lean_packages = tuple(name for name, _, _ in _manifest_packages(root))


def _library_text(
    libraries: tuple[tuple[str, tuple[tuple[str, bool | int | str], ...]], ...],
) -> str:
    """One `[[lean_lib]]` per `library_options` key. Lake adds its options to the
    package's for the key's module and every module below it (R6)."""
    q = _toml_value
    lines: list[str] = []
    for index, (module, options) in enumerate(libraries):
        lines += ["", "[[lean_lib]]", f"name = {q(f'AuditOptions{index}')}"]
        lines += [f"globs = {q([f'{module}.*'])}", "[lean_lib.leanOptions]"]
        lines += [_option_line(key, value) for key, value in options]
    return "".join(f"{line}\n" for line in lines)


def _name_prefixes(module: str) -> list[str]:
    """`A.B.C` gives `A`, `A.B` and `A.B.C`."""
    return list(itertools.accumulate(module.split("."), lambda a, b: f"{a}.{b}"))


def _unkeyed_globs(closure: Iterable[str], keys: set[str]) -> list[str]:
    """Globs that cover every module of `closure` under no key, and none under one.

    Lake gives a module the options of the library that collects it first, so
    `AuditSolution` must not collect a keyed module: then only its key's library does."""
    modules = set(closure)
    parents = {name for module in modules for name in _name_prefixes(module)[:-1]}
    split = {name for key in keys for name in _name_prefixes(key)}
    globs: set[str] = set()
    for module in modules:
        names = _name_prefixes(module)
        if keys.intersection(names):
            continue
        top = next((name for name in names if name not in split), None)
        if top is None or top not in parents:
            globs.add(top or module)
        else:
            globs.add(f"{top}.*" if top in modules else f"{top}.+")
    return sorted(globs)


def _sol_lakefile_text(cfg: AuditConfig, closure: Iterable[str]) -> str:
    covers_root = cfg.module_prefix in cfg.closure_roots or any(
        c.solution_module == cfg.module_prefix for c in cfg.comparators
    )
    globs = [f"{cfg.module_prefix}.{'*' if covers_root else '+'}"]
    keys = {module for module, _ in cfg.library_options}
    if keys:
        globs = _unkeyed_globs(closure, keys)
    text = _lakefile_text(cfg, ROOT_PACKAGE, SOLUTION_LIB, globs=globs)
    return text + _library_text(cfg.library_options)


def make_sol(ctx: Ctx) -> None:
    """`sol/`: the closure byte for byte, pristine's manifest, our toolchain and lakefile."""
    cfg, root = ctx.cfg, ctx.run_dir / "sol"
    source = src_root(ctx)
    for name in sorted(ctx.closure):
        names = name.split(".")
        names[-1] += ".lean"
        _write(root.joinpath(*names), _read_bytes(source, names))
    manifest = _read_bytes(ctx.run_dir / "pristine", ["lake-manifest.json"])
    _write(root / "lake-manifest.json", manifest)
    _write(root / "lean-toolchain", f"{_toolchain(cfg)}\n".encode())
    _write(root / LAKEFILE, _sol_lakefile_text(cfg, ctx.closure).encode())
    _mount_points(ctx.run_dir, SOL_MOUNTS)


def _stamp_matches(tool_dir: Path, binary: Path) -> bool:
    """The cache is trusted only while the binary still hashes to what the build stamped."""
    try:
        if binary.is_symlink() or not binary.is_file():
            return False
        return file_sha256(binary) == (tool_dir / STAMP).read_text().strip()
    except OSError:
        return False


def _tool_pin(ctx: Ctx, name: str) -> Tool:
    if name not in TOOL_NAMES:
        raise SetupError(f"unknown tool {name!r}")
    if ctx.pins is None:
        raise SetupError("no tool pins loaded")
    tool: Tool | None = getattr(ctx.pins, name)
    if tool is None:
        raise SetupError(f"{name}: not pinned for {_toolchain(ctx.cfg)}")
    return tool


def tool_dir(cache_root: Path, toolchain: str, name: str, tool: Tool) -> Path:
    """Where the pinned `tool` of `toolchain` is built under `cache_root`."""
    elan_name = toolchain.replace("/", "--").replace(":", "---")
    patch = tool.patch_sha256[:12] if tool.patch_sha256 else "none"
    key = f"{name}-{tool.commit}-{patch}"
    return cache_root / "audit-tools" / elan_name / key


def _tool_dir(ctx: Ctx, name: str, tool: Tool) -> Path:
    return tool_dir(ctx.cache_root, _toolchain(ctx.cfg), name, tool)


def _verified_patch(ctx: Ctx, tool: Tool) -> bytes | None:
    """The patch bytes, checked against the pinned SHA-256 at the moment of use."""
    if tool.patch is None:
        return None
    data = _read_bytes(ctx.repo_root, tool.patch.split("/"))
    if hashlib.sha256(data).hexdigest() != tool.patch_sha256:
        raise SetupError(f"patch {tool.patch} does not match its pinned SHA-256")
    return data


def _apply_patch(tool_dir: Path, data: bytes) -> None:
    with tempfile.TemporaryDirectory() as scratch:
        patch = Path(scratch) / "tool.patch"
        patch.write_bytes(data)
        _git(tool_dir, "apply", "--", str(patch))


def _package_pin(raw: Any) -> tuple[str, str, str]:
    if not isinstance(raw, dict) or raw.get("type") != "git":
        raise SetupError("lake-manifest.json: a package is not a git package")
    name, url, rev = raw.get("name"), raw.get("url"), raw.get("rev")
    if not isinstance(name, str) or not PACKAGE_NAME.fullmatch(name):
        raise SetupError(f"lake-manifest.json: bad package name {name!r}")
    if not isinstance(url, str) or not HTTPS_URL.fullmatch(url):
        raise SetupError(f"lake-manifest.json: {name}: url is not https")
    if not isinstance(rev, str) or not HEX40.fullmatch(rev):
        raise SetupError(f"lake-manifest.json: {name}: rev is not 40 hex")
    return name, url, rev


def _manifest_packages(tool_dir: Path) -> list[tuple[str, str, str]]:
    if not os.path.lexists(tool_dir / "lake-manifest.json"):
        return []
    try:
        data = json.loads(_read_bytes(tool_dir, ["lake-manifest.json"]))
        packages = data["packages"]
    except (ValueError, KeyError, TypeError) as exc:
        raise SetupError(f"lake-manifest.json: unreadable: {exc}") from exc
    if not isinstance(packages, list):
        raise SetupError("lake-manifest.json: packages is not a list")
    return [_package_pin(raw) for raw in packages]


def _fresh_tool_source(
    ctx: Ctx, tool_dir: Path, tool: Tool, patch: bytes | None
) -> None:
    """Clone, patch and complete the tool's source tree outside, with network."""
    shutil.rmtree(tool_dir, ignore_errors=True)
    _clone_at(tool.url, tool_dir, tool.commit)
    if patch is not None:
        _apply_patch(tool_dir, patch)
    _write(tool_dir / "lean-toolchain", f"{_toolchain(ctx.cfg)}\n".encode())
    if not (tool_dir / LAKEFILE).is_file():
        raise SetupError(
            f"{tool_dir.name}: no {LAKEFILE} (lakefile.lean is never evaluated)"
        )
    packages = tool_dir / ".lake" / "packages"
    packages.mkdir(parents=True, exist_ok=True)
    for name, url, rev in _manifest_packages(tool_dir):
        _clone_at(url, packages / name, rev)


def _build_in_sandbox(ctx: Ctx, tool_dir: Path, name: str) -> None:
    tools_dir = ctx.cache_root / "audit-tools"
    elan = ctx.elan_dir or Path.home() / ".elan"
    sandbox = Sandbox(
        run_dir=tool_dir,
        tools_dir=tools_dir,
        elan_dir=elan,
        writable=(".lake",),
        scope=ctx.scope,
    )
    proc = run_sandboxed(
        ["lake", "-f", LAKEFILE, "build"],
        cwd_inside="/w",
        sandbox=sandbox,
        timeout=BUILD_TIMEOUT,
        label=f"build{name}",
    )
    tail = proc.err.strip()[-300:]
    why = _not_run_reason(proc) or lake_crash(proc)
    if why is not None:
        # a setup step records no peak of its own, so the reason carries it
        if proc.peak_rss_kb is not None:
            why = f"{why}, peak {proc.peak_rss_kb / 2**20:.1f} GiB"
        raise ToolError(f"{name}: build {why}: {tail}")
    if proc.rc != 0:
        raise SetupError(f"{name}: build exited {proc.rc}: {tail}")


def build_tool(ctx: Ctx, name: str) -> Path:
    """Build a pinned tool into the keyed cache (R14) and return its binary's path."""
    tool = _tool_pin(ctx, name)
    patch = _verified_patch(ctx, tool)
    tool_dir = _tool_dir(ctx, name, tool)
    binary = tool_dir / ".lake" / "build" / "bin" / name
    if not _stamp_matches(tool_dir, binary):
        _fresh_tool_source(ctx, tool_dir, tool, patch)
        _build_in_sandbox(ctx, tool_dir, name)
        if binary.is_symlink() or not binary.is_file():
            raise SetupError(f"{name}: the build produced no binary")
        (tool_dir / STAMP).write_text(file_sha256(binary) + "\n")
    ctx.tools[name] = binary
    return binary


# --- C1 challenge pins and C2 pristine Mathlib (R3, R9) ---------------------------------

PERMITTED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
PACKAGES_DIR = (".lake", "packages")


def _finish(
    check: tuple[str, str],
    started: float,
    reason: str,
    counts: dict[str, int],
    status: str = "fail",
) -> CheckResult:
    return CheckResult(
        id=check[0],
        name=check[1],
        status=status if reason else "pass",
        seconds=time.monotonic() - started,
        peak_rss_kb=None,
        counts=counts,
        log="",
        detail=reason,
        reason=reason,
    )


def _pinned_bytes(pristine: Path, rel: str, kind: str, pin: str | None) -> bytes:
    """A pristine copy that is a regular file hashing to its pin, else SetupError."""
    data = _read_bytes(pristine, rel.split("/"))
    if pin is None:
        raise SetupError(f"{kind} {rel} has no pinned SHA-256")
    if hashlib.sha256(data).hexdigest() != pin:
        raise SetupError(f"{kind} {rel} does not match its pinned SHA-256")
    return data


def _challenge_imports(data: bytes) -> str | None:
    """The first import outside Init, Std, Lean and Mathlib, or None."""
    try:
        header = parse_header(data.decode("utf-8"))
    except UnicodeDecodeError as exc:
        raise SetupError(f"challenge header: not UTF-8: {exc}") from exc
    except SetupError as exc:
        raise SetupError(f"challenge header: {exc}") from exc
    for name in header.imports:
        if name.split(".")[0] not in ALLOWED_TOP:
            return name
    return None


def _config_object(data: bytes) -> dict[str, Any]:
    try:
        doc = json.loads(data)
    except ValueError as exc:
        raise SetupError(f"config is not valid JSON: {exc}") from exc
    if not isinstance(doc, dict):
        raise SetupError("config is not a JSON object")
    return doc


def _string_list(doc: dict[str, Any], key: str, *, optional: bool = False) -> list[str]:
    value = doc.get(key)
    if optional and value is None:
        return []
    if not isinstance(value, list) or not all(isinstance(v, str) for v in value):
        raise SetupError(f"{key} is missing or not a list of strings")
    return value


def _config_rules(doc: dict[str, Any], cmp: Comparator) -> None:
    for key in ("challenge_module", "solution_module"):
        if doc.get(key) != getattr(cmp, key):
            raise SetupError(f"{key} differs from audit.json's")
    if _string_list(doc, "theorem_names") != list(cmp.theorem_names):
        raise SetupError("theorem_names differs from the pin")
    if _string_list(doc, "definition_names", optional=True):
        raise SetupError("definition_names is not empty")
    extra = sorted(set(_string_list(doc, "permitted_axioms")) - PERMITTED_AXIOMS)
    if extra:
        raise SetupError(f"permitted_axioms has extra {', '.join(extra)}")
    if "external_kernels" in doc:
        raise SetupError("external_kernels is present")
    if doc.get("enable_nanoda") is True:
        raise SetupError("enable_nanoda is true")


def _c1_comparator(pristine: Path, cmp: Comparator) -> None:
    rel = _pristine_challenge_rel(cmp)
    challenge = _pinned_bytes(pristine, rel, "challenge", cmp.challenge_sha256)
    config = _pinned_bytes(pristine, cmp.config, "config", cmp.config_sha256)
    foreign = _challenge_imports(challenge)
    if foreign is not None:
        raise SetupError(f"{rel}: imports {foreign}")
    try:
        _config_rules(_config_object(config), cmp)
    except SetupError as exc:
        raise SetupError(f"{cmp.config}: {exc}") from exc


def check_c1(ctx: Ctx) -> CheckResult:
    """C1 (R3): the pristine copies are the pinned bytes and obey the config rules."""
    started = time.monotonic()
    pristine = ctx.run_dir / "pristine"
    reason = ""
    for cmp in ctx.cfg.comparators:
        try:
            _c1_comparator(pristine, cmp)
        except SetupError as exc:
            reason = f"{cmp.name}: {exc}"
            break
    return _finish(("C1", "challenge pins and rules"), started, reason, {})


# --- C14 independent statement source (statement-source spec R3 to R9, R13 to R15) ---------


def _source_git(dest: Path, args: Sequence[str]) -> tuple[int, str, str]:
    """`git -C dest args` as `(exit code, stdout, stderr)`; the exit code is the caller's answer.

    A process that cannot start or times out is no answer: ToolError, so C14 is `error`.
    """
    argv = ["git", "-C", str(dest), *args]
    try:
        proc = run(argv, timeout=C14_GIT_TIMEOUT, env=_git_free_env(GIT_EXTRA_ENV))
    except OSError as exc:
        raise ToolError(f"git: cannot start: {exc.strerror}") from exc
    if proc.timed_out:
        raise ToolError(f"{shlex.join(argv[:4])}: ran out of resources: timed out")
    return proc.rc, proc.out, proc.err


def _comparator_named(ctx: Ctx, name: str) -> Comparator:
    for cmp in ctx.cfg.comparators:
        if cmp.name == name:
            return cmp
    raise SetupError(f"statement source names unknown comparator {name}")


def _judge_entries(ctx: Ctx) -> list[audit_sources.SourceVerdict]:
    """Steps 1 to 6 of each entry (R4 to R8, R14, R15); every entry is judged."""
    pristine = ctx.run_dir / "pristine"
    verdicts = []
    for i, src in enumerate(ctx.cfg.statement_sources):
        cmp = _comparator_named(ctx, src.comparator)
        if cmp.challenge_sha256 is None:
            raise SetupError(f"{cmp.name}: no challenge_sha256 pin")
        verdicts.append(
            audit_sources.judge_source(
                src,
                audit_sources.SourceFiles(
                    source_file=ctx.run_dir / "sources" / f"{i}.lean",
                    source_clone=ctx.run_dir / "sources" / str(i),
                    audited_clone=ctx.run_dir / "src",
                    audited_commit=ctx.cfg.sha,
                ),
                audit_sources.ChallengeFile(
                    path=pristine.joinpath(*_pristine_challenge_rel(cmp).split("/")),
                    rel=cmp.challenge,
                    sha256=cmp.challenge_sha256,
                ),
                git=_source_git,
            )
        )
    return verdicts


def _coverage_failures(ctx: Ctx) -> dict[int, str]:
    """R13: entry index to reason, for each entry whose comparator's challenge has a stray line.

    The challenge is read once more, through the pinned reader, so the text judged is the
    pinned bytes. One comparator's entries share one verdict: the lines are covered by the
    union of their headers. A comparator whose sources are reviewed is not judged (R20).
    """
    failures: dict[int, str] = {}
    named = {s.comparator for s in ctx.cfg.statement_sources if s.context is None}
    for name in sorted(named):
        cmp = _comparator_named(ctx, name)
        indexes = [
            i for i, s in enumerate(ctx.cfg.statement_sources) if s.comparator == name
        ]
        headers = list(
            dict.fromkeys(
                h for i in indexes for h in ctx.cfg.statement_sources[i].definitions
            )
        )
        data = _pinned_bytes(
            ctx.run_dir / "pristine",
            _pristine_challenge_rel(cmp),
            "challenge",
            cmp.challenge_sha256,
        )
        line = audit_sources.uncovered_line(data.decode("utf-8"), headers)
        if line is not None:
            reason = f"{cmp.challenge}: line {line}: not part of a compared block"
            failures.update(dict.fromkeys(indexes, reason))
    return failures


def _worst(statuses: Sequence[str]) -> str:
    """error over fail over pass."""
    return "error" if "error" in statuses else "fail" if "fail" in statuses else "pass"


def _c14_outcome(ctx: Ctx) -> tuple[str, str, list[dict[str, Any]]]:
    """`(status, reason or passing detail, sources fields)` over every entry (R9, R13)."""
    verdicts = _judge_entries(ctx)
    fields = [v.fields for v in verdicts]
    status = _worst([v.status for v in verdicts])
    if status != "pass":
        reasons = [v.reason for v in verdicts if v.status == status]
        return status, "; ".join(dict.fromkeys(reasons)), fields
    stray = _coverage_failures(ctx)
    if stray:
        return "fail", "; ".join(dict.fromkeys(stray[i] for i in sorted(stray))), fields
    return "pass", "\n".join(v.detail for v in verdicts), fields


def check_c14(ctx: Ctx) -> CheckResult:
    """C14: each statement source is byte-identical to the challenge and predates the audit.

    What is identical is each listed block; a reviewed source's surroundings are not judged (R20).

    Runs no Lean and reads only the pinned comparator challenge under `pristine/` (R3). The
    worst status over the entries wins, `error` over `fail` (R6); R13 runs only once every
    entry passed. No entries pass with `no independent statement source` (R9).
    """
    outcome: list[tuple[str, str, list[dict[str, Any]]]] = []

    def rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
        if not ctx.cfg.statement_sources:
            outcome.append(("pass", "", []))
            return "no independent statement source"
        outcome.append(_c14_outcome(ctx))
        status, text, _ = outcome[-1]
        if status == "error":
            raise ToolError(text)
        if status == "fail":
            raise SetupError(text)
        return text

    result = _run_check(ctx, ("C14", "independent statement source"), rules)
    result.sources = outcome[-1][2] if outcome else None
    return result


def _raise_walk_error(exc: OSError) -> None:
    raise exc


def build_listing(pristine: Path) -> str:
    """Sorted `path<TAB>size<TAB>mtime_ns` of every file under each package's build."""
    lines: list[str] = []
    packages = pristine.joinpath(*PACKAGES_DIR)
    for build in sorted(packages.glob("*/.lake/build")):
        for top, dirs, files in os.walk(
            build, followlinks=False, onerror=_raise_walk_error
        ):
            for name in (*dirs, *files):
                path = Path(top) / name
                info = path.lstat()
                if not stat.S_ISDIR(info.st_mode):
                    rel = path.relative_to(pristine).as_posix()
                    lines.append(f"{rel}\t{info.st_size}\t{info.st_mtime_ns}")
    return "\n".join(sorted(lines))


def _manifest_revs(root: Path, where: str, names: list[str]) -> dict[str, str]:
    """Package name to rev from the manifest at `names` below `root`, read through the safe reader."""
    try:
        packages = json.loads(_read_bytes(root, names))["packages"]
        return {p["name"]: p["rev"] for p in packages if "rev" in p}
    except (ValueError, KeyError, TypeError) as exc:
        raise SetupError(f"{where} {'/'.join(names)}: unreadable: {exc}") from exc


def _package_dirs(pristine: Path) -> list[Path]:
    packages = pristine.joinpath(*PACKAGES_DIR)
    try:
        return sorted(p for p in packages.iterdir() if not p.name.startswith("."))
    except OSError as exc:
        raise SetupError(
            f"pristine packages: cannot be listed: {exc.strerror}"
        ) from exc


def _c2_revs(ctx: Ctx, names: list[str]) -> dict[str, str]:
    pristine = _manifest_revs(ctx.run_dir / "pristine", "pristine", [MANIFEST_NAME])
    if ctx.cfg.manifest is None:
        audited = _manifest_revs(src_root(ctx), "audited", [MANIFEST_NAME])
    else:
        audited = _manifest_revs(
            ctx.run_dir / "src", "audited", ctx.cfg.manifest.split("/")
        )
    for name in names:
        if name not in pristine:
            raise SetupError(f"{name}: not in the pristine manifest")
        if name not in audited:
            raise SetupError(f"{name}: not in the audited manifest")
        if pristine[name] != audited[name]:
            raise SetupError(
                f"{name}: rev {pristine[name]} differs from the audited manifest's"
            )
    return {name: audited[name] for name in names}


def _c2_git(pkg: Path, *args: str) -> str:
    """Run git in a package; a ToolError passes through, a non-zero exit is a SetupError."""
    try:
        return _git(pkg, *args, judged=True).out
    except ToolError:
        raise
    except SetupError as exc:
        raise SetupError(f"{pkg.name}: git {args[0]} failed: {exc}") from exc


def _c2_package(pkg: Path, audited_rev: str) -> None:
    """The package is a clean git checkout of the audited manifest's rev."""
    if pkg.is_symlink() or not (pkg / ".git").exists():
        raise SetupError(f"{pkg.name}: not a git checkout")
    if _c2_git(pkg, "status", "--porcelain").strip():
        raise SetupError(f"{pkg.name}: working tree is not clean")
    head = _c2_git(pkg, "rev-parse", "HEAD").strip()
    if head != audited_rev:
        raise SetupError(
            f"{pkg.name}: HEAD {head} differs from the audited manifest's {audited_rev}"
        )


def _c2_rules(ctx: Ctx) -> int:
    pristine = ctx.run_dir / "pristine"
    expected = ctx.cfg.mathlib_packages
    if expected is None:
        raise SetupError("config has no mathlib_packages")
    dirs = _package_dirs(pristine)
    if len(dirs) != expected:
        raise SetupError(f"{len(dirs)} packages, expected {expected}")
    revs = _c2_revs(ctx, [d.name for d in dirs])
    for pkg in dirs:
        _c2_package(pkg, revs[pkg.name])
    ctx.pristine_listing = build_listing(pristine)
    if not ctx.pristine_listing:
        raise SetupError("package build listing is empty")
    return len(dirs)


def check_c2(ctx: Ctx) -> CheckResult:
    """C2 (R9): pristine Mathlib has the audited packages, clean, with a build to compare."""
    started = time.monotonic()
    reason, count, status = "", 0, "fail"
    try:
        count = _c2_rules(ctx)
    except (ToolError, OSError) as exc:
        reason, status = str(exc), "error"
    except SetupError as exc:
        reason = str(exc)
    check = ("C2", "pristine Mathlib")
    return _finish(check, started, reason, {"packages": count}, status)


# --- C18 Mathlib from source (R12 to R14) -------------------------------------------------


@dataclass(frozen=True)
class MathlibPin:
    toolchain: str
    manifest_sha256: str


def load_mathlib_pin(tools: Path, rev: str) -> MathlibPin | None:
    """The `mathlib` pin of `rev` in `tools.json`, or None when the rev has no entry (R11)."""
    where = f"{tools.parent.name}/{tools.name}"
    section = _read_object(tools, where).get("mathlib")
    if section is None:
        return None
    if not isinstance(section, dict):
        raise ConfigError(f"{where}: mathlib is not an object")
    entry = section.get(rev)
    if entry is None:
        return None
    where = f"{where}: mathlib[{rev}]"
    if not isinstance(entry, dict):
        raise ConfigError(f"{where}: not an object")
    _require(entry, ("toolchain", "manifest_sha256"), (), where)
    digest = _matching(
        entry, "manifest_sha256", HEX64, "64 lowercase hex characters", where
    )
    if digest is None:
        raise ConfigError(f"{where}: missing key manifest_sha256")
    return MathlibPin(
        toolchain=_text(entry, "toolchain", where), manifest_sha256=digest
    )


@dataclass(frozen=True)
class _C18Manifest:
    rev: str
    toolchain: str
    lean: str
    commits: dict[str, str]
    files: dict[str, str]


class _C18Unauditable(Exception):
    """The reference is missing or does not apply to this run: C18 reports `error`."""


C18_SERVED = (
    "if this machine's ~/.cache/mathlib served the file, clear it and re-run the audit"
)
C18_CONFIG_DIR = re.compile(r"[0-9]+", re.ASCII)
C18_LAKEFILES = ("lakefile.olean", "lakefile.olean.trace")


def _c18_manifest(path: Path, pin: MathlibPin, family: str) -> _C18Manifest:
    """The pinned MANIFEST.json, read once; C18 opens no other builder file."""
    try:
        data = path.read_bytes()
    except FileNotFoundError:
        raise _C18Unauditable(
            f"{path}: missing; run: make audit-mathlib FAMILY={family}"
        ) from None
    except OSError as exc:
        raise _C18Unauditable(f"{path}: cannot be read: {exc.strerror}") from exc
    if hashlib.sha256(data).hexdigest() != pin.manifest_sha256:
        raise _C18Unauditable(
            f"{path}: does not hash to the pinned manifest_sha256; rebuild with: "
            f"make audit-mathlib FAMILY={family}; if the new manifest still differs, "
            "the pin needs a reviewed PR"
        )
    try:
        doc = json.loads(data)
        return _C18Manifest(
            rev=str(doc["rev"]),
            toolchain=str(doc["toolchain"]),
            lean=str(doc["lean"]),
            commits={p["name"]: p["commit"] for p in doc["packages"]},
            files=dict(doc["files"]),
        )
    except (ValueError, KeyError, TypeError) as exc:
        raise _C18Unauditable(f"{path}: malformed: {exc}") from exc


def _c18_identity(ctx: Ctx, pin: MathlibPin, manifest: _C18Manifest) -> None:
    """The pin, the manifest and the audit name one rev and one toolchain."""
    if pin.toolchain != ctx.cfg.toolchain:
        raise _C18Unauditable(
            f"pin toolchain {pin.toolchain} is not the audit's {ctx.cfg.toolchain}; "
            "the pin needs a reviewed PR"
        )
    if manifest.rev != ctx.cfg.mathlib_rev:
        raise _C18Unauditable(
            f"MANIFEST.json is for rev {manifest.rev}, not the audit's {ctx.cfg.mathlib_rev}"
        )
    if manifest.toolchain != pin.toolchain:
        raise _C18Unauditable(
            f"MANIFEST.json was built with {manifest.toolchain}, "
            f"not the pinned {pin.toolchain}"
        )


def _c18_same_packages(ctx: Ctx, manifest: _C18Manifest) -> None:
    """Every manifest package commit equals the pristine root manifest's rev (R13)."""
    revs = _manifest_revs(ctx.run_dir / "pristine", "pristine", [MANIFEST_NAME])
    if any(revs.get(name) != commit for name, commit in manifest.commits.items()):
        raise _C18Unauditable(
            f"family {ctx.cfg.family} pins packages that differ from Mathlib "
            f"{ctx.cfg.mathlib_rev}'s manifest; it is not auditable under C18"
        )


def _c18_lstat_mode(path: Path) -> int | None:
    try:
        return os.lstat(path).st_mode
    except FileNotFoundError:
        return None
    except OSError as exc:
        raise SetupError(f"{path}: cannot be inspected: {exc.strerror}") from exc


def _c18_package_entries(packages: Path, manifest: _C18Manifest) -> None:
    """The entries of `pristine/.lake/packages/` are exactly the manifest's package names."""
    mode = _c18_lstat_mode(packages)
    if mode is not None and not stat.S_ISDIR(mode):
        raise SetupError(f"{packages}: not a plain directory")
    try:
        names = {entry.name for entry in os.scandir(packages)} if mode else set()
    except OSError as exc:
        raise SetupError(f"{packages}: cannot be listed: {exc.strerror}") from exc
    extra, missing = (
        sorted(names - manifest.commits.keys()),
        sorted(manifest.commits.keys() - names),
    )
    if extra or missing:
        raise SetupError(
            f"packages/ entries differ from the manifest's packages: extra {extra}, missing {missing}"
        )


def _c18_walk(top: Path) -> Iterator[Path]:
    """Every regular file below `top`; a link or special entry is a SetupError."""
    mode = _c18_lstat_mode(top)
    if mode is None:
        return
    if not stat.S_ISDIR(mode):
        raise SetupError(f"{top}: not a plain directory")
    for here, dirs, files in os.walk(top, onerror=_raise_walk_error):
        for name in (*dirs, *files):
            entry = Path(here) / name
            kind = os.lstat(entry).st_mode
            if not (stat.S_ISDIR(kind) or stat.S_ISREG(kind)):
                raise SetupError(f"{entry}: symlink or other non-regular entry")
            if stat.S_ISREG(kind):
                yield entry


def _c18_outside_packages(dot_lake: Path) -> Iterator[Path]:
    """The files under `pristine/.lake/` outside `packages/`."""
    mode = _c18_lstat_mode(dot_lake)
    if mode is None:
        return
    if not stat.S_ISDIR(mode):
        raise SetupError(f"{dot_lake}: not a plain directory")
    for entry in sorted(os.scandir(dot_lake), key=lambda e: e.name):
        path = Path(entry.path)
        if entry.name == "packages":
            continue
        if entry.is_symlink() or not (entry.is_file() or entry.is_dir()):
            raise SetupError(f"{path}: symlink or other non-regular entry")
        if entry.is_file():
            yield path
        else:
            yield from _c18_walk(path)


def _c18_config_ok(rel: PurePosixPath) -> bool:
    return (
        len(rel.parts) == 3
        and rel.parts[0] == "config"
        and C18_CONFIG_DIR.fullmatch(rel.parts[1]) is not None
        and rel.parts[2] in C18_LAKEFILES
    )


def _c18_coverage(pristine: Path, manifest: _C18Manifest) -> None:
    """Every file under `.lake/` outside `packages/`, and under each package's `.lake/`, is expected."""
    dot_lake = pristine / ".lake"
    for path in _c18_outside_packages(dot_lake):
        rel = PurePosixPath(path.relative_to(dot_lake).as_posix())
        if not _c18_config_ok(rel):
            raise SetupError(
                f"{path.relative_to(pristine).as_posix()}: not an expected file"
            )
    packages = dot_lake / "packages"
    for name in sorted(manifest.commits):
        lake = packages / name / ".lake"
        for path in _c18_walk(lake):
            rel = path.relative_to(lake)
            if rel.parts[0] != "build":
                raise SetupError(
                    f"{name}: {path.relative_to(pristine).as_posix()}: not an expected file"
                )


def _c18_compared(packages: Path, manifest: _C18Manifest) -> dict[str, str]:
    """The compared set under `pristine/`, against the manifest (R14)."""
    try:
        found = audit_mathlib.compared_set(packages)
        with_build = audit_mathlib.packages_with_build(packages)
    except audit_mathlib.BuildError as exc:
        raise SetupError(str(exc)) from exc
    if not found:
        raise SetupError("no compared file under pristine/.lake/packages")
    for pkg in sorted(with_build):
        if not any(key.startswith(f"{pkg}/") for key in found):
            raise SetupError(f"{pkg}: has a build directory and no compared file")
    problems = [
        f"{key}: only in {'pristine' if key in found else 'the manifest'}"
        for key in sorted(found.keys() ^ manifest.files.keys())
    ]
    problems += [
        f"{key}: manifest {manifest.files[key]}, pristine {found[key]}"
        for key in sorted(found.keys() & manifest.files.keys())
        if found[key] != manifest.files[key]
    ]
    if problems:
        more = f" (and {len(problems) - 1} more)" if len(problems) > 1 else ""
        raise SetupError(f"{problems[0]}{more}; {C18_SERVED}")
    return found


def _c18_ignored(packages: Path, manifest: _C18Manifest) -> None:
    """Each package checkout's ignored entries are a subset of {`.lake/`}."""
    for name in sorted(manifest.commits):
        out = _c2_git(
            packages / name,
            "status",
            "--porcelain",
            "--ignored=traditional",
            "--untracked-files=normal",
        )
        for line in out.splitlines():
            if line.startswith("!! ") and line[3:] != ".lake/":
                raise SetupError(f"{name}: ignored entry {line[3:]}")


def _c18_rules(ctx: Ctx) -> tuple[int, str]:
    pristine = ctx.run_dir / "pristine"
    family, rev = ctx.cfg.family, str(ctx.cfg.mathlib_rev)
    tools = ctx.repo_root / "audits" / "tools.json"
    try:
        pin = load_mathlib_pin(tools, rev)
    except ConfigError as exc:
        raise _C18Unauditable(str(exc)) from exc
    if pin is None:
        raise _C18Unauditable(
            f'no pin; add audits/tools.json mathlib["{rev}"] by PR from the output of: '
            f"make audit-mathlib FAMILY={family}"
        )
    path = ctx.cache_root / "audit-tools" / "mathlib-src" / rev / "MANIFEST.json"
    manifest = _c18_manifest(path, pin, family)
    _c18_identity(ctx, pin, manifest)
    _c18_same_packages(ctx, manifest)
    packages = pristine / ".lake" / "packages"
    _c18_package_entries(packages, manifest)
    _c18_coverage(pristine, manifest)
    found = _c18_compared(packages, manifest)
    _c18_ignored(packages, manifest)
    return len(found), manifest.lean


def _c18_scrub(text: str, ctx: Ctx) -> str:
    """The text through `_path_pairs`: C18 text is published, so it names no host path.

    The run, cache and repo roots become `<run>`, `<cache>` and `<repo>`, and home becomes `~`,
    each as given and resolved and only up to a path boundary, as results.json is scrubbed.
    """
    return _scrub(text, _path_pairs(ctx))


def check_c18(ctx: Ctx) -> CheckResult:
    """C18 (R12 to R14): pristine Mathlib's build equals a from-source build of the pinned commit."""
    started = time.monotonic()
    reason, count, lean, status = "", 0, "", "fail"
    try:
        count, lean = _c18_rules(ctx)
    except (_C18Unauditable, ToolError, OSError) as exc:
        reason, status = _c18_scrub(str(exc), ctx), "error"
    except SetupError as exc:
        reason = _c18_scrub(str(exc), ctx)
    result = _finish(
        ("C18", "Mathlib from source"), started, reason, {"files": count}, status
    )
    return dataclasses.replace(result, detail=reason or f"lean={lean}")


# --- C3 challenge build and export, C4 sanity theorems (R10, R11) -----------------------

EXPORT_KINDS = ("thm", "def", "inductive", "opaque", "quot", "axiom")
RECORD_KIND = re.compile(rb'\{"([A-Za-z_]+)"')
SORRY_WARNING = "declaration uses `sorry`"
LEAN_WARNING = re.compile(r"(?P<file>[^\s:][^:]*):\d+:\d+: warning: (?P<msg>.*)")
LAKE_WARNING = re.compile(r"warning: (?:(?P<file>[^\s:][^:]*):\d+:\d+: )?(?P<msg>.*)")
# R19: Lake's advisory carries no `:line:col:`; only the module and package vary.
MODULE_SYSTEM_ADVISORY = re.compile(
    r"warning: (?P<file>[^\s:][^:]*): imports "
    r"`(?P<module>[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)` "
    r"from package `(?P<package>[A-Za-z0-9_.-]+)`, "
    r"which is designed for use with the module system; "
    r"consider adding `module` to the start of this file",
    re.ASCII,
)
AXIOMS_LISTED = re.compile(r"'(?P<name>.+)' depends on axioms: \[(?P<axioms>.+)\]")
AXIOMS_NONE = re.compile(r"'(?P<name>.+)' does not depend on any axioms")
MAX_LINE = 64 * 1024 * 1024
SANITY_FILE = "Sanity.lean"
SANITY_TIMEOUT = 3600.0
EXPORT_SCRIPT = 'out=$1; shift; exec "$@" > "$out"'
KEYWORD_EDGE = r"(?<![\w.'])"
FORBIDDEN_COMMANDS = re.compile(KEYWORD_EDGE + r"(example|axiom)(?![\w.'])")
FLAT_ONLY = ("namespace", "section", "private", "protected")
BANNED_COMMANDS = re.compile(
    KEYWORD_EDGE
    + r"(namespace|section|private|protected|#eval|run_cmd|run_tac|elab|macro"
    + r"|macro_rules|elab_rules|syntax|notation|initialize|builtin_initialize"
    + r"|set_option)(?![\w.'])"
)
PRINT_AXIOMS = re.compile(KEYWORD_EDGE + r"#print\s+axioms\s+(\S+)")
DECLARED_THEOREM = re.compile(
    KEYWORD_EDGE + r"(?:theorem|lemma)\s+([^\s:({\[]+)(?![\w.'])"
)
RAW_OPEN = re.compile(r'r(?P<hashes>#*)"')
RAW_BEFORE = re.compile(r"[\w'.]")
CHAR_QUOTES = ("'\\\"'", "'\"'")


def _join_wrapped(out: str) -> list[str]:
    """Lines of `out`, an indented line joined onto a result whose `[` is still open."""
    lines: list[str] = []
    for line in out.splitlines():
        if lines and line[:1].isspace() and "[" in lines[-1] and "]" not in lines[-1]:
            lines[-1] += " " + line.strip()
        else:
            lines.append(line)
    return lines


def parse_axioms(out: str) -> dict[str, frozenset[str]] | None:
    """Both `#print axioms` forms (R10); None on any other non-blank line."""
    found: dict[str, frozenset[str]] = {}
    for line in _join_wrapped(out):
        if not line.strip():
            continue
        listed, none = AXIOMS_LISTED.fullmatch(line), AXIOMS_NONE.fullmatch(line)
        match = listed or none
        if match is None or match["name"] in found:
            return None
        axioms = listed["axioms"].split(", ") if listed else []
        found[match["name"]] = frozenset(axioms)
    return found


@dataclass(frozen=True)
class ExportStats:
    counts: dict[str, int]  # records by first key, for the declaration kinds
    theorems: frozenset[str]  # wanted names that have a `thm` record with a value
    axioms: frozenset[str] = frozenset()  # the dotted name of every `axiom` record


Component = tuple[str, str | int]  # ("s", text) or ("n", number)
Name = tuple[Component, ...]


def _export_int(value: Any, what: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise SetupError(f"export: {what} is not an integer")
    return value


def _component(kind: str, part: dict[str, Any]) -> Component:
    if kind == "str":
        if not isinstance(part["str"], str):
            raise SetupError("export: a str name component is not text")
        return ("s", part["str"])
    number = _export_int(part["i"], "a num name component")
    if number < 0:
        raise SetupError("export: a num name component is negative")
    return ("n", number)


class _Names:
    """The interned-name table: every `in` record binds a fresh index to a known parent."""

    def __init__(self) -> None:
        self.table: dict[int, tuple[int, Component]] = {}

    def bind(self, record: dict[str, Any]) -> None:
        index = _export_int(record["in"], "a name index")
        if index == 0 or index in self.table:
            raise SetupError(f"export: name index {index} is reserved or bound twice")
        if ("str" in record) == ("num" in record):
            raise SetupError(f"export: name {index} needs exactly one of str and num")
        kind = "str" if "str" in record else "num"
        part = record[kind]
        parent = _export_int(part["pre"], "a name parent")
        if parent != 0 and parent not in self.table:
            raise SetupError(f"export: name {index} has an unbound parent {parent}")
        self.table[index] = (parent, _component(kind, part))

    def dotted(self, index: int) -> str:
        """The name as text; a text component holding a dot is shown as `«a.b»`."""
        return ".".join(
            f"«{part}»" if kind == "s" and "." in str(part) else str(part)
            for kind, part in self.resolve(index)
        )

    def resolve(self, index: int) -> Name:
        parts: list[Component] = []
        while index != 0:
            if index not in self.table:
                raise SetupError(f"export: name {index} is not an interned name")
            index, part = self.table[index]
            parts.append(part)
        return tuple(reversed(parts))


@dataclass
class _Scan:
    names: _Names
    wanted: dict[Name, str]  # pinned name components -> dotted text
    seen: set[str]
    found: set[str]
    axioms: set[str] = field(default_factory=set)


def _load_record(line: bytes, number: int) -> dict[str, Any]:
    try:
        record = json.loads(line)
    except (ValueError, RecursionError) as exc:
        raise SetupError(f"export: line {number} is not JSON: {exc}") from exc
    if not isinstance(record, dict):
        raise SetupError(f"export: line {number} is not a record")
    return record


def _scan_theorem(body: dict[str, Any], scan: _Scan) -> None:
    """A pinned name has one `thm` record; it counts as found only with an int `value`."""
    label = scan.wanted.get(scan.names.resolve(_export_int(body["name"], "a thm name")))
    if label is None:
        return
    if label in scan.seen:
        raise SetupError(f"export: theorem {label} is declared twice")
    scan.seen.add(label)
    if "value" in body:
        _export_int(body["value"], f"the value of theorem {label}")
        scan.found.add(label)


def _scan_axiom(body: dict[str, Any], scan: _Scan) -> None:
    """Every `axiom` record names itself; the name is resolved strictly."""
    scan.axioms.add(scan.names.dotted(_export_int(body["name"], "an axiom name")))


def _count_record(kind: str, line: bytes, number: int, scan: _Scan) -> None:
    try:
        if kind == "in":
            scan.names.bind(_load_record(line, number))
        elif kind == "thm" and scan.wanted:
            _scan_theorem(_load_record(line, number)["thm"], scan)
        elif kind == "axiom":
            _scan_axiom(_load_record(line, number)["axiom"], scan)
    except (KeyError, TypeError) as exc:
        raise SetupError(f"export: line {number} is malformed: {exc!r}") from exc


def _record_kind(line: bytes, number: int) -> str:
    """The first key of a record line; line 1 must be `meta` and no other line may be."""
    match = RECORD_KIND.match(line)
    if match is None or (number == 1) != (match[1] == b"meta"):
        where = "must start with a meta record" if number == 1 else "is not a record"
        raise SetupError(f"export: line {number} {where}")
    return match[1].decode("ascii")


def _export_lines(path: Path) -> Iterator[tuple[int, str, bytes]]:
    """(number, kind, line) of every record of an export, streamed. An overlong line, a
    line that is not a record and an empty file are refused."""
    number = 0
    with path.open("rb") as handle:
        while line := handle.readline(MAX_LINE + 1):
            number += 1
            if len(line) > MAX_LINE:
                raise SetupError(
                    f"export: line {number} is longer than {MAX_LINE} bytes"
                )
            yield number, _record_kind(line, number), line
    if number == 0:
        raise SetupError("export: the file is empty, it must start with a meta record")


def export_stats(path: Path, names: frozenset[str] = frozenset()) -> ExportStats:
    """Stream an NDJSON export, counting each record kind by its first key (R11).

    `names` are dotted theorem names made of text components only; one matches a
    `thm` record whose resolved name has exactly those components.
    """
    counts: dict[str, int] = dict.fromkeys(EXPORT_KINDS, 0)
    pinned: dict[Name, str] = {
        tuple(("s", part) for part in n.split(".")): n for n in names
    }
    scan = _Scan(_Names(), pinned, set(), set())
    for number, kind, line in _export_lines(path):
        if kind in counts:
            counts[kind] += 1
        _count_record(kind, line, number, scan)
    return ExportStats(counts, frozenset(scan.found), frozenset(scan.axioms))


def attest(sha: str, ref: str | None) -> str:
    """Compare an export hash with its pinned reference: match, mismatch or unattested."""
    if ref is None:
        return "unattested"
    return "match" if sha == ref else "mismatch"


def append_export_hash(ctx: Ctx, path: Path) -> str:
    """Append `<sha256>  <path relative to the run>` to `exports.sha256`; return the hash."""
    digest = file_sha256(path)
    rel = path.relative_to(ctx.run_dir).as_posix()
    with (ctx.run_dir / "exports.sha256").open("a", encoding="utf-8") as handle:
        handle.write(f"{digest}  {rel}\n")
    return digest


class Step(NamedTuple):
    """One sandboxed command in `pristine/`: its label, writable binds and timeout."""

    label: str
    writable: tuple[str, ...]
    timeout: float
    env: tuple[tuple[str, str], ...] = ()  # beside the sandbox's own


C3_WRITABLE = ("pristine/.lake/build", "pristine/.lake/config", "exports/challenge")
# an export writes its own file and nothing of the tree it reads
C3_EXPORT_WRITABLE = ("exports/challenge",)


@dataclass
class Evidence:
    """What a check's sandboxed steps produced: the largest peak and their output."""

    peak_rss_kb: int | None = None
    parts: list[str] = field(default_factory=list)
    kernels: list[Any] = field(default_factory=list)
    c10: dict[str, Any] | None = None

    def add(self, label: str, proc: Proc) -> None:
        if proc.peak_rss_kb is not None:
            self.peak_rss_kb = max(self.peak_rss_kb or 0, proc.peak_rss_kb)
        self.parts.append(f"== {label}: exit {proc.rc} ==\n{proc.out}{proc.err}")

    def write(self, ctx: Ctx, check_id: str) -> str:
        """Write `logs/<id>.log` under the run directory; return its relative name."""
        if not self.parts:
            return ""
        rel = f"logs/{check_id}.log"
        _write(ctx.run_dir / rel, "\n".join(self.parts).encode("utf-8"))
        return rel


# ---- direct starts: no `lake env` after audited code has run ----
#
# `lake env` also puts the tree's `.lake/build/bin` first on PATH and its
# `.lake/build/lib` first on LD_LIBRARY_PATH, and reads the configuration cached
# in the tree. So a program is started by absolute path with what it needs.


def _lean_path(tree: str, packages: Sequence[str], sysroot: str) -> str:
    """`tree`'s LEAN_PATH: the toolchain's library, the manifest's packages, last
    first, then the root. A package without a built library is listed too.

    `lake env` has the same entries with the toolchain's last, where a tree's own
    `Init.olean` would be loaded in place of the toolchain's."""
    library = PurePosixPath(".lake/build/lib/lean")
    root = PurePosixPath("/w") / tree
    homes = [root / ".lake" / "packages" / name for name in reversed(packages)]
    built = [str(home / library) for home in (*homes, root)]
    return ":".join([f"{sysroot}/lib/lean", *built])


def _sysroot(ctx: Ctx, *, source: bool = False) -> str:
    """The audited toolchain inside the sandbox: the release, or the source-built tree."""
    name = audit_toolchain.elan_name(_toolchain(ctx.cfg))
    return f"/src-tc/{name}" if source else str(ELAN_TOOLCHAINS / name)


def _direct_env(ctx: Ctx, tree: str, sysroot: str) -> tuple[tuple[str, str], ...]:
    """The environment of a program started directly in `tree`. With LEAN_SYSROOT set,
    no checker looks a bare `lean` up to find its libraries."""
    if ctx.lean_packages is None:
        raise ToolError("the Lake packages of this run were not read at setup")
    path = _lean_path(tree, ctx.lean_packages, sysroot)
    return (("LEAN_PATH", path), ("LEAN_SYSROOT", sysroot))


def _tree_sandbox(ctx: Ctx, tree: str, writable: tuple[str, ...]) -> Sandbox:
    return Sandbox(
        run_dir=ctx.run_dir,
        tools_dir=ctx.cache_root / "audit-tools",
        elan_dir=ctx.elan_dir or Path.home() / ".elan",
        writable=writable,
        overlay_tree=tree,
        scope=ctx.scope,
    )


def _not_run_reason(proc: Proc) -> str | None:
    """Why a step reached no judgment (R18), or None when it ran to an exit."""
    if not proc.started:
        return "the sandbox did not start"
    if proc.timed_out:
        return "ran out of resources: timed out"
    if proc.oom_killed:
        return "ran out of resources: out of memory"
    if proc.signal is not None:
        return f"killed (signal {proc.signal})"
    if proc.rc in NOT_RUNNABLE:
        return f"the command could not run (exit {proc.rc})"
    return None


# Lake exits 1 when a Lean it ran crashed, and prints the status on stdout.
LAKE_CRASH = re.compile(r"error: Lean exited with code ([0-9]{1,10})")


def lake_crash(proc: Proc) -> str | None:
    """Why a failed `lake build` reached no judgment (R2): a Lean it ran crashed.

    Audited code can kill its own process and so turn its `fail` into `error`; neither
    is a pass."""
    if proc.rc == 0:
        return None
    for line in proc.out.splitlines():
        found = LAKE_CRASH.fullmatch(line)
        if found is not None and int(found[1]) > 128:
            return f"Lean crashed (exit code {found[1]})"
    return None


# ---- source-toolchain attestation (R10, R11, R16) ----

# The comparator's source toolchain is fixed; the audited one is the config's.
COMPARATOR_SOURCE = "leanprover/lean4:v4.36.0"
# Where a glibc library may resolve on the host (R10); a workspace copy is refused.
GLIBC_DIRS = ("/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu", "/lib64")
INTERPRETER = "ld-linux-x86-64.so.2"
# R10 traces with the loader's `--list`, not ldd's LD_TRACE_LOADED_OBJECTS=1: set on the
# sandbox, that would also reach READY_WRAPPER's /bin/sh, which would be traced, not run.
LOADER = "/lib64/ld-linux-x86-64.so.2"
VDSO = "linux-vdso.so.1"
# The program's own entry in a `--list` trace, which has no name. glibc prints it or not at
# random: `mode_trace_program` in its elf/rtld.c is never initialised for `--list`. The trace
# starts with the program, and a library always has a name, so only a first line may match.
PROGRAM_LINE = re.compile(r"\(0x[0-9a-f]+\)")
# Tree-relative paths of the binaries R10 checks with the loader trace, per role: the audited
# role is C15 and C16's tree, the comparator role is C17's.
COMPARATOR_ROLE_BINARIES = (
    "bin/lake",
    "bin/lean",
    "bin/leanchecker-paranoid",
    "bin/nanoda_bin",
    "bin/con-leche",
    "bin/con-ron",
)
LDD_TIMEOUT = 120.0
CMP_SOURCE = "cmp-source"


def _source_set(toolchain: str) -> tuple[str, ...]:
    """The audited toolchain, then the comparator's, de-duplicated."""
    if toolchain == COMPARATOR_SOURCE:
        return (toolchain,)
    return (toolchain, COMPARATOR_SOURCE)


def source_toolchains(cfg: AuditConfig) -> tuple[str, ...]:
    """The source toolchains of an audit: its own and the comparator's."""
    return _source_set(_toolchain(cfg))


def audited_role_binaries(toolchain: str) -> tuple[str, ...]:
    """The binaries C15 and C16 start from the audited toolchain's tree: its
    `leanchecker` and its exporter."""
    exporter = (
        "bin/leanexport" if _core_exporter(toolchain) else "lean4export/lean4export"
    )
    return ("bin/leanchecker", exporter)


def _source_reason(toolchain: str, what: str) -> str:
    return (
        f"source toolchain {toolchain}: {what}; "
        f"run make audit-toolchain TOOLCHAIN={toolchain}"
    )


def _pin_reason(
    tools: Path, toolchain: str, tree: Path
) -> tuple[str | None, tuple[Path, str] | None]:
    """Re-hash one tree, then check its manifest pin and commits; the tree's root if clean."""
    if not tree.is_dir():
        return _source_reason(toolchain, f"no tree at {tree}"), None
    checked = audit_toolchain.verify(tree)
    if checked.manifest is None or checked.manifest_sha256 is None:
        return _source_reason(toolchain, checked.problem or "no manifest read"), None
    if checked.problem is not None:
        return _source_reason(toolchain, checked.problem), None
    try:
        pins = audit_toolchain.load_source_pins(tools, toolchain)
        pinned = pins.manifest_sha256
        expected = audit_toolchain.expected_commits(tools, toolchain)
    except audit_toolchain.ToolchainError as exc:
        return _source_reason(toolchain, str(exc)), None
    if pinned is None:
        return f"source toolchain {toolchain}: manifest not pinned", None
    if pinned != checked.manifest_sha256:
        what = f"manifest sha256 {checked.manifest_sha256} differs from pin {pinned}"
        return _source_reason(toolchain, what), None
    if checked.manifest.commits != expected:
        names = sorted(set(expected) | set(checked.manifest.commits))
        bad = next(
            n for n in names if checked.manifest.commits.get(n) != expected.get(n)
        )
        what = f"manifest commits differ from audits/tools.json at {bad}"
        return _source_reason(toolchain, what), None
    problem = audit_toolchain.provenance_problem(checked.manifest, pins)
    if problem is not None:
        # the manifest pin matched, so the pinned manifest disagrees with tools.json:
        # a rebuild alone leaves the pin stale
        return (
            f"source toolchain {toolchain}: {problem}; the pinned manifest disagrees "
            "with audits/tools.json: rebuild with make audit-toolchain "
            f"TOOLCHAIN={toolchain} and re-pin source.manifest_sha256"
        ), None
    return None, (tree / checked.manifest.root, checked.manifest_sha256)


def _under(path: str, directory: str) -> bool:
    return posixpath.normpath(path).startswith(directory + "/")


def _ldd_line_reason(toolchain: str, binary: str, line: str, prefix: str) -> str | None:
    """Why one loader-trace line is refused (R10), or None when it is accepted."""
    text = line.strip()
    if "not found" in text:
        name = text.split()[0]
        return _source_reason(toolchain, f"{binary} has library {name} not found")
    left, arrow, right = text.partition("=>")
    words = left.split()
    if not words:
        return _source_reason(toolchain, f"{binary}: unparsed ldd line {text}")
    name = words[0]
    resolved = right.split()
    if arrow:
        path = resolved[0] if resolved and resolved[0].startswith("/") else None
    elif name == VDSO:
        return None
    else:
        path = name if name.startswith("/") else None
    if path is None:
        return _source_reason(toolchain, f"{binary}: unparsed ldd line {text}")
    if _under(path, prefix):
        return None
    glibc = audit_toolchain.GLIBC
    if (
        posixpath.basename(name) in glibc
        and posixpath.basename(path) in glibc
        and any(_under(path, d) for d in GLIBC_DIRS)
    ):
        return None
    return _source_reason(toolchain, f"{binary} loads {path} from outside the tree")


def _ldd_reason(toolchain: str, binary: str, out: str, prefix: str) -> str | None:
    lines = [line for line in out.splitlines() if line.strip()]
    if not any(posixpath.basename(line.split()[0]) == INTERPRETER for line in lines):
        what = f"{binary}: loader trace names no {INTERPRETER} interpreter"
        return _source_reason(toolchain, what)
    if PROGRAM_LINE.fullmatch(lines[0].strip()):
        lines = lines[1:]
    for line in lines:
        found = _ldd_line_reason(toolchain, binary, line, prefix)
        if found is not None:
            return found
    return None


def source_sandbox(
    ctx: Ctx,
    writable: tuple[str, ...],
    overlay_tree: str | None = None,
    *,
    tunables: bool = True,
) -> Sandbox:
    """The sandbox of a C15 to C17 step: the audit's source trees at /src-tc, no elan directory.

    The attestation's loader traces and the checks build their sandboxes here. C16's runs have
    exactly the attested shapes; C15's sol run drops the `/w/exports/source/solution` bind
    and nothing else, and a bind under `/w/exports` cannot change which library a binary
    resolves, so the attestation covers it.
    """
    toolchains = source_toolchains(ctx.cfg)
    if len(ctx.source_roots) != len(toolchains):
        raise SetupError("source_sandbox: the source trees are not attested")
    return Sandbox(
        run_dir=ctx.run_dir,
        tools_dir=ctx.cache_root / "audit-tools",
        elan_dir=ctx.elan_dir or Path.home() / ".elan",
        writable=writable,
        overlay_tree=overlay_tree,
        tunables=tunables,
        scope=ctx.scope,
        src_trees=tuple(
            (ctx.source_roots[t], audit_toolchain.elan_name(t)) for t in toolchains
        ),
        bind_elan=False,
    )


def _ldd_sandbox(ctx: Ctx, cwd: str) -> Sandbox:
    """C16's export shapes in pristine and sol, C17's (comparator) in cmp-source, each
    with the environment of the program the trace stands for."""
    for tree, kind in (("pristine", "challenge"), ("sol", "solution")):
        if cwd == f"/w/{tree}":
            sandbox = source_sandbox(ctx, (f"exports/source/{kind}",), tree)
            env = _direct_env(ctx, tree, _sysroot(ctx, source=True))
            return dataclasses.replace(sandbox, env=env)
    return source_sandbox(ctx, (), None, tunables=False)


def _ldd_runs(ctx: Ctx) -> list[tuple[str, str, list[str], str]]:
    """(toolchain, binary, command, cwd) for every R10 loader trace."""
    (ctx.run_dir / CMP_SOURCE).mkdir(exist_ok=True)
    for kind in ("challenge", "solution"):
        (ctx.run_dir / "exports" / "source" / kind).mkdir(parents=True, exist_ok=True)
    audited = _toolchain(ctx.cfg)
    runs = []
    for toolchain in source_toolchains(ctx.cfg):
        name = audit_toolchain.elan_name(toolchain)
        # a tree playing both roles is traced in both shapes
        roles: list[tuple[tuple[str, ...], tuple[str, ...]]] = []
        if toolchain == audited:
            # C15 and C16 run in pristine and sol
            roles.append((("/w/pristine", "/w/sol"), audited_role_binaries(toolchain)))
        if toolchain == COMPARATOR_SOURCE:
            # C17 runs in cmp-source
            roles.append(((f"/w/{CMP_SOURCE}",), COMPARATOR_ROLE_BINARIES))
        for cwds, binaries in roles:
            for cwd in cwds:
                for rel in binaries:
                    binary = f"/src-tc/{name}/{rel}"
                    runs.append((toolchain, binary, [LOADER, "--list", binary], cwd))
    return runs


def _ldd_binaries(ctx: Ctx) -> str | None:
    for index, (toolchain, binary, cmd, cwd) in enumerate(_ldd_runs(ctx)):
        proc = run_sandboxed(
            cmd,
            cwd_inside=cwd,
            sandbox=_ldd_sandbox(ctx, cwd),
            timeout=LDD_TIMEOUT,
            label=f"ldd{index}",  # a systemd unit label is alphanumeric
        )
        why = _not_run_reason(proc)
        if why is None and proc.rc != 0:
            why = f"exit {proc.rc}"
        if why is not None:
            what = f"ldd {binary} failed ({why}): {proc.err.strip()[-200:]}"
            return _source_reason(toolchain, what)
        prefix = f"/src-tc/{audit_toolchain.elan_name(toolchain)}"
        found = _ldd_reason(toolchain, binary, proc.out, prefix)
        if found is not None:
            return found
    return None


def _attest_all(ctx: Ctx) -> str | None:
    tools = ctx.repo_root / "audits" / "tools.json"
    found: dict[str, tuple[Path, str]] = {}
    first: str | None = None
    toolchains = source_toolchains(ctx.cfg)
    for toolchain in toolchains:
        tree = audit_toolchain.tree_dir(ctx.cache_root, toolchain)
        reason, tree_found = _pin_reason(tools, toolchain, tree)
        if reason is not None:
            first = first or reason
        elif tree_found is not None:
            found[toolchain] = tree_found
    if first is not None:
        return first
    ctx.source_roots = {t: found[t][0] for t in toolchains}
    reason = _ldd_binaries(ctx)
    if reason is None:
        ctx.source_manifests.update({t: found[t][1] for t in toolchains})
    return reason


def attest_sources(ctx: Ctx) -> str | None:
    """The first R10 reason a source toolchain cannot be trusted, else None; run once."""
    if not ctx.source_attested:
        try:
            ctx.source_attestation = _attest_all(ctx)
        except (MeasurementError, OSError, SetupError, ToolError) as exc:
            # no judgment is a reason too: the run goes on and C15 to C17 report it
            ctx.source_attestation = (
                f"source attestation could not run: {type(exc).__name__}: {exc}"
            )
        ctx.source_attested = True
    return ctx.source_attestation


def _run_step(
    cmd: list[str], cwd: str, sandbox: Sandbox, step: Step, evidence: Evidence
) -> Proc:
    """Run cmd in `cwd`; a step that did not run to completion is a ToolError."""
    proc = run_sandboxed(
        cmd,
        cwd_inside=cwd,
        sandbox=dataclasses.replace(sandbox, env=(*sandbox.env, *step.env)),
        timeout=step.timeout,
        label=step.label,
    )
    evidence.add(step.label, proc)
    why = _not_run_reason(proc)
    if why is not None:
        raise ToolError(f"{step.label}: {why}: {proc.err.strip()[-300:]}")
    return proc


def _run_in_tree(
    ctx: Ctx, cmd: list[str], step: Step, evidence: Evidence, tree: str = "pristine"
) -> Proc:
    """Run cmd in `/w/<tree>` with the step's writable binds."""
    sandbox = _tree_sandbox(ctx, tree, step.writable)
    return _run_step(cmd, f"/w/{tree}", sandbox, step, evidence)


def _require_exit_zero(proc: Proc, what: str) -> None:
    if proc.rc != 0:
        raise SetupError(f"{what}: exited {proc.rc}: {proc.err.strip()[-300:]}")


def _require_build_zero(proc: Proc, what: str) -> None:
    """`_require_exit_zero` for a step that runs `lake build`: a crash is no verdict."""
    why = lake_crash(proc)
    if why is not None:
        raise ToolError(f"{what}: {why}: {proc.err.strip()[-300:]}")
    _require_exit_zero(proc, what)


def _reason_of(check: tuple[str, str], exc: Exception) -> str:
    """The exception's message; an empty one is named (R18), since `_finish` maps "" to pass."""
    return str(exc) or f"{check[0]}: {type(exc).__name__} without a message"


def _run_check(
    ctx: Ctx,
    check: tuple[str, str],
    rules: Callable[[Ctx, dict[str, int], Evidence], str],
) -> CheckResult:
    """Run a check's rules; fail on a judgment, error on no judgment; keep the evidence."""
    started = time.monotonic()
    counts: dict[str, int] = {}
    evidence = Evidence()
    reason, detail, log, status = "", "", "", "fail"
    try:
        try:
            detail = rules(ctx, counts, evidence)
        finally:
            log = evidence.write(ctx, check[0])
    except (ToolError, MeasurementError, OSError) as exc:
        reason, status = _reason_of(check, exc), "error"
    except SetupError as exc:
        reason = _reason_of(check, exc)
    except Away as exc:
        reason, status = _reason_of(check, exc), "away"
    result = _finish(check, started, reason, counts, status)
    result.detail = detail or reason
    result.log = log
    result.peak_rss_kb = evidence.peak_rss_kb
    result.kernels = evidence.kernels or None
    result.c10 = evidence.c10
    return result


def _challenge_owner(
    cmps: tuple[Comparator, ...], file: str | None
) -> list[Comparator]:
    """The comparators whose mapped pristine challenge path is `file`."""
    rel = (file or "").removeprefix("./").removeprefix("/w/pristine/")
    return [c for c in cmps if rel == _pristine_challenge_rel(c)]


def _warning_counts(
    cmps: tuple[Comparator, ...],
    text: str,
    advisory: dict[str, int] | None = None,
) -> dict[str, int]:
    """Count the `sorry` warnings per comparator; any other warning is a SetupError.

    With an `advisory` sink (R19, v4.36.0 and later) Lake's module-system advisory on a
    comparator's challenge is also accepted, and counted once per imported module into the sink per comparator.
    """
    counts = dict.fromkeys((c.name for c in cmps), 0)
    if advisory is not None:
        advisory.update(dict.fromkeys(counts, 0))
    seen: set[tuple[str, str, str]] = set()
    for line in text.splitlines():
        note = MODULE_SYSTEM_ADVISORY.fullmatch(line)
        if note is not None and advisory is not None:
            owner = _challenge_owner(cmps, note["file"])
            if len(owner) != 1:
                raise SetupError(f"build warning: {line.strip()[:200]}")
            # Lake replays the warnings after `irArts`: one count per (file, module).
            key = (owner[0].name, note["module"], note["package"])
            if key not in seen:
                seen.add(key)
                advisory[owner[0].name] += 1
            continue
        match = LEAN_WARNING.fullmatch(line) or LAKE_WARNING.fullmatch(line)
        if match is None:
            continue
        owner = _challenge_owner(cmps, match["file"])
        if match["msg"] != SORRY_WARNING or len(owner) != 1:
            raise SetupError(f"build warning: {line.strip()[:200]}")
        counts[owner[0].name] += 1
    return counts


def _c3_build(ctx: Ctx, evidence: Evidence, counts: dict[str, int]) -> None:
    """Build the challenge modules; fail on any warning but the expected ones (R11, R19)."""
    cmps = ctx.cfg.comparators
    modules = [c.challenge_module for c in cmps if c.challenge_module]
    if len(modules) != len(cmps):
        raise SetupError("a comparator has no challenge_module")
    step = Step("c3build", C3_WRITABLE, _limit(ctx, BUILD_TIMEOUT))
    proc = _run_in_tree(
        ctx, ["lake", "-f", LAKEFILE, "build", *modules], step, evidence
    )
    if proc.truncated_bytes:
        raise ToolError("c3build: build output truncated, warnings cannot be judged")
    _require_build_zero(proc, "challenge build")
    advisory: dict[str, int] | None = (
        {} if _module_system_toolchain(_toolchain(ctx.cfg)) else None
    )
    sorries = _warning_counts(cmps, proc.out + "\n" + proc.err, advisory)
    for cmp in cmps:
        if sorries[cmp.name] != len(cmp.theorem_names):
            raise SetupError(
                f"{cmp.name}: {sorries[cmp.name]} `sorry` warnings, "
                f"expected {len(cmp.theorem_names)}"
            )
    for name, number in (advisory or {}).items():
        counts[f"{name}.module_system_warnings"] = number


def _target_names(ctx: Ctx, cmp: Comparator) -> list[str]:
    if cmp.targets is None:
        raise SetupError(f"{cmp.name}: no targets file")
    frozen = ctx.targets.get(cmp.name)
    if frozen is None:
        raise SetupError(f"{cmp.name}: targets file {cmp.targets} was not frozen")
    names = list(frozen)
    if not names:
        raise SetupError(f"{cmp.name}: targets file {cmp.targets} is empty")
    return names


def _tool_inside(ctx: Ctx, name: str) -> PurePosixPath:
    """Where the built tool `name` appears inside the sandbox (`/tools/...`)."""
    binary = ctx.tools.get(name)
    if binary is None:
        raise ToolError(f"{name} is not built")
    try:
        return PurePosixPath("/tools") / binary.relative_to(
            ctx.cache_root / "audit-tools"
        )
    except ValueError as exc:
        raise SetupError(f"{name} is outside the tools directory") from exc


def _release_leanexport(toolchain: str) -> str:
    """The audited release toolchain's `leanexport` by absolute path."""
    return str(
        ELAN_TOOLCHAINS / audit_toolchain.elan_name(toolchain) / "bin" / "leanexport"
    )


def _export_cmd(
    ctx: Ctx,
    cmp: Comparator,
    module: str | None,
    out: str,
    *,
    source: bool = False,
) -> list[str]:
    """The exporter, started directly, stdout redirected inside the sandbox to `out`.

    Below v4.35.0 the exporter is the pinned `lean4export`; from v4.35.0 it is Lean core's
    `leanexport`. By default the exporter is the built tool under `/tools` or, for core,
    the release toolchain's `leanexport`; C16 sets `source`, and the audited source tree's
    exporter is named by absolute path through the role resolver.
    """
    if module is None:
        raise SetupError(f"{cmp.name}: no module to export")
    audited = _toolchain(ctx.cfg)
    core = _core_exporter(audited)
    if not source:
        inside = (
            _release_leanexport(audited)
            if core
            else str(_tool_inside(ctx, "lean4export"))
        )
    else:
        inside = _role_binary(
            ctx, audited, "bin/leanexport" if core else "lean4export/lean4export"
        )
    names = _target_names(ctx, cmp)
    base = [inside, module, "--"]
    return ["/bin/sh", "-c", EXPORT_SCRIPT, "sh", out, *base, *names]


class ExportJob(NamedTuple):
    """One exporter run (lean4export, or core leanexport from v4.35.0): which export, of which module, in which tree and step."""

    kind: str  # `challenge` or `solution`
    module: str | None
    tree: str
    step: Step
    source: bool = False  # C16: the source toolchain's exporter, under exports/source/


def _export_plan(
    ctx: Ctx, cmp: Comparator, job: ExportJob
) -> tuple[str, list[str], Sandbox]:
    """The export's path relative to the run, its command and its sandbox."""
    if not job.source:
        rel = f"exports/{job.kind}/{cmp.name}.ndjson"
        cmd = _export_cmd(ctx, cmp, job.module, f"/w/{rel}")
        return rel, cmd, _tree_sandbox(ctx, job.tree, job.step.writable)
    rel = f"exports/source/{job.kind}/{cmp.name}.ndjson"
    cmd = _export_cmd(ctx, cmp, job.module, f"/w/{rel}", source=True)
    return rel, cmd, source_sandbox(ctx, job.step.writable, job.tree)


def _export_file(
    ctx: Ctx, cmp: Comparator, job: ExportJob, evidence: Evidence
) -> Path | None:
    """Run the export; the host path of the regular file it wrote, else None."""
    rel, cmd, sandbox = _export_plan(ctx, cmp, job)
    env = _direct_env(ctx, job.tree, _sysroot(ctx, source=job.source))
    step = job.step._replace(env=env)
    proc = _run_step(cmd, f"/w/{job.tree}", sandbox, step, evidence)
    exporter = "leanexport" if _core_exporter(_toolchain(ctx.cfg)) else "lean4export"
    _require_exit_zero(proc, f"{cmp.name}: {'source ' if job.source else ''}{exporter}")
    path = ctx.run_dir / rel
    if path.is_symlink() or not path.is_file():
        return None
    return path


def _run_export(ctx: Ctx, cmp: Comparator, job: ExportJob, evidence: Evidence) -> Path:
    """Export `job.module` to `exports/<kind>/<name>.ndjson`; return the host path."""
    path = _export_file(ctx, cmp, job, evidence)
    if path is None:
        raise SetupError(f"{cmp.name}: the export is not a regular file")
    return path


def _read_export(
    ctx: Ctx, cmp: Comparator, path: Path, counts: dict[str, int]
) -> tuple[str, ExportStats]:
    """Record the export's hash and counts; refuse an empty one or a missing theorem."""
    digest = append_export_hash(ctx, path)
    stats = export_stats(path, frozenset(cmp.theorem_names))
    for kind, number in stats.counts.items():
        counts[f"{cmp.name}.{kind}"] = number
    if sum(stats.counts.values()) == 0:
        raise SetupError(f"{cmp.name}: the export has 0 declarations")
    missing = sorted(set(cmp.theorem_names) - stats.theorems)
    if missing:
        raise SetupError(f"{cmp.name}: the export lacks theorem {', '.join(missing)}")
    return digest, stats


def _c3_export(
    ctx: Ctx, cmp: Comparator, index: int, scratch: tuple[dict[str, int], Evidence]
) -> str:
    """Export one challenge, validate it and return its attestation (R11)."""
    counts, evidence = scratch
    step = Step(f"c3export{index}", C3_EXPORT_WRITABLE, _limit(ctx, BUILD_TIMEOUT))
    job = ExportJob("challenge", cmp.challenge_module, "pristine", step)
    path = _run_export(ctx, cmp, job, evidence)
    digest, _ = _read_export(ctx, cmp, path, counts)
    return attest(digest, cmp.reference_challenge_export_sha256)


def _attestation_notes(cmps: tuple[Comparator, ...], verdicts: list[str]) -> str:
    """`<name>: <verdict>` per comparator; a reference hash that differs fails."""
    notes = "; ".join(f"{c.name}: {v}" for c, v in zip(cmps, verdicts, strict=True))
    if "mismatch" in verdicts:
        raise SetupError(f"reference hash differs: {notes}")
    return notes


def _c3_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    """Build, then export each comparator; return the per-comparator attestations."""
    _c3_build(ctx, evidence, counts)
    _pristine_gate(ctx, built=True)
    verdicts = [
        _c3_export(ctx, cmp, index, (counts, evidence))
        for index, cmp in enumerate(ctx.cfg.comparators)
    ]
    return _attestation_notes(ctx.cfg.comparators, verdicts)


def check_c3(ctx: Ctx) -> CheckResult:
    """C3 (R11): build the challenge modules and export each comparator's targets."""
    return _run_check(ctx, ("C3", "challenge build and export"), _c3_rules)


def _skipped_end(text: str, pos: int) -> int | None:
    """End of the comment or string literal opening at `pos`; None if neither does."""
    if text.startswith("/-", pos):
        return _block_end(text, pos)
    if text.startswith("--", pos):
        end = text.find("\n", pos)
        return len(text) if end < 0 else end
    if text[pos] == '"':
        return _string_end(text, pos)
    raw = RAW_OPEN.match(text, pos)
    if raw is not None and not (pos and RAW_BEFORE.match(text[pos - 1])):
        return _raw_string_end(text, raw.end(), raw["hashes"])
    return None


def _blank_comments_and_strings(text: str) -> str:
    """The text with comments and string contents replaced by spaces, newlines kept."""
    out: list[str] = []
    pos = 0
    while pos < len(text):
        quote = next((q for q in CHAR_QUOTES if text.startswith(q, pos)), None)
        end = None if quote else _skipped_end(text, pos)
        if end is None:
            step = quote or text[pos]
            out.append(step)
            pos += len(step)
        else:
            out.append("".join(c if c == "\n" else " " for c in text[pos:end]))
            pos = end
    return "".join(out)


def _raw_string_end(text: str, pos: int, hashes: str) -> int:
    """Index after the raw string whose opening quote ends at `pos`: no escapes, closed
    by a quote followed by as many `#` as opened it."""
    close = text.find('"' + hashes, pos)
    if close < 0:
        raise SetupError("unterminated string literal")
    return close + 1 + len(hashes)


def _string_end(text: str, pos: int) -> int:
    """Index after the string literal opening at `pos` (a backslash escapes one char)."""
    pos += 1
    while pos < len(text):
        if text[pos] == "\\":
            pos += 2
        elif text[pos] == '"':
            return pos + 1
        else:
            pos += 1
    raise SetupError("unterminated string literal")


def _sanity_text(ctx: Ctx) -> tuple[str, str]:
    data = _read_bytes(ctx.run_dir / "pristine", [SANITY_FILE])
    if data != ctx.sanity_bytes:
        raise ToolError(f"{SANITY_FILE} is not the file the audit wrote")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise SetupError(f"{SANITY_FILE}: cannot be read as UTF-8 text: {exc}") from exc
    return text, hashlib.sha256(data).hexdigest()


def _refuse_commands(code: str) -> None:
    """No `example` or `axiom`; no command that declares more, changes syntax or runs code."""
    banned = FORBIDDEN_COMMANDS.search(code)
    if banned is not None:
        raise SetupError(f"{SANITY_FILE} has an `{banned[1]}` command")
    other = BANNED_COMMANDS.search(code)
    if other is None:
        return
    if other[1] in FLAT_ONLY:
        raise SetupError(
            f"{SANITY_FILE} must be flat: `{other[1]}` is not allowed, "
            "so each name printed is the name declared"
        )
    raise SetupError(f"{SANITY_FILE} has a `{other[1]}` command")


def _sanity_rules(text: str, expected: tuple[str, ...]) -> None:
    """The file declares exactly `expected` theorems and prints each one's axioms once."""
    if not expected:
        raise SetupError("config declares no sanity theorems")
    try:
        code = _blank_comments_and_strings(text)
    except SetupError as exc:
        raise SetupError(f"{SANITY_FILE}: {exc}") from exc
    _refuse_commands(code)
    declared = sorted(DECLARED_THEOREM.findall(code))
    if declared != sorted(expected):
        raise SetupError(
            f"{SANITY_FILE} declares {declared}, sanity_theorems is {sorted(expected)}"
        )
    printed = sorted(PRINT_AXIOMS.findall(code))
    if printed != sorted(expected):
        raise SetupError(
            f"{SANITY_FILE} has `#print axioms` for {printed}, "
            f"sanity_theorems is {sorted(expected)}"
        )


def _judge_axioms(
    out: str,
    expected: tuple[str, ...],
    what: str = "Sanity.lean",
    listed: str = "sanity_theorems",
) -> None:
    got = parse_axioms(out)
    if got is None:
        raise SetupError(f"{what} printed something other than `#print axioms` results")
    if set(got) != set(expected):
        raise SetupError(
            f"#print axioms results {sorted(got)} differ from {listed} {sorted(expected)}"
        )
    for name, axioms in sorted(got.items()):
        extra = sorted(axioms - PERMITTED_AXIOMS)
        if extra:
            raise SetupError(f"{name} depends on {', '.join(extra)}")


def _c4_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    # C3 may have stopped before its own check; a missing module is C3's to report
    _pristine_gate(ctx, built=False)
    text, digest = _sanity_text(ctx)
    expected = ctx.cfg.sanity_theorems
    _sanity_rules(text, expected)
    root = _sysroot(ctx)
    cmd = [f"{root}/bin/lean", SANITY_FILE]
    env = _direct_env(ctx, "pristine", root)
    step = _read_only_step("c4sanity", _limit(ctx, SANITY_TIMEOUT), env)
    proc = _run_in_tree(ctx, cmd, step, evidence)
    if proc.truncated_bytes:
        raise ToolError("c4sanity: output truncated, results cannot be judged")
    _require_exit_zero(proc, f"lean {SANITY_FILE}")
    if proc.err.strip():
        raise SetupError(
            f"lean {SANITY_FILE} wrote to stderr: {proc.err.strip()[:200]}"
        )
    _judge_axioms(proc.out, expected)
    counts["theorems"] = len(expected)
    return f"sanity_sha256 {digest}"


def check_c4(ctx: Ctx) -> CheckResult:
    """C4 (R10): `Sanity.lean` compiles and each sanity theorem uses permitted axioms only."""
    return _run_check(ctx, ("C4", "sanity theorems"), _c4_rules)


SOL_BUILD = Path("sol") / ".lake" / "build"
PREP_WRITABLE = ("sol/.lake/config",)
C5_WRITABLE = ("sol/.lake/build",)
PREP_TIMEOUT = 3600.0
BUILD_PATH_CHARS = re.compile(r"[A-Za-z0-9_./-]+", re.ASCII)
MANIFEST = "manifest.txt"
OLEAN_DIR = "lib/lean/"
HASH_HEX = 64
C6_TOKENS: tuple[str, ...] = (
    "axiom",
    "sorry",
    "admit",
    "native_decide",
    "implemented_by",
    "extern",
    "ofReduceBool",
    "skipKernelTC",
    "run_cmd",
    "initialize",
    "IO.",
    "unsafe",
    "decide +kernel",
)
C6_PATTERNS = {
    "IO.": re.compile(r"(?<![\w'])IO\."),
    "decide +kernel": re.compile(
        r"(?<![\w'])decide\s*(?:\+kernel(?![\w'])|\(\s*kernel\s*:=\s*true\s*\))"
    ),
    "initialize": re.compile(r"(?<![\w'])(?:builtin_)?initialize(?![\w'])"),
}


def prep_sol(ctx: Ctx) -> None:
    """The trusted prep step (R16): `lake env true` in `sol/`, `.lake/config` writable."""
    evidence = Evidence()
    try:
        step = Step("prep", PREP_WRITABLE, PREP_TIMEOUT)
        cmd = ["lake", "-f", LAKEFILE, "env", "true"]
        _require_exit_zero(_run_in_tree(ctx, cmd, step, evidence, "sol"), "prep")
    finally:
        evidence.write(ctx, "prep")


def _build_files(build: Path) -> list[str]:
    """Relative paths of every regular file under `build`; symlinks and specials refused."""
    files: list[str] = []
    pending = [(build, "")]
    while pending:
        folder, prefix = pending.pop()
        with os.scandir(folder) as entries:
            found = sorted(entries, key=lambda e: e.name)
        for entry in found:
            rel = prefix + entry.name
            if BUILD_PATH_CHARS.fullmatch(rel) is None:
                raise SetupError(
                    f"build path has a character outside A-Za-z0-9_./-: {rel!r}"
                )
            if entry.is_symlink():
                raise SetupError(f"build entry {rel} is a symlink")
            if entry.is_dir(follow_symlinks=False):
                pending.append((Path(entry.path), rel + "/"))
            elif entry.is_file(follow_symlinks=False):
                files.append(rel)
            else:
                raise SetupError(f"build entry {rel} is not a regular file")
    return sorted(files)


def _hash_build(build: Path) -> dict[str, str]:
    """`{path: sha256}` of every regular file under `build`; an absent build is a SetupError."""
    try:
        return {rel: file_sha256(build / rel) for rel in _build_files(build)}
    except FileNotFoundError as exc:
        raise SetupError(f"{build.name} cannot be read: {exc.strerror}") from exc


# What Lake writes for a module, as suffixes of the module's path under lib/lean and ir.
MODULE_SUFFIXES = (
    *(
        f"{suffix}{hashed}"
        for suffix in (
            *(".olean", ".olean.server", ".olean.private", ".ilean"),
            *(".ir", ".ir.sig", ".c"),
        )
        for hashed in ("", ".hash")
    ),
    ".trace",
    ".setup.json",
)


def _olean_of(module: str) -> str:
    """The one file under a build that Lean reads as `module`."""
    return f"{OLEAN_DIR}{module.replace('.', '/')}.olean"


def _dotted_file(path: str) -> bool:
    """Whether `path` holds a dot before its suffix: Lean reads `A.B.olean` as the
    module `«A.B»`, which is not `A.B` and which nothing replays."""
    found = [suffix for suffix in MODULE_SUFFIXES if path.endswith(suffix)]
    return bool(found) and "." in path.removesuffix(max(found, key=len))


def _build_problem(
    paths: Sequence[str], modules: Iterable[str], differ: str
) -> str | None:
    """Why the files of a build are not those of `modules`, else None. Paths are
    compared, never names."""
    for path in paths:
        if _dotted_file(path):
            return f"build file {path} has a dot in its module path"
    want = {_olean_of(m): m for m in modules}
    got = {p for p in paths if p.startswith(OLEAN_DIR) and p.endswith(".olean")}
    gap = sorted(
        want.get(p, p[len(OLEAN_DIR) : -len(".olean")].replace("/", "."))
        for p in want.keys() ^ got
    )
    return f"{differ}: {first_items(gap, 5)}" if gap else None


def _olean_count(paths: Sequence[str]) -> int:
    return sum(p.startswith(OLEAN_DIR) and p.endswith(".olean") for p in paths)


# C3: the challenge's build, which C4 and the challenge exports load from
def _pristine_gate(ctx: Ctx, *, built: bool) -> None:
    """Refuse a `pristine` library that holds more than the challenge modules the audit
    had built; with `built`, after that build, one that lacks any of them too."""
    try:
        paths = _build_files(ctx.run_dir / "pristine" / ".lake" / "build")
    except FileNotFoundError:
        paths = []
    modules = {c.challenge_module for c in ctx.cfg.comparators if c.challenge_module}
    if not built:
        modules = {m for m in modules if _olean_of(m) in paths}
    reason = _build_problem(
        paths, modules, "pristine modules differ from the challenge modules"
    )
    if reason is not None:
        raise SetupError(reason)


def _manifest_text(hashes: dict[str, str]) -> str:
    return "".join(f"{hashes[rel]}  {rel}\n" for rel in sorted(hashes))


def _c5_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    step = Step("c5build", C5_WRITABLE, _limit(ctx, BUILD_TIMEOUT))
    cmd = ["lake", "-f", LAKEFILE, "build", "--wfail", SOLUTION_LIB]
    proc = _run_in_tree(ctx, cmd, step, evidence, "sol")
    _require_build_zero(proc, "solution build")
    hashes = _hash_build(ctx.run_dir / SOL_BUILD)
    built = _olean_count(list(hashes))
    counts["modules"], counts["files"] = built, len(hashes)
    differ = "built modules differ from the closure"
    reason = _build_problem(list(hashes), ctx.closure, differ)
    if reason is not None:
        raise SetupError(reason)
    if built != ctx.cfg.expected_modules:
        raise SetupError(
            f"{built} modules built, expected_modules is {ctx.cfg.expected_modules}"
        )
    data = _manifest_text(hashes).encode("ascii")
    _write(ctx.run_dir / MANIFEST, data)
    return f"manifest_sha256 {hashlib.sha256(data).hexdigest()}"


def check_c5(ctx: Ctx) -> CheckResult:
    """C5 (R4, R16, R26): build the solution; the built set is the closure; write the manifest."""
    return _run_check(ctx, ("C5", "solution build"), _c5_rules)


def _manifest_hashes(ctx: Ctx) -> dict[str, str]:
    text = _read_bytes(ctx.run_dir, [MANIFEST], MAX_MANIFEST_BYTES).decode("ascii")
    hashes: dict[str, str] = {}
    for line in text.splitlines():
        digest, sep, rel = (
            line[:HASH_HEX],
            line[HASH_HEX : HASH_HEX + 2],
            line[HASH_HEX + 2 :],
        )
        if sep != "  " or not rel or rel in hashes:
            raise SetupError(f"malformed manifest line {line[:80]!r}")
        hashes[rel] = digest
    if not hashes:
        raise SetupError(f"{MANIFEST} is empty")
    return hashes


def verify_manifest(ctx: Ctx) -> str | None:
    """None when `sol/.lake/build` re-hashes to `manifest.txt`, else the first difference."""
    try:
        want = _manifest_hashes(ctx)
        got = _hash_build(ctx.run_dir / SOL_BUILD)
    except (SetupError, OSError, UnicodeDecodeError) as exc:
        return str(exc)
    for rel in sorted(want.keys() | got.keys()):
        if rel not in got:
            return f"{rel} was removed after C5"
        if rel not in want:
            return f"{rel} was added after C5"
        if want[rel] != got[rel]:
            return f"{rel} changed after C5"
    return None


def _count_tokens(code: str) -> dict[str, int]:
    counts = {}
    for token in C6_TOKENS:
        pattern = C6_PATTERNS.get(token) or re.compile(
            rf"(?<![\w']){re.escape(token)}(?![\w'])"
        )
        counts[token] = len(pattern.findall(code))
    return counts


def _scan_module(ctx: Ctx, name: str) -> dict[str, int]:
    names = name.split(".")
    names[-1] += ".lean"
    text = _read_bytes(ctx.run_dir / "sol", names).decode("utf-8", errors="replace")
    try:
        return _count_tokens(_blank_comments_and_strings(text))
    except SetupError as exc:
        raise SetupError(f"{name}: {exc}") from exc


def check_c6(ctx: Ctx) -> CheckResult:
    """C6: information only. Count the spec's tokens in the closure; never a fail."""
    started = time.monotonic()
    totals = dict.fromkeys(C6_TOKENS, 0)
    try:
        for name in sorted(ctx.closure):
            for token, number in _scan_module(ctx, name).items():
                totals[token] += number
    except (SetupError, OSError) as exc:
        return _finish(("C6", "source scan"), started, str(exc), {}, "error")
    return _finish(("C6", "source scan"), started, "", totals)


AXIOMS_FILE = "AuditAxioms.lean"
AXIOMS_TIMEOUT = 3600.0
LEANCHECKER_TIMEOUT = 4 * 3600.0
LEAN4LEAN_TIMEOUT = 3600.0
WORKER_MEMORY = 8 << 30
UNBOUNDED_JOBS = 1 << 30
ELAN_TOOLCHAINS = PurePosixPath("/home/audit/.elan/toolchains")
REPLAYING = re.compile(r"replaying (\S+)")
CHECKED = re.compile(r"checked ([0-9]+) declarations")
DUPSKIP = re.compile(r"dupskip: skipped identical duplicate (.+)")
DUPSKIP_PREFIX = "dupskip:"
DUPPROOF = re.compile(r"dupproof: checked second proof of (.+)")
DUPPROOF_PREFIX = "dupproof:"


def _read_only_step(
    label: str, timeout: float, env: tuple[tuple[str, str], ...]
) -> Step:
    return Step(label, (), timeout, env)


def _manifest_gate(ctx: Ctx) -> None:
    """Refuse to run a checker on a build that no longer re-hashes to `manifest.txt`."""
    reason = verify_manifest(ctx)
    if reason is not None:
        raise SetupError(f"sol/.lake/build differs from manifest.txt: {reason}")


def _leanchecker_path(ctx: Ctx) -> str:
    """`leanchecker` inside the audited toolchain, by the absolute path elan gives it."""
    name = audit_toolchain.elan_name(_toolchain(ctx.cfg))
    return str(ELAN_TOOLCHAINS / name / "bin" / "leanchecker")


def _solution_modules(cfg: AuditConfig) -> list[str]:
    modules = [c.solution_module for c in cfg.comparators]
    return [m for m in modules if m is not None]


def _axioms_source(ctx: Ctx) -> tuple[str, list[str]]:
    """The host-written `AuditAxioms.lean`: each solution module imported once, each
    pinned theorem printed once; and the theorem names."""
    cmps = ctx.cfg.comparators
    modules = _solution_modules(ctx.cfg)
    if len(modules) != len(cmps):
        raise SetupError("a comparator has no solution_module")
    names = list(dict.fromkeys(n for c in cmps for n in c.theorem_names))
    lines = [f"import {m}" for m in dict.fromkeys(modules)]
    lines += [f"#print axioms {n}" for n in names]
    return "\n".join(lines) + "\n", names


def _write_fresh(path: Path, text: str) -> None:
    """Write `path` as a new regular file; never through a link the audited tree planted."""
    path.unlink(missing_ok=True)
    with path.open("xb") as handle:
        handle.write(text.encode("utf-8"))


def _c7_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    _manifest_gate(ctx)
    source, names = _axioms_source(ctx)
    _write_fresh(ctx.run_dir / "sol" / AXIOMS_FILE, source)
    root = _sysroot(ctx)
    cmd = [f"{root}/bin/lean", AXIOMS_FILE]
    env = _direct_env(ctx, "sol", root)
    step = _read_only_step("c7axioms", _limit(ctx, AXIOMS_TIMEOUT), env)
    proc = _run_in_tree(ctx, cmd, step, evidence, "sol")
    _require_exit_zero(proc, f"lean {AXIOMS_FILE}")
    if proc.truncated_bytes:
        raise ToolError("c7axioms: output truncated, results cannot be judged")
    _judge_axioms(
        proc.out, tuple(names), "C7 axioms output", "the pinned theorem names"
    )
    counts["theorems"] = len(names)
    return "corroboration: in-band `#print axioms` (the out-of-band checks are C11 and C12)"


def check_c7(ctx: Ctx) -> CheckResult:
    """C7 (R12): `#print axioms` of every pinned theorem, as corroboration only."""
    return _run_check(ctx, ("C7", "axioms (corroboration)"), _c7_rules)


# `Kernel.Exception`'s texts for a limit of the checker, which judge nothing (R2).
KERNEL_LIMIT = re.compile(
    r"(?:.*: )?(\(kernel\) (?:deterministic timeout"
    r"|excessive memory consumption detected"
    r"|deep recursion detected"
    r"(?:, use `set_option maxRecDepth <num>` to increase the limit)?))"
)


def _last_error_line(proc: Proc) -> str:
    """The last non-empty stderr line of a failed run, else "". Audited names reach stderr
    and may hold newlines, so no other line is read for a reason to have no verdict."""
    lines = [line for line in proc.err.split("\n") if line.strip()]
    return lines[-1].rstrip() if proc.rc != 0 and lines else ""


def checker_limit(proc: Proc) -> str | None:
    """The limit a failed leanchecker or lean4lean run ended on, else None.

    Audited names reach stderr, may hold newlines and can end a message with a limit's
    text. So the whole message must have the checker's own shape, and name the kernel
    once: in the limit it ends with."""
    lines = [line.rstrip() for line in proc.err.split("\n") if line.strip()]
    if proc.rc == 0 or len(lines) < 2:
        return None
    if proc.err.count("(kernel) ") != 1:
        return None
    found = KERNEL_LIMIT.fullmatch(lines[-1])
    if found is None or not _has_checker_shape(lines, found[1]):
        return None
    return found[1]


def _has_checker_shape(lines: list[str], limit: str) -> bool:
    """Whether stderr `lines` are one checker's report of `limit`: leanchecker puts it
    alone on the last line, lean4lean after `at <name>: `."""
    if lines[0].startswith("uncaught exception: while replaying declaration '"):
        return lines[-1] == limit
    head = lines[0].startswith("lean4lean found a problem in ")
    return (
        head
        and lines[0].endswith(":")
        and lines[1].startswith("at ")
        and lines[-1].endswith(f": {limit}")
    )


def _judge_leanchecker(proc: Proc, step: Step, module: str) -> None:
    """C9's and C15's pass rule: exit 0 and the line `replaying <module> with --fresh`."""
    what = f"leanchecker --fresh {module}"
    limit = checker_limit(proc)
    if limit is not None:
        raise ToolError(f"{what}: {limit}")
    _require_exit_zero(proc, what)
    if proc.truncated_bytes:
        raise ToolError(f"{step.label}: output truncated, the line cannot be judged")
    wanted = f"replaying {module} with --fresh"
    if wanted not in proc.out.splitlines():
        raise SetupError(f"leanchecker printed no line `{wanted}`")


def _leanchecker_args(module: str) -> tuple[str, ...]:
    return ("-v", "--fresh", module)


def _lean4lean_args(module: str) -> tuple[str, ...]:
    return ("-v", module)


class Replay(NamedTuple):
    """How a check runs `leanchecker --fresh`: step label prefix, checker, its sysroot, sandbox."""

    label: str
    checker: str
    sysroot: str
    sandbox: Sandbox


def _replay_each(
    ctx: Ctx, counts: dict[str, int], evidence: Evidence, how: Replay
) -> None:
    """`leanchecker -v --fresh` once on each distinct solution module, in `/w/sol`;
    one run replays the module's whole closure."""
    modules = _solution_modules(ctx.cfg)
    if not modules or len(modules) != len(ctx.cfg.comparators):
        raise SetupError("a comparator has no solution_module")
    modules = list(dict.fromkeys(modules))  # first-named order
    for index, module in enumerate(modules):
        cmd = [how.checker, *_leanchecker_args(module)]
        env = _direct_env(ctx, "sol", how.sysroot)
        timeout = _limit(ctx, LEANCHECKER_TIMEOUT)
        step = _read_only_step(f"{how.label}{index}", timeout, env)
        proc = _run_step(cmd, "/w/sol", how.sandbox, step, evidence)
        _judge_leanchecker(proc, step, module)
    counts["modules"] = len(modules)


def _own_limit(ctx: Ctx, key: str, counts: dict[str, int], sandbox: Sandbox) -> Sandbox:
    """The sandbox held to `key`'s `needs_memory_gib` entry, when it has one."""
    gib = dict(ctx.cfg.needs_memory_gib).get(key)
    if gib is None:
        return sandbox
    counts["limit_gib"] = gib
    if not sandbox.scope:
        return sandbox
    return dataclasses.replace(sandbox, memory_max=gib << 30)


def _c9_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    _manifest_gate(ctx)
    checker, root = _leanchecker_path(ctx), _sysroot(ctx)
    sandbox = _own_limit(ctx, "C9", counts, _tree_sandbox(ctx, "sol", ()))
    how = Replay("c9leanchecker", checker, root, sandbox)
    _replay_each(ctx, counts, evidence, how)
    return "leanchecker --fresh replayed each solution module"


def check_c9(ctx: Ctx) -> CheckResult:
    """C9 (R13): `leanchecker -v --fresh` per distinct solution module."""
    return _run_check(ctx, ("C9", "leanchecker --fresh"), _c9_rules)


def _usable_cpus() -> int:
    """CPUs this process may run on (affinity), else the machine's count."""
    try:
        return len(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        return os.cpu_count() or 1


def _workers(ctx: Ctx) -> int:
    """C10's worker count, computed once per run so the timeout and C10 agree."""
    if ctx.workers is None:
        ctx.workers = worker_count(ctx.jobs, _usable_cpus(), _mem_available())
    return ctx.workers


def worker_count(jobs: int | None, cpus: int | None, mem_available: int) -> int:
    """R17: min(CPUs, MemAvailable / 8 GiB, jobs), at least 1."""
    if jobs is not None and jobs < 1:
        raise ValueError(f"jobs must be at least 1, not {jobs}")
    limit = jobs if jobs is not None else UNBOUNDED_JOBS
    return max(1, min(cpus or 1, mem_available // WORKER_MEMORY, limit))


class Invocation(NamedTuple):
    """One lean4lean run: the module, its result, or why it reached no judgment."""

    module: str
    proc: Proc | None
    unrun: str
    seconds: float = 0.0


def _module_limit(ctx: Ctx, module: str) -> float:
    """R8: the module's `time_limits` entry, else an hour, within C10's own time."""
    own = float(dict(ctx.cfg.time_limits).get(module, LEAN4LEAN_TIMEOUT))
    return min(own, _limit(ctx, own))


def _c10_run(
    ctx: Ctx, inside: PurePosixPath, sandbox: Sandbox, index: int, module: str
) -> Invocation:
    cmd = [str(inside), *_lean4lean_args(module)]
    started = time.monotonic()
    try:
        proc = run_sandboxed(
            cmd,
            cwd_inside="/w/sol",
            sandbox=sandbox,
            timeout=_module_limit(ctx, module),
            label=f"c10m{index}",
        )
    except (ProbeError, OSError) as exc:
        return Invocation(module, None, f"{module}: {exc}")
    why = _not_run_reason(proc) or checker_limit(proc)
    if why is None and proc.rc == 0 and proc.truncated_bytes:
        why = "output truncated, the last line cannot be judged"
    unrun = f"{module}: {why}" if why else ""
    return Invocation(module, proc, unrun, time.monotonic() - started)


class Judged(NamedTuple):
    """What one module's run says: a rule it violated, why it reached no judgment, and the
    lines it printed. A module passed when both `problem` and `unjudged` are empty."""

    problem: str = ""
    unjudged: str = ""
    replays: tuple[str, ...] = ()
    skips: frozenset[str] = frozenset()
    proofs: frozenset[str] = frozenset()  # `<module>: <name>`
    empty: bool = False  # a module for `expected_empty_modules`


def _lines(out: str) -> list[str]:
    """The checker's lines: only "\\n" ends one. An audited name may hold U+2028 or
    another character `splitlines` also cuts at."""
    return out.split("\n")


def _printed(module: str, out: str) -> Judged:
    """The `replaying` and duplicate lines of one run's stdout."""
    lines = _lines(out)
    return Judged(
        replays=tuple(m[1] for m in map(REPLAYING.fullmatch, lines) if m),
        skips=frozenset(m[1] for m in map(DUPSKIP.fullmatch, lines) if m),
        proofs=frozenset(
            f"{module}: {m[1]}" for m in map(DUPPROOF.fullmatch, lines) if m
        ),
    )


def _without_cut_lists(judged: Judged, proc: Proc) -> Judged:
    """A cut output's head and tail are joined without a marker, so a spliced line can
    look like a list entry: it gives none."""
    if not proc.truncated_bytes:
        return judged
    return judged._replace(skips=frozenset(), proofs=frozenset())


def _declared(out: str) -> int | None:
    """`n` of a last line `checked <n> declarations`; only that line counts."""
    last = [line for line in _lines(out) if line.strip()][-1:]
    found = CHECKED.fullmatch(last[0]) if last else None
    return int(found[1]) if found else None


def _malformed(line: str) -> bool:
    """Whether `line` begins like a duplicate line and does not have its form."""
    return any(
        line.startswith(prefix) and not form.fullmatch(line)
        for prefix, form in ((DUPSKIP_PREFIX, DUPSKIP), (DUPPROOF_PREFIX, DUPPROOF))
    )


def _run_problem(module: str, proc: Proc, replays: tuple[str, ...]) -> str:
    """The rule a finished run violated, else "": exit 0, a last `checked` line, no
    malformed duplicate line, and one `replaying` line, which names the module."""
    if proc.rc != 0:
        return f"{module}: exit {proc.rc}"
    if _declared(proc.out) is None:
        return f"{module}: last line is not `checked <n> declarations`"
    stray = [x for x in _lines(proc.out) if _malformed(x)]
    if stray:
        kind = stray[0].partition(":")[0]
        return f"{module}: malformed {kind} line {stray[0][:80]!r}"
    if replays != (module,):
        return f"{module}: replaying lines name {list(replays[:3])}, not only itself"
    return ""


def _judge_invocation(ctx: Ctx, module: str, proc: Proc) -> Judged:
    """Judge a run that reached the checker's own exit. `checked 0 declarations` needs a
    duplicate line, a module without commands, or `expected_empty_modules`."""
    judged = _without_cut_lists(_printed(module, proc.out), proc)
    problem = _run_problem(module, proc, judged.replays)
    if problem or _declared(proc.out) != 0 or judged.skips or judged.proofs:
        return judged._replace(problem=problem)
    if module in ctx.cfg.expected_empty_modules:
        why = "checked 0 declarations; whether it holds no constant was not checked"
        return judged._replace(unjudged=f"{module}: {why}", empty=True)
    header = ctx.closure.get(module)
    if header is None or header.has_commands:
        problem = f"{module}: checked 0 declarations but has commands"
        return judged._replace(problem=problem, empty=True)
    return judged


def _judge_run(ctx: Ctx, run_: Invocation) -> Judged:
    """Judge one run. A stopped run is not held to the rules; its complete lines still
    count as observed, so the line a kill cut short is dropped."""
    if not run_.unrun and run_.proc is not None:
        return _judge_invocation(ctx, run_.module, run_.proc)
    if run_.proc is None:
        return Judged(unjudged=run_.unrun)
    complete = run_.proc.out[: run_.proc.out.rfind("\n") + 1]
    printed = _without_cut_lists(_printed(run_.module, complete), run_.proc)
    return printed._replace(unjudged=run_.unrun)


C10_LISTS = ("dupskips", "dupproofs", "empty_modules")
RESULTS_VERSION = 3  # `results.json` with C10's record (R15) and `away`
# every key of `_c10_record`, and the type of each that is not a list of names
C10_MEASURES: dict[str, tuple[type, ...]] = {
    "limit_gib": (int,),
    "peak_rss_kb": (int, type(None)),
    "peak_module": (str, type(None)),
    "longest_seconds": (float, type(None)),
    "longest_module": (str, type(None)),
}
C10_KEYS = frozenset((*C10_MEASURES, "not_passed", "away", "own_limits", *C10_LISTS))
# each entry of `own_limits`, and the type of each of its values
OWN_LIMIT_TYPES: dict[str, tuple[type, ...]] = {
    "module": (str,),
    "limit_gib": (int,),
    "peak_rss_kb": (int, type(None)),
    "seconds": (float,),
}
C10_MEASURE_MAX = 1 << 32  # no run measures more: 4 TiB in KiB, or 136 years


def _list_record(observed: set[str], expected: tuple[str, ...]) -> dict[str, list[str]]:
    return {
        "observed": sorted(observed),
        "missing": sorted(set(expected) - observed),
        "extra": sorted(observed - set(expected)),
    }


def _own_limits(ctx: Ctx, ran: list[tuple[Invocation, Proc]]) -> list[dict[str, Any]]:
    """R15: the limit, peak memory and time of each module that ran alone."""
    needs = dict(ctx.cfg.needs_memory_gib)
    return [
        {
            "module": r.module,
            "limit_gib": needs[r.module],
            "peak_rss_kb": p.peak_rss_kb,
            "seconds": r.seconds,
        }
        for r, p in ran
        if r.module in needs
    ]


def _c10_record(
    ctx: Ctx, runs: list[Invocation], judged: list[Judged]
) -> dict[str, Any]:
    """R15's record. With no runs, no module passed and every listed entry is missing."""
    pairs = list(zip(runs, judged, strict=True))
    passed = {r.module for r, j in pairs if not (j.problem or j.unjudged)}
    ran = [(r, r.proc) for r in runs if r.proc is not None]
    peaks = [(p.peak_rss_kb, r.module) for r, p in ran if p.peak_rss_kb is not None]
    peak = max(peaks, default=(None, None))
    longest = max(((r.seconds, r.module) for r, _ in ran), default=(None, None))
    empties = {r.module for r, j in pairs if j.empty}
    return {
        "limit_gib": WORKER_MEMORY >> 30,
        "peak_rss_kb": peak[0],
        "peak_module": peak[1],
        "longest_seconds": longest[0],
        "longest_module": longest[1],
        "not_passed": sorted(set(ctx.closure) - passed),
        "away": sorted(planned_away(ctx) & set(ctx.closure)),
        "own_limits": _own_limits(ctx, ran),
        "dupskips": _list_record(
            {x for j in judged for x in j.skips}, ctx.cfg.expected_dupskips
        ),
        "dupproofs": _list_record(
            {x for j in judged for x in j.proofs}, ctx.cfg.expected_dupproofs
        ),
        "empty_modules": _list_record(empties, ctx.cfg.expected_empty_modules),
    }


def _c10_report(
    ctx: Ctx, runs: list[Invocation], judged: list[Judged], evidence: Evidence
) -> dict[str, Any]:
    """Keep the record for the result and write its lists to the log."""
    record = evidence.c10 = _c10_record(ctx, runs, judged)
    lines = [
        f"{key} {kind}: {entry}"
        for key in C10_LISTS
        for kind, entries in record[key].items()
        for entry in entries
    ]
    if lines:
        evidence.parts.append("\n".join(lines) + "\n")
    return record


def _missing_fails(
    closure: set[str], key: str, entry: str, completed: set[str]
) -> bool:
    """R12, R14: a missing entry fails when the module it names completed or is not in
    the closure. A dupskip names none, so every module must have completed."""
    if key == "dupskips":
        return completed >= closure
    module = entry.partition(": ")[0]
    return module not in closure or module in completed


def _list_problems(
    closure: set[str], record: dict[str, Any], completed: set[str]
) -> list[str]:
    problems = []
    for key in C10_LISTS:
        extra = record[key]["extra"]
        missing = [
            entry
            for entry in record[key]["missing"]
            if _missing_fails(closure, key, entry, completed)
        ]
        if extra or missing:
            problems.append(
                f"expected_{key}: extra {first_items(extra, 3)}, "
                f"missing {first_items(missing, 3)}"
            )
    return problems


def _judge_empty(module: str, proc: Proc) -> tuple[str, str]:
    """(rule violation, why no judgment) of one `empty` run; both "" when it accepts
    the module. Only the checker's two exact lines are judgments."""
    head = f"export-check: empty {module}: "
    refused = re.escape(head) + r"refused: [0-9]+ constants\n"
    if not proc.truncated_bytes:
        if proc.rc == 0 and proc.out == f"{head}0 constants\n" and not proc.err:
            return "", ""
        if proc.rc == 1 and re.fullmatch(refused, proc.out):
            return f"{module}: `empty` {proc.out[len(head) : -1]}", ""
    said = (proc.err or proc.out).strip()[-200:]
    return "", f"{module}: `empty` gave no judgment (exit {proc.rc}): {said}"


def _c10_listed_empty(
    ctx: Ctx, module: str, label: str, evidence: Evidence
) -> tuple[str, str]:
    """Ask the checker whether a listed module's compiled files hold a constant, in the
    solution tree with nothing writable."""
    env = _direct_env(ctx, "sol", _sysroot(ctx))
    step = Step(label, (), _limit(ctx, C19_RUN_TIMEOUT), env)
    sandbox = dataclasses.replace(_c10_sandbox(ctx), env=C19_ENV)
    cmd = c19_command("empty", module, (), C10_DIR)
    try:
        proc = _run_step(cmd, "/w/sol", sandbox, step, evidence)
    except (ProbeError, ToolError, MeasurementError, OSError) as exc:
        return "", f"{module}: {exc}"
    return _judge_empty(module, proc)


def _c10_empty_runs(
    ctx: Ctx,
    runs: list[Invocation],
    judged: list[Judged],
    first: int,
    evidence: Evidence,
) -> list[Judged]:
    """Settle each listed module that checked nothing (R14); no other module is asked.
    `first` numbers the scope of the first of `runs`."""
    settled = []
    for index, (run_, found) in enumerate(zip(runs, judged, strict=True), start=first):
        if found.empty and found.unjudged:
            label = f"c10empty{index}"
            violation, why = _c10_listed_empty(ctx, run_.module, label, evidence)
            found = found._replace(problem=violation, unjudged=why)
        settled.append(found)
    return settled


def _c10_judged(
    ctx: Ctx, runs: list[Invocation], first: int, evidence: Evidence
) -> list[Judged]:
    """Keep the evidence of `runs` and judge them; called once for each run."""
    for run_ in runs:
        if run_.proc is not None:
            evidence.add(run_.module, run_.proc)
    judged = [_judge_run(ctx, run_) for run_ in runs]
    return _c10_empty_runs(ctx, runs, judged, first, evidence)


def _c10_problems(ctx: Ctx, runs: list[Invocation], judged: list[Judged]) -> list[str]:
    """Every rule the runs so far violate. A module that has not run is missing nothing."""
    record = _c10_record(ctx, runs, judged)
    completed = {r.module for r in runs if not r.unrun}
    problems = [j.problem for j in judged if j.problem]
    return problems + _list_problems(set(ctx.closure), record, completed)


def _c10_judge(
    ctx: Ctx,
    runs: list[Invocation],
    judged: list[Judged],
    counts: dict[str, int],
    evidence: Evidence,
) -> str:
    """Rule violations fail; a module without a judgment is an error, unless one failed."""
    record = _c10_report(ctx, runs, judged, evidence)
    skips = record["dupskips"]["observed"]
    counts.update(
        modules=len(runs),
        replays=sum(
            len(j.replays) for r, j in zip(runs, judged, strict=True) if not r.unrun
        ),
        dupskips=len(skips),
    )
    problems = _c10_problems(ctx, runs, judged)
    if problems:
        raise SetupError(first_items(problems, 5, "; "))
    unjudged = [j.unjudged for j in judged if j.unjudged]
    if unjudged:
        raise ToolError(first_items(unjudged, 5, "; "))
    if record["away"]:  # after every failure and every missing judgment
        raise Away(f"not run here: {first_items(record['away'], 5)}")
    digest = hashlib.sha256("\n".join(skips).encode("utf-8")).hexdigest()
    return f"dupskip_sha256 {digest}"


def _c10_sandbox(ctx: Ctx) -> Sandbox:
    """One sandbox for every module of a run; with scopes, each module's is held to
    `WORKER_MEMORY`, whatever the machine has available."""
    sandbox = _tree_sandbox(ctx, "sol", ())
    if not sandbox.scope:
        return sandbox
    return dataclasses.replace(sandbox, memory_max=WORKER_MEMORY)


def _c10_runs(
    ctx: Ctx, inside: PurePosixPath, modules: list[str], workers: int
) -> list[Invocation]:
    """Run every module on a pool; on any escaping exception kill the live process groups."""
    env = _direct_env(ctx, "sol", _sysroot(ctx))
    sandbox = dataclasses.replace(_c10_sandbox(ctx), env=env)
    pool = ThreadPoolExecutor(max_workers=workers)
    try:
        runs = list(
            pool.map(
                lambda item: _c10_run(ctx, inside, sandbox, *item), enumerate(modules)
            )
        )
    except BaseException:
        pool.shutdown(wait=False, cancel_futures=True)
        _kill_groups()
        pool.shutdown(wait=True)
        raise
    pool.shutdown(wait=True)
    return runs


def _wait_off_the_clock(ctx: Ctx, gib: int) -> None:
    """`wait_for_memory`, whose time the running check's deadline does not count."""
    started = _now()
    try:
        wait_for_memory(gib)
    finally:
        if ctx.deadline is not None:
            ctx.deadline += _now() - started


def _c10_held(
    ctx: Ctx, inside: PurePosixPath, index: int, held: tuple[str, int]
) -> Invocation:
    """Wait for one `(module, GiB)`, then run it with that limit."""
    module, gib = held
    try:
        _wait_off_the_clock(ctx, gib)
    except ToolError as exc:
        return Invocation(module, None, f"{module}: {exc}")
    env = _direct_env(ctx, "sol", _sysroot(ctx))
    sandbox = dataclasses.replace(_c10_sandbox(ctx), env=env)
    if sandbox.scope:
        sandbox = dataclasses.replace(sandbox, memory_max=gib << 30)
    return _c10_run(ctx, inside, sandbox, index, module)


def _c10_alone(
    ctx: Ctx,
    inside: PurePosixPath,
    held: list[tuple[str, int]],
    done: tuple[list[Invocation], list[Judged]],
    evidence: Evidence,
) -> None:
    """Run each held module by itself, adding its run and judgment to `done`. After a
    violation none is started: a stop while one waits or runs would lose the `fail`."""
    runs, judged = done
    for module, gib in held:
        index = len(runs)
        if _c10_problems(ctx, runs, judged):
            why = f"{module}: not started, another module failed"
            run_ = Invocation(module, None, why)
        else:
            run_ = _c10_held(ctx, inside, index, (module, gib))
        runs.append(run_)
        judged += _c10_judged(ctx, [run_], index, evidence)


def _fresh_export_check(ctx: Ctx, evidence: Evidence, prefix: str) -> None:
    """Build the checker into a fresh `<prefix>/` (C10 and C19 each have their own). Audited
    code has run over the run directory by now, so a link or a regular file in the way is
    an error, and a directory there is removed."""
    build = ctx.run_dir / prefix
    if build.is_symlink():
        raise ToolError(f"{prefix}: a symbolic link is in the way of the checker")
    if build.exists():
        shutil.rmtree(build)  # does not follow a link inside it
    _build_export_check(ctx, evidence, prefix)


def _c10_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    try:
        return _c10_replay(ctx, counts, evidence)
    finally:
        if evidence.c10 is None:  # it stopped before any run was judged
            _c10_report(ctx, [], [], evidence)


def _c10_replay(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    _manifest_gate(ctx)
    modules = sorted(ctx.closure)
    if not modules:
        raise SetupError("the closure is empty")
    inside = _tool_inside(ctx, "lean4lean")
    if ctx.cfg.expected_empty_modules:  # before any module runs
        _fresh_export_check(ctx, evidence, C10_DIR)
    counts["workers"] = _workers(ctx)
    away, needs = planned_away(ctx), dict(ctx.cfg.needs_memory_gib)
    here = [m for m in modules if m not in away]
    pooled = [m for m in here if m not in needs]
    runs = _c10_runs(ctx, inside, pooled, counts["workers"])
    held = [(m, needs[m]) for m in here if m in needs]
    judged = _c10_judged(ctx, runs, 0, evidence)
    _c10_alone(ctx, inside, held, (runs, judged), evidence)
    return _c10_judge(ctx, runs, judged, counts, evidence)


def check_c10(ctx: Ctx) -> CheckResult:
    """C10 (R13, R17): patched lean4lean `-v` per closure module, with a worker pool."""
    return _run_check(ctx, ("C10", "lean4lean replay"), _c10_rules)


C11_WRITABLE = ("exports/solution",)
COMPARATOR_TOOLCHAIN = "leanprover--lean4---v4.36.0"
COMPARATOR_BIN = ELAN_TOOLCHAINS / COMPARATOR_TOOLCHAIN / "bin"
COMPARATOR_TIMEOUT = 6 * 3600.0
EXTERNAL_KERNELS = {
    "Lean paranoid": ("leanchecker-paranoid", "--silent", "--from-export"),
    "nanoda": ("nanoda_bin",),
    "con-leche": ("con-leche",),
    "con-ron": ("con-ron",),
}
KERNEL_ORDER = ("Lean paranoid", "con-leche", "con-ron", "nanoda", "Lean default")
COUNTED_KINDS = ("thm", "def", "inductive", "opaque", "axiom")  # `quot` is not counted
CON_COUNT = re.compile(
    r"(con-leche|con-ron): accepted (\d+) declarations \(--verified\)"
)
COMPARATOR_OK = "Your solution is okay!"
LAKE_CANNOT_RUN = 2


def _c11_export(
    ctx: Ctx, cmp: Comparator, index: int, scratch: tuple[dict[str, int], Evidence]
) -> str:
    """Export one solution, validate it, keep its stats for C12; return its attestation."""
    counts, evidence = scratch
    step = Step(f"c11export{index}", C11_WRITABLE, _limit(ctx, BUILD_TIMEOUT))
    job = ExportJob("solution", cmp.solution_module, "sol", step)
    path = _run_export(ctx, cmp, job, evidence)
    digest, stats = _read_export(ctx, cmp, path, counts)
    extra = sorted(stats.axioms - PERMITTED_AXIOMS)
    if extra:
        raise SetupError(f"{cmp.name}: the export declares axiom {', '.join(extra)}")
    verdict = attest(digest, cmp.reference_solution_export_sha256)
    if verdict == "mismatch":
        raise SetupError(f"reference hash differs: {cmp.name}: mismatch")
    ctx.solution_stats[cmp.name] = stats
    return verdict


def _c11_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    _manifest_gate(ctx)
    verdicts = [
        _c11_export(ctx, cmp, index, (counts, evidence))
        for index, cmp in enumerate(ctx.cfg.comparators)
    ]
    return _attestation_notes(ctx.cfg.comparators, verdicts)


def check_c11(ctx: Ctx) -> CheckResult:
    """C11 (R11, R17): export each solution module, one at a time, and judge the export."""
    return _run_check(ctx, ("C11", "solution export"), _c11_rules)


# ---- C19: the exports against the .olean files (spec 2026-12-23) ----

EXPORT_CHECK_REL = "scripts/ExportCheck.lean"
C19_DIR = "c19"  # under the run directory: the source copy and the built checker
C10_DIR = "c10"  # C10's own: neither check trusts what the other left in the run
C19_BINARY = "export-check"
C19_ENV = (("LEAN_ABORT_ON_PANIC", "1"),)
C19_COMPILE_TIMEOUT = 600.0
C19_RUN_TIMEOUT = 3600.0


def _inductive_size(record: dict[str, Any], number: int) -> int:
    """The constants of one `inductive` record: its types, constructors and recursors."""
    try:
        parts = [record["inductive"][key] for key in ("types", "ctors", "recs")]
    except (KeyError, TypeError) as exc:
        raise SetupError(f"export: line {number} is malformed: {exc!r}") from exc
    if not all(isinstance(part, list) for part in parts):
        raise SetupError(f"export: line {number} is malformed: not a list")
    return sum(len(part) for part in parts)


def export_constant_count(path: Path) -> int:
    """The constants an export records (R10), counted here and not by the checker."""
    total = 0
    for number, kind, line in _export_lines(path):
        if kind == "inductive":
            total += _inductive_size(_load_record(line, number), number)
        elif kind in EXPORT_KINDS:
            total += 1
    return total


def c19_command(
    mode: str, module: str, args: Sequence[str], directory: str = C19_DIR
) -> list[str]:
    """One checker run."""
    return [f"/w/{directory}/{C19_BINARY}", mode, module, *args]


class C19Run(NamedTuple):
    """One checker run: `kind` names it in the counts, `export` is run-relative."""

    cmp: str
    kind: str
    mode: str
    module: str
    tree: str
    export: str
    args: tuple[str, ...]


def _c19_runs(ctx: Ctx) -> list[C19Run]:
    """Three runs per comparator: each export against its own tree, then the challenge's
    statements against the solution's."""
    runs = []
    for cmp in ctx.cfg.comparators:
        if cmp.challenge_module is None or cmp.solution_module is None:
            raise ToolError(f"{cmp.name}: no module to check")
        challenge = f"exports/challenge/{cmp.name}.ndjson"
        solution = f"exports/solution/{cmp.name}.ndjson"
        targets = _target_names(ctx, cmp)
        pinned = ",".join(cmp.theorem_names)
        for kind, mode, module, tree, export, args in (
            ("challenge", "faithful", cmp.challenge_module, "pristine", challenge, ()),
            ("solution", "faithful", cmp.solution_module, "sol", solution, ()),
            (
                "statements",
                "statements",
                cmp.solution_module,
                "sol",
                challenge,
                (pinned,),
            ),
        ):
            words = (f"/w/{export}", *args, *targets)
            runs.append(C19Run(cmp.name, kind, mode, module, tree, export, words))
    return runs


def _c19_hashes(ctx: Ctx, runs: list[C19Run]) -> None:
    """Every export a run reads still hashes to its `exports.sha256` line, so C19 judges
    the bytes C12 and C17 consume."""
    recorded = _recorded_hashes(ctx)
    for rel in dict.fromkeys(run.export for run in runs):
        changed = f"{rel}: does not match exports.sha256"
        _require_export(ctx, rel, recorded, changed=changed)


def _build_export_check(ctx: Ctx, evidence: Evidence, prefix: str) -> None:
    """Build the checker into the run directory's `prefix` with the audited release
    toolchain, seeing neither audited tree and no LEAN_PATH, so no audited build can
    shadow `import Lean`."""
    if ctx.export_check_bytes is None:
        raise ToolError(f"{EXPORT_CHECK_REL}: not frozen at attestation")
    try:
        source = ctx.export_check_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ToolError(f"{EXPORT_CHECK_REL} is not UTF-8") from exc
    build = ctx.run_dir / prefix
    build.mkdir(exist_ok=True)
    _write_fresh(build / "ExportCheck.lean", source)
    tools = ELAN_TOOLCHAINS / audit_toolchain.elan_name(_toolchain(ctx.cfg)) / "bin"
    commands = (
        (f"{prefix}lean", ["lean", "-c", "ExportCheck.c", "ExportCheck.lean"]),
        (
            f"{prefix}leanc",
            ["leanc", "-O3", "-rdynamic", "-o", C19_BINARY, "ExportCheck.c"],
        ),
    )
    sandbox = dataclasses.replace(
        _tree_sandbox(ctx, "pristine", (prefix,)), overlay_tree=None, bind_run=False
    )
    for label, (program, *args) in commands:
        step = Step(label, (prefix,), _limit(ctx, C19_COMPILE_TIMEOUT))
        cmd = [str(tools / program), *args]
        proc = _run_step(cmd, f"/w/{prefix}", sandbox, step, evidence)
        # `lean` prints warnings, a `sorry` warning included, on stdout with exit 0
        if proc.rc != 0 or proc.out or proc.err or proc.truncated_bytes:
            raise ToolError(
                f"{label}: the checker did not compile cleanly (exit {proc.rc}): "
                f"{(proc.err or proc.out).strip()[-300:]}"
            )


class C19Judgment(NamedTuple):
    """What one run showed: a refusal, a reason there is no judgment, or neither."""

    refusal: str = ""
    error: str = ""
    counts: tuple[int, int] | None = None


def c19_judge(proc: Proc, mode: str, module: str, expected: int | None) -> C19Judgment:
    """R10 for a run that ran to an exit. `expected` is this tool's own count of the
    export's constants, None when it could not count them."""
    prefix = re.escape(f"export-check: {mode} {module}: ")
    if proc.truncated_bytes:
        return C19Judgment(error="the output was truncated")
    if proc.err:
        return C19Judgment(error=f"printed on stderr: {proc.err.strip()[-300:]}")
    if proc.rc == 1:
        if re.fullmatch(prefix + r"refused: [^\n]+\n", proc.out):
            # it can hold a name the audited repo chose; the log keeps the whole line
            return C19Judgment(refusal=proc.out.strip()[:300])
        return C19Judgment(error="exit 1 without the refusal line")
    if proc.rc != 0:
        return C19Judgment(error=f"exit {proc.rc}")
    # bounded: int() raises ValueError past 4,300 digits
    count = r"([0-9]{1,18})"
    line = re.fullmatch(prefix + f"{count} constants, {count} unreached\n", proc.out)
    if line is None:
        return C19Judgment(error="exit 0 without its one success line")
    counts = (int(line[1]), int(line[2]))
    return C19Judgment(error=_c19_count_problem(counts, mode, expected), counts=counts)


def _c19_count_problem(counts: tuple[int, int], mode: str, expected: int | None) -> str:
    n, u = counts
    unreached = 1 if mode == "statements" else 0  # `sorryAx`, under a pinned `sorry`
    if n == 0:
        return "compared 0 constants"
    if u != unreached:
        return f"{u} unreached, expected {unreached}"
    if expected is None:
        return "this tool could not count the export"
    if n + u != expected:
        return f"{n} compared and {u} unreached, but this tool counts {expected}"
    return ""


def _c19_count(ctx: Ctx, rel: str) -> tuple[int | None, str]:
    """(count, "") or (None, why): a count this tool cannot make is no judgment."""
    try:
        return export_constant_count(ctx.run_dir / rel), ""
    except (OSError, SetupError) as exc:
        return None, f"{rel}: {exc}"


def _c19_one(
    ctx: Ctx, run: C19Run, label: str, expected: int | None, evidence: Evidence
) -> C19Judgment:
    """Run and judge one; a step that did not run to an exit does not stop the rest."""
    env = _direct_env(ctx, run.tree, _sysroot(ctx))
    step = Step(label, (), _limit(ctx, C19_RUN_TIMEOUT), env)
    sandbox = dataclasses.replace(_tree_sandbox(ctx, run.tree, ()), env=C19_ENV)
    cmd = c19_command(run.mode, run.module, run.args)
    try:
        proc = _run_step(cmd, f"/w/{run.tree}", sandbox, step, evidence)
    except (ToolError, MeasurementError, OSError) as exc:
        return C19Judgment(error=str(exc))
    return c19_judge(proc, run.mode, run.module, expected)


def _c19_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    runs = _c19_runs(ctx)
    _manifest_gate(ctx)
    _c19_hashes(ctx, runs)
    _fresh_export_check(ctx, evidence, C19_DIR)
    expected = {
        rel: _c19_count(ctx, rel) for rel in dict.fromkeys(r.export for r in runs)
    }
    refusals: list[str] = []
    errors = [why for _, why in expected.values() if why]
    for index, run in enumerate(runs):
        found = _c19_one(ctx, run, f"c19run{index}", expected[run.export][0], evidence)
        name = f"{run.cmp} {run.kind} ({run.mode})"
        if found.refusal:
            refusals.append(f"{name}: {found.refusal}")
        if found.error:
            errors.append(f"{name}: {found.error}")
        if found.counts is not None:
            n, u = found.counts
            counts[f"{run.cmp}_{run.kind}_n"] = n
            counts[f"{run.cmp}_{run.kind}_u"] = u
    if refusals:
        raise SetupError("; ".join(refusals + errors))
    if errors:
        raise ToolError("; ".join(errors))
    return "every export equals the .olean files it was taken from"


def check_c19(ctx: Ctx) -> CheckResult:
    """C19 (R8 to R11): an independent reader ties each export to the .olean files."""
    return _run_check(ctx, ("C19", "export faithfulness"), _c19_rules)


# ---- C15 and C16: the source-built leanchecker and exporter (R11, R12, R13) ----


def _source_root(ctx: Ctx, toolchain: str) -> str:
    """Where the attested source tree of `toolchain` is bound inside the sandbox."""
    if toolchain not in ctx.source_roots:
        raise SetupError(f"source toolchain {toolchain} is not attested")
    return f"/src-tc/{audit_toolchain.elan_name(toolchain)}"


def _attested_tree(ctx: Ctx, toolchain: str) -> str:
    """The source root of `toolchain` after a successful attestation; a reason is a ToolError."""
    reason = attest_sources(ctx)
    if reason is not None:
        raise ToolError(reason)
    return _source_root(ctx, toolchain)


def _role_binary(ctx: Ctx, toolchain: str, rel: str) -> str:
    """The sandbox path of tree-relative `rel`, only when a role the tree plays names it (R15).

    The tree plays the audited role when it is the audited toolchain and the comparator role
    when it is the comparator's source toolchain; a binary no role names is not attested.
    """
    audited = _toolchain(ctx.cfg)
    allowed: tuple[str, ...] = ()
    if toolchain == audited:
        allowed += audited_role_binaries(toolchain)
    if toolchain == COMPARATOR_SOURCE:
        allowed += COMPARATOR_ROLE_BINARIES
    if rel not in allowed:
        raise ToolError(
            f"source toolchain {toolchain}: {rel} is not a binary of a role "
            f"the tree plays in this audit"
        )
    return f"{_attested_tree(ctx, toolchain)}/{rel}"


def _attested_root(ctx: Ctx) -> str:
    """The audited toolchain's source root after a successful attestation; a reason is a
    ToolError. The C15 and C16 binaries are this tree's."""
    return _attested_tree(ctx, _toolchain(ctx.cfg))


def _c15_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    audited = _toolchain(ctx.cfg)
    checker = _role_binary(ctx, audited, "bin/leanchecker")
    _manifest_gate(ctx)
    root = _sysroot(ctx, source=True)
    sandbox = _own_limit(ctx, "C15", counts, source_sandbox(ctx, (), "sol"))
    how = Replay("c15leanchecker", checker, root, sandbox)
    _replay_each(ctx, counts, evidence, how)
    return "source-built leanchecker --fresh replayed each solution module"


def check_c15(ctx: Ctx) -> CheckResult:
    """C15 (R12): the source-built `leanchecker -v --fresh` per solution module."""
    return _run_check(ctx, ("C15", "source leanchecker --fresh"), _c15_rules)


def _compare_export(
    cmp: Comparator, kind: str, source: Path | None, recorded: dict[str, str]
) -> str:
    """ "" when the source export hashes to the digest C3 or C11 recorded for the release
    export, else the reason."""
    name = f"exports/{kind}/{cmp.name}.ndjson"
    if name not in recorded:
        raise ToolError(f"{name}: exports.sha256 holds no digest of the release export")
    if source is None:
        return f"{name}: source-built export missing"
    src_sha = file_sha256(source)
    if src_sha == recorded[name]:
        return ""
    return (
        f"{name}: source-built export differs from release export "
        f"({src_sha} vs {recorded[name]})"
    )


def _c16_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    _attested_root(ctx)
    _manifest_gate(ctx)
    recorded = _recorded_hashes(ctx)
    cmps = ctx.cfg.comparators
    for kind in ("challenge", "solution"):
        (ctx.run_dir / "exports" / "source" / kind).mkdir(parents=True, exist_ok=True)
    problems: list[str] = []
    for index, cmp in enumerate(cmps):
        for kind, module, tree in (
            ("challenge", cmp.challenge_module, "pristine"),
            ("solution", cmp.solution_module, "sol"),
        ):
            writable = (f"exports/source/{kind}",)
            step = Step(f"c16{kind}{index}", writable, _limit(ctx, BUILD_TIMEOUT))
            job = ExportJob(kind, module, tree, step, source=True)
            path = _export_file(ctx, cmp, job, evidence)
            problem = _compare_export(cmp, kind, path, recorded)
            if problem:
                problems.append(problem)
    counts["exports"] = 2 * len(cmps)
    if problems:
        raise SetupError("; ".join(problems))
    return "source-built exports are byte-identical to the release exports"


def check_c16(ctx: Ctx) -> CheckResult:
    """C16 (R13): re-export with the source exporter and compare with C3's and C11's."""
    return _run_check(ctx, ("C16", "source export comparison"), _c16_rules)


def comparator_config(
    pristine: Path, cmp: Comparator, bin_dir: PurePosixPath
) -> dict[str, Any]:
    """The pinned config bytes C1 hashed, plus the four external kernels by absolute path."""
    doc = _config_object(
        _pinned_bytes(pristine, cmp.config, "config", cmp.config_sha256)
    )
    if "external_kernels" in doc:
        raise SetupError(f"{cmp.name}: {cmp.config} has external_kernels")
    doc["external_kernels"] = {
        kernel: [str(bin_dir / program), *args]
        for kernel, (program, *args) in EXTERNAL_KERNELS.items()
    }
    return doc


def _recorded_hashes(ctx: Ctx) -> dict[str, str]:
    """`exports.sha256` as `{relative path: sha256}`; a repeated path is refused."""
    recorded: dict[str, str] = {}
    text = (ctx.run_dir / "exports.sha256").read_text(encoding="utf-8")
    for line in text.splitlines():
        digest, _, rel = line.partition("  ")
        if not rel or rel in recorded:
            raise SetupError(f"exports.sha256: line {line!r} is malformed or repeated")
        recorded[rel] = digest
    return recorded


def _require_export(
    ctx: Ctx,
    rel: str,
    recorded: dict[str, str],
    *,
    changed: str,
    who: str = "",
) -> None:
    """The export `rel` has a recorded line, is a regular file and hashes to it."""
    path = ctx.run_dir / rel
    if rel not in recorded:
        raise SetupError(f"{who}{rel} has no line in exports.sha256")
    if path.is_symlink() or not path.is_file():
        raise SetupError(f"{who}{rel} is not a regular file")
    if file_sha256(path) != recorded[rel]:
        raise SetupError(changed)


def _challenge_unchanged(ctx: Ctx) -> None:
    """Every challenge export still hashes to the value C3 recorded (R15)."""
    recorded = _recorded_hashes(ctx)
    for cmp in ctx.cfg.comparators:
        rel = f"exports/challenge/{cmp.name}.ndjson"
        _require_export(
            ctx,
            rel,
            recorded,
            who=f"{cmp.name}: ",
            changed=f"{cmp.name}: the challenge export changed after C3",
        )


def _expected_count(ctx: Ctx, cmp: Comparator) -> int:
    """The declarations C11's export holds that the con kernels must each accept."""
    stats = ctx.solution_stats.get(cmp.name)
    if stats is None:
        raise SetupError(f"{cmp.name}: no solution export stats, C11 has not passed")
    return sum(stats.counts[kind] for kind in COUNTED_KINDS)


def _comparator_sandbox(ctx: Ctx) -> Sandbox:
    """No writable bind and no GLIBC_TUNABLES: Lake starts each kernel with 4 threads."""
    return Sandbox(
        run_dir=ctx.run_dir,
        tools_dir=ctx.cache_root / "audit-tools",
        elan_dir=ctx.elan_dir or Path.home() / ".elan",
        tunables=False,
        scope=ctx.scope,
    )


def _comparator_cmd(
    name: str, bin_dir: PurePosixPath = COMPARATOR_BIN, subdir: str = "cmp"
) -> list[str]:
    exports = "/w/exports"
    return [
        str(bin_dir / "lake"),
        "comparator",
        f"--config=/w/{subdir}/{name}.json",
        f"--challenge-from-export={exports}/challenge/{name}.ndjson",
        f"--solution-from-export={exports}/solution/{name}.ndjson",
        "--inadvisably-no-sandbox",
    ]


def _con_counts(lines: list[str]) -> dict[str, list[int]]:
    found: dict[str, list[int]] = {"con-leche": [], "con-ron": []}
    for line in lines:
        match = CON_COUNT.fullmatch(line)
        if match:
            found[match[1]].append(int(match[2]))
    return found


def _count_problems(lines: list[str], expected: int) -> list[str]:
    problems: list[str] = []
    found = _con_counts(lines)
    for kernel, numbers in found.items():
        if len(numbers) != 1:
            problems.append(f"{kernel}: {len(numbers)} accepted-count lines")
    if problems:
        return problems
    leche, ron = found["con-leche"][0], found["con-ron"][0]
    if leche != ron:
        problems.append(f"con-leche {leche} and con-ron {ron} accepted counts differ")
    elif leche != expected:
        problems.append(f"the kernels accepted {leche}, the C11 export has {expected}")
    return problems


def _kernel_verdict(kernel: str, lines: list[str]) -> str:
    """Lake's own words for one kernel: accepts, rejected, error or missing."""
    if f"{kernel} kernel accepts the solution" in lines:
        return "accepts"
    if f"{kernel} kernel rejected the solution" in lines:
        return "rejected"
    if f"Error while interacting with {kernel} kernel" in lines:
        return "error"
    return "missing"


# Exit statuses by which a kernel says it judged nothing: declined, or usage, malformed
# input or internal error. Above 128 is a signal, whatever the kernel.
NO_VERDICT_EXITS = {"con-leche": (2, 3), "con-ron": (2, 3)}
_ANY_KERNEL = "|".join(map(re.escape, KERNEL_ORDER))
# Lake's last error line, when it names an exit status. An interaction error's exception
# text may span lines, so that one is read from the kernel's own stdout line.
COMPARATOR_END = re.compile(
    rf"error: (?P<who>Child|{_ANY_KERNEL}) exited with (?P<status>[0-9]+)"
)


def _unjudged_end(proc: Proc) -> tuple[str | None, str] | None:
    """(kernel or None, cause) when comparator's last error line means no verdict.

    It prints "rejected" for any non-zero exit of a kernel, a segfault included."""
    end = COMPARATOR_END.fullmatch(_last_error_line(proc))
    if end is None:
        return None
    who, status = end["who"], int(end["status"])
    kernel = None if who == "Child" else who
    if status > 128:
        name = kernel or "a child of lake comparator"
        return kernel, f"{name} crashed (exit {status})"
    if status in NO_VERDICT_EXITS.get(who, ()):
        return kernel, f"{who} gave no verdict (exit {status})"
    return None


def _record_kernels(
    cmp: Comparator, proc: Proc, lines: list[str], evidence: Evidence
) -> list[str]:
    """Append one entry per kernel; return the verdicts in kernel order."""
    end = _unjudged_end(proc)
    verdicts = [
        "error" if end and end[0] == kernel else _kernel_verdict(kernel, lines)
        for kernel in KERNEL_ORDER
    ]
    for kernel, verdict in zip(KERNEL_ORDER, verdicts, strict=True):
        evidence.kernels.append(
            {"comparator": cmp.name, "name": kernel, "verdict": verdict}
        )
    return verdicts


def _judge_comparator(
    cmp: Comparator, lines: list[str], verdicts: list[str], expected: int
) -> None:
    """The five kernel lines, the final line and the counts of an exit-0 run."""
    problems = [
        f"no `{kernel} kernel accepts the solution` line ({verdict})"
        for kernel, verdict in zip(KERNEL_ORDER, verdicts, strict=True)
        if verdict != "accepts"
    ]
    if COMPARATOR_OK not in lines:
        problems.append(f"no `{COMPARATOR_OK}` line")
    problems += _count_problems(lines, expected)
    if problems:
        raise SetupError(f"{cmp.name}: " + "; ".join(problems))


# Lake passes these two --silent, so a rejection and a limit of their own look alike.
SILENT_ENDS = tuple(
    f"error: {k} exited with 1" for k in ("Lean default", "Lean paranoid")
)


def _require_comparator_zero(cmp: Comparator, proc: Proc) -> None:
    """Exit 0, else a SetupError that says when a silent kernel ended the run."""
    line = _last_error_line(proc)
    if line in SILENT_ENDS:
        raise SetupError(
            f"{cmp.name}: lake comparator: exited {proc.rc}: {line}; lake comparator "
            "runs this kernel silently, so a limit of its own would look the same"
        )
    _require_build_zero(proc, f"{cmp.name}: lake comparator")


def _refuse_unjudged(cmp: Comparator, proc: Proc, verdicts: list[str]) -> None:
    """Exit 2, an unjudged end or an interaction error reached no judgment (R2, R18).

    Each beside a "rejected" line is not a fail: comparator shows one exit code only.
    A kernel's exit status on the last error line decides before an interaction error."""
    tail = proc.err.strip()[-300:]
    if proc.rc == LAKE_CANNOT_RUN:
        raise ToolError(f"{cmp.name}: lake comparator cannot run (exit 2): {tail}")
    said = dict(zip(KERNEL_ORDER, verdicts, strict=True))
    end = _unjudged_end(proc)
    if end is None:
        broken = [kernel for kernel, verdict in said.items() if verdict == "error"]
        if not broken or ("rejected" in verdicts and _names_kernel_exit(proc)):
            return
        end = None, f"error interacting with {', '.join(broken)}"
    else:
        broken = []
    kernel, reason = end
    others = [
        k for k, v in said.items() if v != "accepts" and k not in (kernel, *broken)
    ]
    reason = f"{cmp.name}: {reason}"
    if others:
        reason += (
            f"; also not accepted by {', '.join(others)}, "
            "whose exit codes lake comparator does not show"
        )
    raise ToolError(reason)


def _names_kernel_exit(proc: Proc) -> bool:
    """Whether comparator's last error line names a kernel's exit status."""
    end = COMPARATOR_END.fullmatch(_last_error_line(proc))
    return end is not None and end["who"] != "Child"


@dataclass(frozen=True)
class ComparatorRun:
    """Where one `lake comparator` pass runs: C12 on the release toolchain, C17 on source."""

    label: str  # step label prefix
    subdir: str  # the run directory holding the generated configs
    bin_dir: PurePosixPath  # the lake and the kernels' directory, by absolute path
    sandbox: Sandbox


def _comparator_one(
    ctx: Ctx,
    run: ComparatorRun,
    cmp: Comparator,
    index: int,
    scratch: tuple[dict[str, int], Evidence],
) -> None:
    counts, evidence = scratch
    expected = _expected_count(ctx, cmp)
    step = Step(f"{run.label}{index}", (), _limit(ctx, COMPARATOR_TIMEOUT))
    cmd = _comparator_cmd(cmp.name, run.bin_dir, run.subdir)
    proc = _run_step(cmd, f"/w/{run.subdir}", run.sandbox, step, evidence)
    # Lake and the kernels print their verdicts and counts on stdout; stderr holds
    # exception texts, which can quote audited names
    lines = [line.rstrip() for line in proc.out.splitlines()]
    verdicts = _record_kernels(cmp, proc, lines, evidence)
    _refuse_unjudged(cmp, proc, verdicts)
    _require_comparator_zero(cmp, proc)
    if proc.truncated_bytes:
        raise ToolError(f"{step.label}: output truncated, the lines cannot be judged")
    _judge_comparator(cmp, lines, verdicts, expected)
    counts[f"{cmp.name}.accepted"] = expected


def _write_configs(
    ctx: Ctx, bin_dir: PurePosixPath = COMPARATOR_BIN, subdir: str = "cmp"
) -> None:
    """Generate every comparator's config before any comparator runs."""
    _mount_points(ctx.run_dir, (subdir,))
    for cmp in ctx.cfg.comparators:
        doc = comparator_config(ctx.run_dir / "pristine", cmp, bin_dir)
        text = json.dumps(doc, indent=1) + "\n"
        _write_fresh(ctx.run_dir / subdir / f"{cmp.name}.json", text)


def _run_comparators(
    ctx: Ctx, run: ComparatorRun, scratch: tuple[dict[str, int], Evidence]
) -> None:
    """C12 and C17: the challenge is unchanged, then one `lake comparator` per comparator."""
    for cmp in ctx.cfg.comparators:
        _expected_count(ctx, cmp)
    _challenge_unchanged(ctx)
    _write_configs(ctx, run.bin_dir, run.subdir)
    for index, cmp in enumerate(ctx.cfg.comparators):
        _comparator_one(ctx, run, cmp, index, scratch)


def _c12_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    run = ComparatorRun("c12cmp", "cmp", COMPARATOR_BIN, _comparator_sandbox(ctx))
    _run_comparators(ctx, run, (counts, evidence))
    return "five kernels accept each solution; counts match the C11 export"


def check_c12(ctx: Ctx) -> CheckResult:
    """C12 (R15, R17): `lake comparator` per comparator on the two exports, one at a time."""
    return _run_check(ctx, ("C12", "lake comparator"), _c12_rules)


def _c17_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    # the comparator's toolchain, not the audited one: only the attestation gates C17
    lake = _role_binary(ctx, COMPARATOR_SOURCE, "bin/lake")
    for program, *_ in EXTERNAL_KERNELS.values():
        _role_binary(ctx, COMPARATOR_SOURCE, f"bin/{program}")
    run = ComparatorRun(
        "c17cmp",
        CMP_SOURCE,
        PurePosixPath(lake).parent,
        source_sandbox(ctx, (), None, tunables=False),
    )
    _run_comparators(ctx, run, (counts, evidence))
    return "five source-built kernels accept each solution; counts match the C11 export"


def check_c17(ctx: Ctx) -> CheckResult:
    """C17 (R11, R15): C12's `lake comparator` with the v4.36.0 source tree's lake and kernels."""
    return _run_check(ctx, ("C17", "source lake comparator"), _c17_rules)


# --- C13, the check sequence, verdicts and results.json (R1, R9, R17, R18, R25) ------


def _c13_listing(ctx: Ctx) -> None:
    if build_listing(ctx.run_dir / "pristine") != ctx.pristine_listing:
        raise SetupError("the pristine package build listing changed since C2")


def _expected_exports(ctx: Ctx) -> list[str]:
    return [
        f"exports/{kind}/{cmp.name}.ndjson"
        for cmp in ctx.cfg.comparators
        for kind in ("challenge", "solution")
    ]


def _c13_exports(ctx: Ctx) -> None:
    """`exports.sha256` has one challenge and one solution line per comparator, all intact."""
    try:
        recorded = _recorded_hashes(ctx)
    except FileNotFoundError as exc:
        raise SetupError("exports.sha256 is missing") from exc
    expected = _expected_exports(ctx)
    if sorted(recorded) != sorted(expected):
        raise SetupError(
            f"exports.sha256 has {len(recorded)} lines, expected {len(expected)}: "
            "one challenge and one solution per comparator"
        )
    for rel in expected:
        changed = f"{rel} changed after its hash was recorded"
        _require_export(ctx, rel, recorded, changed=changed)


def _c13_manifest(ctx: Ctx) -> None:
    """`sol/.lake/build` re-hashes to `manifest.txt`, which lists one `.olean` per module."""
    reason = verify_manifest(ctx)
    if reason is not None:
        raise SetupError(f"sol/.lake/build differs from manifest.txt: {reason}")
    differ = "manifest.txt .olean entries differ from the closure"
    reason = _build_problem(list(_manifest_hashes(ctx)), ctx.closure, differ)
    if reason is not None:
        raise SetupError(reason)


def _c13_rules(ctx: Ctx, counts: dict[str, int], evidence: Evidence) -> str:
    _c13_listing(ctx)
    _c13_exports(ctx)
    _c13_manifest(ctx)
    counts["exports"] = len(_expected_exports(ctx))
    counts["modules"] = len(ctx.closure)
    return "pristine listing, exports and manifest unchanged since they were recorded"


def check_c13(ctx: Ctx) -> CheckResult:
    """C13 (R9): nothing the audit relied on changed while the later checks ran."""
    return _run_check(ctx, ("C13", "end-of-run integrity"), _c13_rules)


CHECKS = (
    "S0",
    "C1",
    "C14",
    "C2",
    "C18",
    "C3",
    "C4",
    "C5",
    "C6",
    "C7",
    "C9",
    "C10",
    "C11",
    "C19",
    "C12",
    "C15",
    "C16",
    "C17",
    "C13",
)
# No step of these reads the check's deadline, so a `time_limits` entry would do
# nothing. A test derives this set from the check functions.
UNTIMED_CHECKS = ("S0", "C1", "C14", "C2", "C18", "C6", "C13")
ALWAYS_FIRST = ("S0", "C1", "C14", "C2", "C18", "C3", "C4")
PREREQUISITES = {
    "C14": ("C1",),
    "C7": ("C5",),
    "C9": ("C5",),
    "C10": ("C5",),
    "C11": ("C5",),
    "C19": ("C3", "C11"),
    "C12": ("C3", "C11"),
    "C15": ("C5",),
    "C16": ("C3", "C11"),
    "C17": ("C3", "C11", "C16"),
    "C13": ("C3", "C5", "C11"),
}
SOURCE_CHECKS = ("C15", "C16", "C17")
STOP_ON_NOT_PASS = ("S0", "C1", "C2", "C18")
EXIT_CODES = {"pass": 0, "fail": 1, "partial": 1, "error": 3, "away": 4}
SIX_HOURS = 6 * 3600.0
MIN_TIMEOUT = 60.0
SCRIPT_REL = "scripts/audit_external.py"
SOURCES_REL = "scripts/audit_sources.py"
TOOLCHAIN_REL = "scripts/audit_toolchain.py"
MATHLIB_REL = "scripts/audit_mathlib.py"
JOBS_REL = "scripts/audit_jobs.py"


def plan_checks(requested: set[str] | None) -> list[str]:
    """The checks to run, in order: S0, C1, C14, C2, C18, C3 and C4 always, then what each requested one needs."""
    if requested is None:
        return list(CHECKS)
    unknown = sorted(requested - set(CHECKS))
    if unknown:
        raise ValueError(f"unknown check ids: {', '.join(unknown)}")
    wanted = set(ALWAYS_FIRST) | requested
    pending = list(wanted)
    while pending:
        for need in PREREQUISITES.get(pending.pop(), ()):
            if need not in wanted:
                wanted.add(need)
                pending.append(need)
    return [cid for cid in CHECKS if cid in wanted]


def verdict(results: Sequence[CheckResult], partial: bool) -> str:
    """R1, R18: a `--checks` run is `partial`; else any fail is `fail`, any error `error`,
    any away `away`. A status this does not know is `error`.

    C6 never counts. A subset run keeps each check's own status in `results.json`.
    """
    if partial:
        return "partial"
    counted = {r.status for r in results if r.id != "C6"}
    if "fail" in counted:
        return "fail"
    if counted - {"pass", "away"}:
        return "error"
    return "away" if "away" in counted else "pass"


def _last_pass(ctx: Ctx) -> dict[str, Any] | None:
    runs = ctx.repo_root / "docs" / "audits" / ctx.cfg.family / "runs"
    for path in sorted(runs.glob("*/results.json"), reverse=True):
        try:
            doc = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue  # an unreadable record says nothing about timing
        if isinstance(doc, dict) and doc.get("verdict") == "pass":
            return doc
    return None


def _recorded_time(doc: dict[str, Any], check_id: str) -> tuple[float, int] | None:
    """The recorded seconds and workers of one check of a passed run."""
    checks = doc.get("checks")
    if not isinstance(checks, list):
        return None
    for entry in checks:
        if not isinstance(entry, dict) or entry.get("id") != check_id:
            continue
        seconds, counts = entry.get("seconds"), entry.get("counts")
        workers = counts.get("workers") if isinstance(counts, dict) else None
        if not isinstance(seconds, (int, float)) or isinstance(seconds, bool):
            return None
        if not math.isfinite(seconds) or seconds <= 0:
            return None
        if isinstance(workers, int) and workers >= 1:
            return float(seconds), workers
        return float(seconds), 1
    return None


def _workers_now(ctx: Ctx, check_id: str) -> int:
    if check_id != "C10":
        return 1
    try:
        return _workers(ctx)
    except ToolError:
        return 1  # C10 itself reports the unreadable /proc/meminfo


def timeout_for(ctx: Ctx, check_id: str) -> float:
    """R8: the check's `time_limits` entry. R18: else scale x the last passed run's
    seconds x its workers / this run's (at least a minute), else six hours."""
    limit = dict(ctx.cfg.time_limits).get(check_id)
    if limit is not None:
        return float(limit)
    doc = _last_pass(ctx)
    recorded = _recorded_time(doc, check_id) if doc is not None else None
    if recorded is None:
        return SIX_HOURS
    seconds, workers = recorded
    scaled = seconds * ctx.timeout_scale * workers / _workers_now(ctx, check_id)
    return max(MIN_TIMEOUT, scaled)


def _utc_now() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _blob(root: Path, path: Path | str) -> str | None:
    """The git blob SHA of a file, or None when git cannot hash it."""
    argv = ["git", "-C", str(root), "hash-object", "--", str(path)]
    try:
        proc = run(argv, timeout=60.0, env=_git_free_env())
    except OSError:
        return None
    return proc.out.strip() if proc.rc == 0 and proc.out.strip() else None


def _git_blob_sha(data: bytes) -> str:
    """The sha `git hash-object` gives for these exact bytes (`blob <len>\\0` + data)."""
    header = b"blob %d\0" % len(data)
    return hashlib.sha1(header + data, usedforsecurity=False).hexdigest()


def _freeze_file(ctx: Ctx, rel: str) -> bytes:
    data = _read_bytes(ctx.repo_root, rel.split("/"))
    ctx.frozen_blobs[rel] = _git_blob_sha(data)
    return data


def _freeze_challenges(ctx: Ctx) -> None:
    for cmp in ctx.cfg.comparators:
        if cmp.challenge_source != "audits":
            continue
        for rel in (cmp.config, cmp.challenge):
            ctx.challenge_bytes[rel] = _freeze_file(ctx, rel)


def freeze_inputs(ctx: Ctx) -> None:
    """Read each targets file, `Sanity.lean`, C19's checker and each `audits` comparator's
    config and challenge once, so checks use the attested bytes."""
    _freeze_challenges(ctx)
    for cmp in ctx.cfg.comparators:
        if cmp.targets is None:
            continue
        data = _freeze_file(ctx, cmp.targets)
        try:
            ctx.targets[cmp.name] = tuple(data.decode("utf-8").split())
        except UnicodeDecodeError as exc:
            raise SetupError(f"{cmp.targets} is not UTF-8") from exc
    if ctx.cfg.sanity is not None:
        ctx.sanity_bytes = _freeze_file(ctx, ctx.cfg.sanity)
    # absent stays unfrozen: C19 reports that, and the other checks still run
    if (ctx.repo_root / EXPORT_CHECK_REL).exists():
        ctx.export_check_bytes = _freeze_file(ctx, EXPORT_CHECK_REL)


def _lean_patches(tools: dict[str, Any]) -> list[str]:
    """Each source toolchain's `source.lean_patch.path`, in key order, once; odd entries add none."""
    found: list[str] = []
    for key, entry in tools.items():
        if not key.startswith("leanprover/lean4:") or not isinstance(entry, dict):
            continue
        source = entry.get("source")
        patch = source.get("lean_patch") if isinstance(source, dict) else None
        path = patch.get("path") if isinstance(patch, dict) else None
        if isinstance(path, str):
            found.append(path)
    return list(dict.fromkeys(found))


def _run_lean_patches(ctx: Ctx) -> list[str]:
    """The lean patches of the `tools.json` this run read.

    An unreadable or non-object file lists none: the run already records that file's
    own blob, and a missing blob is refused at record time.
    """
    try:
        found = json.loads(
            (ctx.repo_root / "audits" / "tools.json").read_text(encoding="utf-8")
        )
    except (OSError, ValueError):
        return []
    return _lean_patches(found) if isinstance(found, dict) else []


def _input_paths(ctx: Ctx, config_rel: str) -> list[str]:
    cfg = ctx.cfg
    rels = [
        SCRIPT_REL,
        SOURCES_REL,
        TOOLCHAIN_REL,
        MATHLIB_REL,
        JOBS_REL,
        EXPORT_CHECK_REL,
        config_rel,
        "audits/tools.json",
    ]
    if cfg.sanity is not None:
        rels.append(cfg.sanity)
    rels += [cmp.targets for cmp in cfg.comparators if cmp.targets is not None]
    for cmp in cfg.comparators:
        if cmp.challenge_source == "audits":
            rels += [cmp.config, cmp.challenge]
    if ctx.pins is not None:
        rels += [
            t.patch
            for t in (ctx.pins.lean4export, ctx.pins.lean4lean)
            if t is not None and t.patch
        ]
    rels += _run_lean_patches(ctx)
    return list(dict.fromkeys(rels))


def _inputs(ctx: Ctx, config_path: Path) -> dict[str, str | None]:
    config_rel = f"audits/{ctx.cfg.family}/audit.json"
    found = {
        rel: ctx.frozen_blobs.get(rel) or _blob(ctx.repo_root, rel)
        for rel in _input_paths(ctx, config_rel)
    }
    found[config_rel] = _blob(ctx.repo_root, config_path.resolve())
    return found


def _tree_clean(root: Path) -> bool:
    argv = ["git", "-C", str(root), "status", "--porcelain", "--untracked-files=no"]
    try:
        proc = run(argv, timeout=60.0, env=_git_free_env())
    except OSError:
        return False
    return proc.rc == 0 and proc.out.strip() == ""


def _proc_field(path: Path, key: str) -> str | None:
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None
    for line in text.splitlines():
        name, _, rest = line.partition(":")
        if name.strip() == key:
            return rest.strip()
    return None


def _machine() -> dict[str, Any]:
    total = (_proc_field(MEMINFO, "MemTotal") or "").split()
    return {
        "cpu_model": _proc_field(Path("/proc/cpuinfo"), "model name"),
        "threads": os.cpu_count(),
        "usable_cpus": _usable_cpus(),
        "mem_total_kb": int(total[0]) if total and total[0].isdecimal() else None,
    }


def _collect_meta(ctx: Ctx, config_path: Path) -> None:
    freeze_inputs(ctx)
    ctx.meta = {
        "inputs": _inputs(ctx, config_path),
        "tree_clean": _tree_clean(ctx.repo_root),
        "machine": _machine(),
        "started": _utc_now(),
    }


def _binary_sha256(path: Path | None) -> str | None:
    if path is None:
        return None
    try:
        return file_sha256(path)
    except OSError:
        return None


def _tools_record(ctx: Ctx) -> list[dict[str, Any]]:
    if ctx.pins is None:
        return []
    record = []
    for name in TOOL_NAMES:
        tool: Tool | None = getattr(ctx.pins, name)
        if tool is None:
            continue
        record.append(
            {
                "name": name,
                "commit": tool.commit,
                "patch_sha256": tool.patch_sha256,
                "binary_sha256": _binary_sha256(ctx.tools.get(name)),
            }
        )
    return record


def _scrub(node: Any, pairs: list[tuple[re.Pattern[str], str]]) -> Any:
    """Replace each host path in every string of a JSON value (N5)."""
    if isinstance(node, str):
        for pattern, new in pairs:
            node = pattern.sub(new, node)
        return node
    if isinstance(node, dict):
        return {_scrub(k, pairs): _scrub(v, pairs) for k, v in node.items()}
    if isinstance(node, list):
        return [_scrub(item, pairs) for item in node]
    return node


def _encodable(char: str) -> str:
    """A pattern for one character, as it is or percent-encoded."""
    encoded = "".join(f"%{b:02X}" for b in char.encode("utf-8", "surrogateescape"))
    return f"(?:{re.escape(char)}|(?i:{encoded}))"


def _home_anywhere() -> list[tuple[re.Pattern[str], str]]:
    """The home path wherever it occurs, whatever follows it."""
    home = Path.home()
    forms = {str(home), str(home.resolve())} - {"", "/"}
    return [
        (re.compile("".join(map(_encodable, form))), "~")
        for form in sorted(forms, key=len, reverse=True)
    ]


def _scrubbed_c10(
    record: dict[str, Any],
    pairs: list[tuple[re.Pattern[str], str]],
    listed: frozenset[str],
) -> dict[str, Any]:
    """A `listed` name stays word for word, so that it still matches `audit.json`; any
    other loses the home path everywhere. The lists are sorted and unique again, since a
    replaced path changes where a name sorts."""
    full = [*pairs, *_home_anywhere()]

    def name(value: str | None) -> str | None:
        return value if value in listed else _scrub(value, full)

    def names(values: list[str]) -> list[str | None]:
        return sorted({name(v) for v in values}, key=str)

    out = dict(record)
    out["peak_module"] = name(record["peak_module"])
    out["longest_module"] = name(record["longest_module"])
    out["not_passed"] = names(record["not_passed"])
    out["away"] = names(record["away"])
    out["own_limits"] = [
        {**own, "module": name(own["module"])} for own in record["own_limits"]
    ]
    for key in C10_LISTS:
        out[key] = {kind: names(v) for kind, v in record[key].items()}
    return out


def _scrubbed_results(
    doc: dict[str, Any],
    pairs: list[tuple[re.Pattern[str], str]],
    listed: frozenset[str],
) -> dict[str, Any]:
    """`_scrub`, with each `c10` record's names scrubbed by `_scrubbed_c10`."""
    out: dict[str, Any] = _scrub(doc, pairs)
    for raw, check in zip(doc["checks"], out["checks"], strict=True):
        if raw.get("c10"):
            check["c10"] = _scrubbed_c10(raw["c10"], pairs, listed)
    return out


def _pairs_for(
    named: Sequence[tuple[Path, str]],
) -> list[tuple[re.Pattern[str], str]]:
    """Each path, as given and resolved, matched only up to a path boundary."""
    forms = {(str(path), new) for path, new in named}
    forms |= {(str(path.resolve()), new) for path, new in named}
    usable = sorted(
        (f for f in forms if f[0] not in ("", "/")), key=lambda f: -len(f[0])
    )
    return [(re.compile(re.escape(old) + r"(?![\w.+@-])"), new) for old, new in usable]


def _path_pairs(ctx: Ctx) -> list[tuple[re.Pattern[str], str]]:
    return _pairs_for(
        [
            (ctx.run_dir, "<run>"),
            (ctx.cache_root, "<cache>"),
            (ctx.repo_root, "<repo>"),
            (Path.home(), "~"),
        ]
    )


def _atomic_write(path: Path, text: str) -> None:
    fd, name = tempfile.mkstemp(dir=path.parent, prefix=".results-", suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(text)
        os.replace(name, path)
    except BaseException:
        with contextlib.suppress(FileNotFoundError):
            os.unlink(name)
        raise


def _export_hash_map(run_dir: Path) -> dict[str, str]:
    """`exports.sha256` as `{path relative to the run: sha256}`; empty before any export."""
    try:
        text = (run_dir / "exports.sha256").read_text(encoding="utf-8")
    except OSError:
        return {}
    found = {}
    for line in text.splitlines():
        digest, _, rel = line.partition("  ")
        if rel:
            found[rel] = digest
    return found


def _export_entry(hashes: dict[str, str], kind: str, cmp: Comparator) -> dict[str, Any]:
    sha = hashes.get(f"exports/{kind}/{cmp.name}.ndjson")
    ref = getattr(cmp, f"reference_{kind}_export_sha256")
    verdict = None if sha is None else attest(sha, ref)
    return {"sha256": sha, "reference": ref, "attestation": verdict}


def _comparator_records(ctx: Ctx) -> list[dict[str, Any]]:
    """Per comparator: our config's theorem names and our own export hashes, never audited text."""
    hashes = _export_hash_map(ctx.run_dir)
    return [
        {
            "name": cmp.name,
            "theorem_names": list(cmp.theorem_names),
            "challenge_export": _export_entry(hashes, "challenge", cmp),
            "solution_export": _export_entry(hashes, "solution", cmp),
        }
        for cmp in ctx.cfg.comparators
    ]


def write_results(ctx: Ctx, run_verdict: str) -> None:
    """Rewrite `results.json` atomically; `running` until the end (R18)."""
    cfg = ctx.cfg
    doc = {
        "results_version": RESULTS_VERSION,
        "family": cfg.family,
        "repo": cfg.repo,
        "sha": cfg.sha,
        "toolchain": cfg.toolchain,
        "mathlib_rev": cfg.mathlib_rev,
        "inputs": ctx.meta.get("inputs", {}),
        "tree_clean": ctx.meta.get("tree_clean"),
        "machine": ctx.meta.get("machine", {}),
        "tools": _tools_record(ctx),
        "source_toolchains": dict(ctx.source_manifests),
        "started": ctx.meta.get("started"),
        "finished": None if run_verdict == "running" else _utc_now(),
        "checks": [dataclasses.asdict(r) for r in ctx.results],
        "comparators": _comparator_records(ctx),
        "sanity_theorems": list(cfg.sanity_theorems),
        "away": {
            "requested": sorted(ctx.away_requested),
            "planned": sorted(ctx.away_plan or ()),
        },
        "dependencies": ctx.dependencies,
        "checkers": ctx.checkers,
        "jobs": ctx.job_hashes,
        "verdict": run_verdict,
    }
    listed = frozenset(
        (*cfg.expected_dupskips, *cfg.expected_dupproofs, *cfg.expected_empty_modules)
    )
    scrubbed = _scrubbed_results(doc, _path_pairs(ctx), listed)
    text = json.dumps(scrubbed, indent=1) + "\n"
    _atomic_write(ctx.run_dir / "results.json", text)


def _report(ctx: Ctx, result: CheckResult) -> None:
    ctx.results.append(result)
    if result.status != "pass":
        print(f"audit: {ctx.cfg.family}: {result.id}: {result.reason}", file=sys.stderr)
    write_results(ctx, "running")


def _attempt(
    ctx: Ctx, label: str, step: Callable[[Ctx], object], *, always_error: bool = False
) -> bool:
    """Run a setup step; its failure becomes a pseudo-check and ends the run."""
    started = time.monotonic()
    try:
        step(ctx)
    except (SetupError, ProbeError, OSError) as exc:
        no_judgment = always_error or isinstance(exc, (ToolError, ProbeError, OSError))
        result = CheckResult(
            id=label,
            name=label,
            status="error" if no_judgment else "fail",
            seconds=time.monotonic() - started,
            peak_rss_kb=None,
            counts={},
            log="",
            detail=str(exc),
            reason=str(exc),
        )
        _report(ctx, result)
        return False
    return True


def _compute_closure(ctx: Ctx) -> None:
    roots, prefix = list(ctx.cfg.closure_roots), ctx.cfg.module_prefix
    ctx.closure = compute_closure(src_root(ctx), roots, prefix)


def check_module_keys(cfg: AuditConfig, closure: Iterable[str]) -> None:
    """Every module key of `library_options`, `time_limits` and `needs_memory_gib` is in
    the closure, and no closure root is under a `library_options` key: nothing would
    import it, so `AuditSolution` would not build it."""
    keys = {module for module, _ in cfg.library_options}
    for root in cfg.closure_roots:
        if keys.intersection(_name_prefixes(root)):
            raise SetupError(
                f"audit.json: closure root {root} is under the library_options key "
                f"{min(keys.intersection(_name_prefixes(root)))}; "
                "AuditSolution would not build it"
            )
    keys |= {key for key, _ in cfg.time_limits if key not in CHECKS}
    keys |= {key for key, _ in cfg.needs_memory_gib if key not in MOVABLE_CHECKS}
    unknown = sorted(keys - set(closure))
    if unknown:
        raise SetupError(
            f"audit.json: no module of the closure is named {', '.join(unknown)}"
        )


def _check_keys(ctx: Ctx) -> None:
    check_module_keys(ctx.cfg, ctx.closure)


def _without_commands(ctx: Ctx, names: Iterable[str]) -> str:
    """Why judging one of `names` needs its source, else ""."""
    for name in sorted(set(names) & set(ctx.closure)):
        header = ctx.closure[name]
        if header is not None and not header.has_commands:
            return f"{name} has no commands and cannot be away"
    return ""


def _check_away(ctx: Ctx) -> None:
    """Everything `--away` or `needs_memory_gib` names can be away."""
    requested = set(ctx.away_requested)
    outside = sorted(requested - set(MOVABLE_CHECKS) - set(ctx.closure))
    if outside:
        raise ToolError(f"--away: no module of the closure is named {outside[0]}")
    names = requested | set(dict(ctx.cfg.needs_memory_gib))
    reason = _immovable(ctx.cfg, names) or _without_commands(ctx, names)
    if reason:
        raise ToolError(reason)


def _too_large(cfg: AuditConfig) -> frozenset[str]:
    """The entries this machine can never hold, whatever else it is running."""
    if not cfg.needs_memory_gib:
        return frozenset()
    room = _mem_total() - STEP_RESERVE
    return frozenset(key for key, gib in cfg.needs_memory_gib if gib << 30 > room)


def planned_away(ctx: Ctx) -> frozenset[str]:
    """The checks and modules this run does not start, computed once."""
    if ctx.away_plan is None:
        ctx.away_plan = frozenset(ctx.away_requested) | _too_large(ctx.cfg)
    return ctx.away_plan


def _build_tools(ctx: Ctx) -> None:
    for name in TOOL_NAMES:
        if getattr(ctx.pins, name) is not None:
            build_tool(ctx, name)


def _setup_steps() -> list[Callable[[Ctx], object]]:
    """Fetch, closure, the one unsandboxed lake run, the audited copies, tools, `sol/`."""
    return [
        fetch_src,
        fetch_sources,
        _compute_closure,
        _check_keys,
        _check_away,
        planned_away,  # before any check: C9, C10 and C15 read this one plan
        update_pristine,  # before copy_challenges: it must never see audited bytes
        copy_challenges,
        _build_tools,
        make_sol,
    ]


def _check_function(check_id: str) -> Callable[[Ctx], CheckResult]:
    function: Callable[[Ctx], CheckResult] = globals()[f"check_{check_id.lower()}"]
    return function


def _run_s0(ctx: Ctx) -> bool:
    s0 = S0Context(sandbox=_tree_sandbox(ctx, "pristine", ()))
    result = check_s0(s0)
    _report(ctx, result)
    return result.status == "pass"


def _unmet(ctx: Ctx, check_id: str) -> list[str]:
    """Prerequisites of a check that did not pass in this run."""
    passed = {r.id for r in ctx.results if r.status == "pass"}
    return [need for need in PREREQUISITES.get(check_id, ()) if need not in passed]


def _not_run_name(check_id: str) -> str:
    """The `name` of a check that never started; `record` reads it back."""
    return f"{check_id} not run"


def _not_run(check_id: str, reason: str, status: str = "error") -> CheckResult:
    return CheckResult(
        id=check_id,
        name=_not_run_name(check_id),
        status=status,
        seconds=0.0,
        peak_rss_kb=None,
        counts={},
        log="",
        detail=reason,
        reason=reason,
    )


def _memory_refusal(ctx: Ctx, cid: str) -> str:
    """Why a check with a `needs_memory_gib` entry cannot start, else ""."""
    gib = dict(ctx.cfg.needs_memory_gib).get(cid)
    if gib is None:
        return ""
    try:
        wait_for_memory(gib)
    except ToolError as exc:
        return str(exc)
    return ""


def _unmet_result(check_id: str, unmet: list[str]) -> CheckResult:
    return _not_run(check_id, f"prerequisite {', '.join(unmet)} did not pass")


def _run_one(ctx: Ctx, cid: str) -> CheckResult:
    unmet = _unmet(ctx, cid)
    if cid in planned_away(ctx):  # not attested and not waited for
        if unmet:
            return _unmet_result(cid, unmet)
        return _not_run(cid, "away: not run on this machine", "away")
    if cid in SOURCE_CHECKS:
        # A prerequisite that did not pass is reported first: it is the cause the operator
        # must fix. Once the non-source prerequisites passed, an attestation failure (R10)
        # is every source check's reason, ahead of C17's `prerequisite C16 did not pass`.
        earlier = [need for need in unmet if need not in SOURCE_CHECKS]
        if not earlier:
            attestation = attest_sources(ctx)
            if attestation is not None:
                return _not_run(cid, attestation)
        unmet = earlier or unmet
    if unmet:
        return _unmet_result(cid, unmet)
    refusal = _memory_refusal(ctx, cid)
    if refusal:
        return _not_run(cid, refusal)
    ctx.deadline = _now() + timeout_for(ctx, cid)
    return _check_function(cid)(ctx)


# ---- What the away side of a run needs (R23) ----

DEPENDENCIES = "dependencies.txt"
JOBS_DIR = "jobs"
JOBS_TOOL_DIR = "jobstool"  # the step's own ExportCheck, as C10 and C19 have theirs
LEAN_LIB = "lib/lean"
PACKAGE_LIB = ".lake/build/lib/lean"
# A checker also opens a module's `.ir` and `.ir.sig` when they exist and falls back to
# the `.olean` data without them, with the same output; R23 lists `.olean*` alone.
OLEAN_PARTS = (".olean", ".olean.server", ".olean.private")
# no job names an elan directory: away there is none
AWAY_PATH = ":".join(p for p in SANDBOX_PATH.split(":") if "/.elan/" not in p)


def _release_home(ctx: Ctx) -> Path:
    elan = ctx.elan_dir or Path.home() / ".elan"
    return elan / "toolchains" / audit_toolchain.elan_name(_toolchain(ctx.cfg))


def _source_home(ctx: Ctx) -> Path:
    toolchain = _toolchain(ctx.cfg)
    if toolchain not in ctx.source_roots:
        raise ToolError(f"source toolchain {toolchain} is not attested")
    return ctx.source_roots[toolchain]


def _packages_home(ctx: Ctx) -> Path:
    """The packages `sol/` builds against: pristine's, under its overlay."""
    return ctx.run_dir / "pristine" / ".lake" / "packages"


def _host_file(ctx: Ctx, rel: str) -> Path:
    """The home file of `rel`, a path under `/audit`."""
    if rel == CHECKER_FILES["lean4lean"]:
        if "lean4lean" not in ctx.tools:
            raise ToolError("lean4lean is not built")
        return ctx.tools["lean4lean"]
    top, _, rest = rel.partition("/")
    if top == "toolchain":
        return _release_home(ctx) / rest
    if top == "source":
        return _source_home(ctx) / rest
    if top == "sol":
        return ctx.run_dir / SOL_BUILD / LEAN_LIB / rest
    name, _, rest = rest.partition("/")
    return _packages_home(ctx) / name / PACKAGE_LIB / rest


def job_sources(ctx: Ctx, job: audit_jobs.Job) -> dict[str, Path]:
    """The host file of each inside path of `job`."""
    return {
        inside: _host_file(ctx, str(PurePosixPath(inside).relative_to(audit_jobs.ROOT)))
        for inside, _ in job.files
    }


def _within(path: Path, tree: Path) -> Path:
    """`path`, refused unless it is a regular file that resolves inside `tree`."""
    real = Path(os.path.realpath(path))
    if not real.is_relative_to(os.path.realpath(tree)) or not real.is_file():
        raise ToolError(f"{path.name}: not a file, or a link that leaves its tree")
    return path


def _walk_error(exc: OSError) -> None:
    raise exc


def _oleans(tree: Path, library: str) -> dict[str, Path]:
    """`{path under library: file}` of the compiled modules of `tree / library`.

    No directory is reached through a link, and a file link stays in `tree`."""
    root = tree / library
    if os.path.realpath(root) != os.path.join(os.path.realpath(tree), library):
        raise ToolError(f"{library}: a link leads to the library")
    found = {}
    for folder, dirs, files in os.walk(root, onerror=_walk_error):
        if any(os.path.islink(os.path.join(folder, name)) for name in dirs):
            raise ToolError(f"{library}: a directory is a link")
        for name in files:
            path = Path(folder, name)
            if path.is_symlink() or name.endswith(OLEAN_PARTS):
                _within(path, tree)
            if name.endswith(OLEAN_PARTS):
                rel = path.relative_to(root).as_posix()
                if not rel.isprintable():
                    raise ToolError(f"{library}: a file name is not one line")
                found[rel] = path
    return found


def _dependency_files(ctx: Ctx, source: bool) -> dict[str, Path]:
    """Every compiled module a checker could load from outside the solution's build.

    A package's untracked extra `.olean` is listed too, although two machines then
    differ: it is on the search path, so a checker could load it.
    """
    trees = [("toolchain", _release_home(ctx))]
    if source:
        trees.append(("source", _source_home(ctx)))
    found = {}
    for top, tree in trees:
        for rel, path in _oleans(tree, LEAN_LIB).items():
            found[f"{top}/{LEAN_LIB}/{rel}"] = path
    if ctx.lean_packages is None:
        raise ToolError("the Lake packages of this run were not read at setup")
    for name in ctx.lean_packages:
        library = f"{name}/{PACKAGE_LIB}"
        if os.path.lexists(_packages_home(ctx) / library):  # else not built
            for rel, path in _oleans(_packages_home(ctx), library).items():
                found[f"packages/{name}/{rel}"] = path
    return found


def _hash_dependencies(ctx: Ctx, source: bool) -> dict[str, str]:
    files = _dependency_files(ctx, source)
    with ThreadPoolExecutor(max_workers=_usable_cpus()) as pool:
        return dict(zip(files, pool.map(file_sha256, files.values()), strict=True))


class Runner(NamedTuple):
    """How a job's checker runs at home, and which `/audit` toolchain stands for it."""

    binary: str  # inside the home sandbox
    sysroot: str  # inside the home sandbox
    top: str  # `toolchain` or `source`
    checker: str  # the `CHECKER_FILES` key
    sandbox: Sandbox


def _runner(ctx: Ctx, name: str) -> Runner:
    """The runner of the job `name`: C9, C15 or a module."""
    if name == "C15":
        binary = _role_binary(ctx, _toolchain(ctx.cfg), "bin/leanchecker")
        sandbox = source_sandbox(ctx, (), "sol")
        root = _sysroot(ctx, source=True)
        return Runner(binary, root, "source", "source_leanchecker", sandbox)
    if name == "C9":
        sandbox = _tree_sandbox(ctx, "sol", ())
        binary = _leanchecker_path(ctx)
        return Runner(binary, _sysroot(ctx), "toolchain", "leanchecker", sandbox)
    binary = str(_tool_inside(ctx, "lean4lean"))
    sandbox = _c10_sandbox(ctx)
    return Runner(binary, _sysroot(ctx), "toolchain", "lean4lean", sandbox)


def _loaded_paths(out: str) -> list[str]:
    """The path of each line of an accepted loader trace that has one."""
    found = []
    for line in out.splitlines():
        left, arrow, right = line.strip().partition("=>")
        words = (right if arrow else left).split()
        if words and words[0].startswith("/"):
            found.append(posixpath.normpath(words[0]))
    return found


def _libraries(ctx: Ctx, runner: Runner, label: str, evidence: Evidence) -> list[str]:
    """The libraries `runner`'s checker loads from its toolchain, relative to it."""
    env = _direct_env(ctx, "sol", runner.sysroot)
    step = Step(label, (), LDD_TIMEOUT, env)
    cmd = [LOADER, "--list", runner.binary]
    proc = _run_step(cmd, "/w/sol", runner.sandbox, step, evidence)
    if proc.rc != 0 or proc.truncated_bytes:
        raise ToolError(f"ldd {runner.binary} failed (exit {proc.rc})")
    toolchain = _toolchain(ctx.cfg)
    reason = _ldd_reason(toolchain, runner.binary, proc.out, runner.sysroot)
    if reason is not None:
        raise ToolError(reason)
    return [
        posixpath.relpath(path, runner.sysroot)
        for path in _loaded_paths(proc.out)
        if _under(path, runner.sysroot)
    ]


def _search_path(ctx: Ctx, sysroot: str, top: str) -> list[tuple[str, str]]:
    """(home directory, path under `/audit`) of each LEAN_PATH entry, in home order."""
    if ctx.lean_packages is None:
        raise ToolError("the Lake packages of this run were not read at setup")
    homes = _lean_path("sol", ctx.lean_packages, sysroot).split(":")
    packages = [f"packages/{name}" for name in reversed(ctx.lean_packages)]
    return list(zip(homes, [f"{top}/{LEAN_LIB}", *packages, "sol"], strict=True))


def _closure_keys(ctx: Ctx, module: str, label: str, evidence: Evidence) -> list[str]:
    """The `.olean` of each module of `module`'s import closure, as paths under
    `/audit` with the release's core."""
    sysroot = _sysroot(ctx)
    env = _direct_env(ctx, "sol", sysroot)
    step = Step(label, (), C19_RUN_TIMEOUT, env)
    sandbox = dataclasses.replace(_c10_sandbox(ctx), env=C19_ENV)
    cmd = c19_command("closure", module, (), JOBS_TOOL_DIR)
    proc = _run_step(cmd, "/w/sol", sandbox, step, evidence)
    lines = _lines(proc.out)
    header = f"export-check: closure {module}: {len(lines) - 2} modules"
    complete = len(lines) > 2 and lines[0] == header and lines[-1] == ""
    if proc.rc != 0 or proc.truncated_bytes or not complete:
        raise ToolError(
            f"closure {module}: no list (exit {proc.rc}): {proc.err.strip()[-300:]}"
        )
    roots = _search_path(ctx, sysroot, "toolchain")
    return [_fixed_name(roots, path) for path in lines[1:-1]]


def _fixed_name(roots: list[tuple[str, str]], path: str) -> str:
    for home, away in roots:
        if path.startswith(f"{home}/") and path.endswith(".olean"):
            return f"{away}/{path.removeprefix(f'{home}/')}"
    raise ToolError(f"closure: {path!r} is under no known root")


def _module_parts(ctx: Ctx, hashes: dict[str, str], key: str) -> set[str]:
    """Every part of the module at `key`, its `.olean`: the tree's and the hashes'
    must be the same, for a checker passes a false theorem with a part missing."""
    stem = key.removesuffix(".olean")
    parts = set()
    for part in (f"{stem}{suffix}" for suffix in OLEAN_PARTS):
        if _host_file(ctx, part).is_file() != (part in hashes):
            raise ToolError(f"{part}: the tree and its recorded hashes differ")
        if part in hashes:
            parts.add(part)
    if key not in parts:
        raise ToolError(f"{key} is missing")
    return parts


def _source_parts(ctx: Ctx, hashes: dict[str, str], key: str) -> set[str]:
    """The parts of the core module `key` in the source tree, which holds every part
    the release holds."""
    theirs = key.replace("toolchain/", "source/", 1)
    release = _module_parts(ctx, hashes, key)
    found = _module_parts(ctx, hashes, theirs)
    lacks = {part.replace("toolchain/", "source/", 1) for part in release} - found
    if lacks:
        raise ToolError(f"the source tree lacks {min(lacks)}")
    return found


class JobParts(NamedTuple):
    """What the jobs of one run share."""

    hashes: dict[str, str]  # by path under `/audit`
    closures: dict[str, list[str]]  # by module
    evidence: Evidence


def _job_files(ctx: Ctx, keys: list[str], top: str, hashes: dict[str, str]) -> set[str]:
    """Every part of every module of the closure `keys`, the core from `top`."""
    found: set[str] = set()
    for key in keys:
        if top == "source" and key.startswith("toolchain/"):
            found |= _source_parts(ctx, hashes, key)
        else:
            found |= _module_parts(ctx, hashes, key)
    return found


def _checker_files(
    ctx: Ctx, runner: Runner, label: str, evidence: Evidence
) -> dict[str, str]:
    """The checker and the libraries it loads from its toolchain, with their hashes."""
    digest = ctx.checkers[runner.checker]
    if digest is None:
        raise ToolError(f"{runner.checker} was not hashed")
    files = {CHECKER_FILES[runner.checker]: digest}
    tree = _source_home(ctx) if runner.top == "source" else _release_home(ctx)
    for rel in _libraries(ctx, runner, label, evidence):
        files[f"{runner.top}/{rel}"] = file_sha256(_within(tree / rel, tree))
    return files


def _job(ctx: Ctx, name: str, parts: JobParts) -> audit_jobs.Job:
    """The job of C9, C15 or a module: how it runs away from home (R23)."""
    index = len(ctx.job_hashes)
    runner = _runner(ctx, name)
    check = name in MOVABLE_CHECKS
    module = _solution_modules(ctx.cfg)[0] if check else name
    if module not in parts.closures:
        label = f"closure{index}"
        parts.closures[module] = _closure_keys(ctx, module, label, parts.evidence)
    files = _checker_files(ctx, runner, f"jobldd{index}", parts.evidence)
    keys = parts.closures[module]
    for part in _job_files(ctx, keys, runner.top, parts.hashes):
        files[part] = parts.hashes[part]
    root = audit_jobs.ROOT
    roots = _search_path(ctx, runner.sysroot, runner.top)
    search = tuple(str(root / away) for _, away in roots)
    env = dict(_fixed_env(runner.sandbox.tunables))
    env |= {
        "PATH": AWAY_PATH,
        "LEAN_PATH": ":".join(search),
        "LEAN_SYSROOT": str(root / runner.top),
    }
    return audit_jobs.Job(
        name=name,
        checker=str(root / CHECKER_FILES[runner.checker]),
        args=_leanchecker_args(module) if check else _lean4lean_args(module),
        search_path=search,
        env=tuple(env.items()),
        files=tuple((str(root / rel), digest) for rel, digest in files.items()),
    )


def _solution_hashes(ctx: Ctx) -> dict[str, str]:
    """`manifest.txt`'s compiled modules, as paths under `/audit`."""
    return {
        f"sol/{rel.removeprefix(f'{LEAN_LIB}/')}": digest
        for rel, digest in _manifest_hashes(ctx).items()
        if rel.startswith(f"{LEAN_LIB}/")
    }


def _write_jobs(ctx: Ctx, names: list[str], dependencies: dict[str, str]) -> None:
    evidence = Evidence()
    try:
        _fresh_export_check(ctx, evidence, JOBS_TOOL_DIR)
        parts = JobParts({**dependencies, **_solution_hashes(ctx)}, {}, evidence)
        (ctx.run_dir / JOBS_DIR).mkdir(exist_ok=True)
        for name in names:
            job = _job(ctx, name, parts)
            path = ctx.run_dir / JOBS_DIR / audit_jobs.file_name(name)
            _write_fresh(path, audit_jobs.render(job))
            ctx.job_hashes[name] = audit_jobs.job_hash(job)
    except audit_jobs.JobError as exc:
        raise ToolError(f"job: {exc}") from exc
    finally:
        evidence.write(ctx, "jobs")


def _checker_hashes(ctx: Ctx, used: set[str]) -> dict[str, str | None]:
    """The sha256 of each checker this run used, None for one it did not."""
    return {
        key: file_sha256(_host_file(ctx, rel)) if key in used else None
        for key, rel in CHECKER_FILES.items()
    }


def _used_checkers(plan: Sequence[str], names: Iterable[str]) -> set[str]:
    """The checkers the planned checks and the jobs `names` run."""
    by_check = {"C9": "leanchecker", "C10": "lean4lean", "C15": "source_leanchecker"}
    used = {by_check[cid] for cid in (*plan, *names) if cid in by_check}
    if set(names) - set(MOVABLE_CHECKS):
        used.add("lean4lean")
    return used


def _away_inputs(ctx: Ctx, plan: Sequence[str]) -> None:
    """R23, after C5: hash what the checkers read, and write a job for every check and
    module with a `needs_memory_gib` entry or in `--away`, whether or not it runs here.

    The source tree is read only when C15 is planned or has a job.
    """
    ctx.deadline = None  # not part of C5's time
    names = sorted(set(dict(ctx.cfg.needs_memory_gib)) | set(ctx.away_requested))
    source = "C15" in plan or "C15" in names
    if source:
        _attested_root(ctx)
    hashes = _hash_dependencies(ctx, source)
    data = _manifest_text(hashes).encode()
    _write_fresh(ctx.run_dir / DEPENDENCIES, data.decode())
    ctx.dependencies = {
        "sha256": hashlib.sha256(data).hexdigest(),
        "lines": len(hashes),
    }
    ctx.checkers = _checker_hashes(ctx, _used_checkers(plan, names))
    if names:
        _write_jobs(ctx, names, hashes)


def _run_checks(ctx: Ctx, plan: Sequence[str]) -> None:
    for cid in plan:
        if cid == "C5" and not _attempt(ctx, "prep", prep_sol, always_error=True):
            return
        result = _run_one(ctx, cid)
        _report(ctx, result)
        if cid == "C5" and result.status == "pass":
            # an error entry of its own; the other checks still run, to show a `fail`
            _attempt(ctx, "jobs", lambda c: _away_inputs(c, plan), always_error=True)
        if cid in STOP_ON_NOT_PASS and result.status != "pass":
            return


def _drive(ctx: Ctx, plan: Sequence[str]) -> None:
    if not _attempt(ctx, "setup", write_pristine) or not _run_s0(ctx):
        return
    for step in _setup_steps():
        if not _attempt(ctx, "setup", step):
            return
    _run_checks(ctx, [cid for cid in plan if cid != "S0"])


def _stopped(reason: str) -> CheckResult:
    return CheckResult(
        id="run",
        name="stopped",
        status="error",
        seconds=0.0,
        peak_rss_kb=None,
        counts={},
        log="",
        detail=reason,
        reason=reason,
    )


STOP_SIGNALS = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)


@contextlib.contextmanager
def _signals_ignored() -> Iterator[None]:
    """No interrupt may cut the cleanup that kills the groups and writes the verdict."""
    previous = [(sig, signal.signal(sig, signal.SIG_IGN)) for sig in STOP_SIGNALS]
    try:
        yield
    finally:
        for sig, handler in previous:
            signal.signal(sig, handler)


def _stop_reason(exc: BaseException) -> str:
    if isinstance(exc, KeyboardInterrupt):
        return "interrupted"
    return f"{type(exc).__name__}: {exc}"


def run_audit(ctx: Ctx, plan: Sequence[str], *, subset: bool) -> int:
    """Drive the plan, writing `results.json` after every check; return the exit code.

    However the drive ends, the live groups are killed and a verdict is written. An
    interrupt then returns the verdict's exit code. An internal crash (any other
    exception, SystemExit included) records a `run` error with the reason `Type: msg`,
    then the verdict is computed as usual and `results.json` written: `error` when no
    check failed, `fail` if one did, `partial` for a `--checks` run. The crash then
    propagates with its traceback and a non-zero exit.
    """
    write_results(ctx, "running")
    final = "error"
    finished = False
    try:
        try:
            _drive(ctx, plan)
            finished = True
        finally:
            crash = None if finished else sys.exception()
            with _signals_ignored():
                if crash is not None:
                    kill_live_groups()
                    _report(ctx, _stopped(_stop_reason(crash)))
                final = verdict(ctx.results, subset)
                write_results(ctx, final)
    except KeyboardInterrupt:
        return EXIT_CODES[final]
    return EXIT_CODES[final]


@contextlib.contextmanager
def _term_as_interrupt() -> Iterator[None]:
    def raise_interrupt(signum: int, frame: Any) -> None:
        raise KeyboardInterrupt

    previous = [
        (sig, signal.signal(sig, raise_interrupt))
        for sig in (signal.SIGTERM, signal.SIGHUP)
    ]
    try:
        yield
    finally:
        for sig, handler in previous:
            signal.signal(sig, handler)


# --- --pins (R22) and --record (R20) -------------------------------------------------

CHECK_LEAN = ("src", "lean", "lake", "Lake", "CLI", "Check.lean")
TARGET_DEFS = ("builtinTargets", "primitiveTargets")
TARGET_NAME = re.compile(r"``([A-Za-z_][\w.']*)")
DEF_LINE = re.compile(r"def (\w+)")
ARRAY_LITERAL = re.compile(r"#\[(.*?)\]", re.DOTALL)
PINS_TOOLCHAIN = "leanprover/lean4:v4.36.0"
AXIOM_TARGETS = ("propext", "Quot.sound", "Classical.choice")  # Lake: getLegalAxioms


def _target_def_names(text: str) -> dict[str, list[str]]:
    """The double-backtick names in the `#[...]` literals of each target def.

    A line's own `--` comment is dropped, and a top-level line that is not one of the
    two defs ends the block, so names outside the array literals (such as the
    `Quot.sound` in an `if` condition) and in other definitions are not read.
    """
    blocks: dict[str, list[str]] = {name: [] for name in TARGET_DEFS}
    current: list[str] | None = None
    for line in text.splitlines():
        head = DEF_LINE.match(line)
        if head:
            current = blocks.get(head[1])
        elif line.strip() and not line[0].isspace():
            current = None
        if current is not None:
            current.append(line.split("--", 1)[0])
    return {
        name: [
            found
            for literal in ARRAY_LITERAL.findall("\n".join(lines))
            for found in TARGET_NAME.findall(literal)
        ]
        for name, lines in blocks.items()
    }


def _check_lean_path(ctx: Ctx) -> Path:
    elan = ctx.elan_dir or Path.home() / ".elan"
    return elan.joinpath("toolchains", COMPARATOR_TOOLCHAIN, *CHECK_LEAN)


def _draft_names(ctx: Ctx, cmp: Comparator) -> list[str]:
    path = _check_lean_path(ctx)
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise SetupError(f"{path.name}: cannot be read: {exc}") from exc
    found = _target_def_names(text)
    if not any(found.values()):
        raise SetupError(f"{path.name}: no builtinTargets or primitiveTargets names")
    ordered = [
        *found["builtinTargets"],
        *cmp.theorem_names,
        *AXIOM_TARGETS,
        *found["primitiveTargets"],
    ]
    return list(dict.fromkeys(ordered))


def _write_drafts(ctx: Ctx) -> None:
    """`audits/<family>/<name>.targets.txt.draft` for each comparator without targets."""
    for cmp in ctx.cfg.comparators:
        if cmp.targets is None:
            text = "\n".join(_draft_names(ctx, cmp)) + "\n"
            draft = f"{cmp.name}.targets.txt.draft"
            _write(ctx.repo_root / "audits" / ctx.cfg.family / draft, text.encode())


def _pins_s0(ctx: Ctx) -> None:
    """S0 needs a `lean-toolchain` in the tree: the config's, else the comparator's."""
    _mount_points(ctx.run_dir, PRISTINE_MOUNTS)
    toolchain = ctx.cfg.toolchain or PINS_TOOLCHAIN
    _write(ctx.run_dir / "pristine" / "lean-toolchain", f"{toolchain}\n".encode())
    result = check_s0(S0Context(sandbox=_tree_sandbox(ctx, "pristine", ())))
    if result.status != "pass":
        raise SetupError(f"S0 {result.status}: {result.reason}")


def _pin_lines(ctx: Ctx) -> list[str]:
    root = src_root(ctx)
    lines = [f"closure: {len(ctx.closure)}"]
    for cmp in ctx.cfg.comparators:
        base = ctx.repo_root if cmp.challenge_source == "audits" else root
        for label, rel in (("config", cmp.config), ("challenge", cmp.challenge)):
            digest = hashlib.sha256(_read_bytes(base, rel.split("/"))).hexdigest()
            lines.append(f"{cmp.name} {label}_sha256 {digest}")
    for i in range(len(ctx.cfg.statement_sources)):
        digest = file_sha256(ctx.run_dir / "sources" / f"{i}.lean")
        lines.append(f"source {i} sha256 {digest}")
    return lines


def pins(ctx: Ctx) -> int:
    """S0, the fetches (audited repo and statement sources) and the closure only (R22)."""
    try:
        _pins_s0(ctx)
        fetch_src(ctx)
        fetch_sources(ctx)
        _compute_closure(ctx)
        lines = _pin_lines(ctx)
        _write_drafts(ctx)
    except (SetupError, OSError) as exc:
        print(f"audit: {ctx.cfg.family}: pins: {exc}", file=sys.stderr)
        return 3
    print("\n".join(lines))
    return 0


class RecordRefused(Exception):
    """`--record` refuses a run: it is not about reviewed inputs, or is already recorded."""


RECORD_PUBLIC = (
    "S0",
    "C1",
    "C2",
    "C3",
    "C4",
    "C14",
    "C18",
)  # the only `detail` and `reason` published
RECORD_LOGGED = (
    "S0",
    "C1",
    "C2",
    "C3",
    "C4",
    "C6",
    "C12",
    "C13",
    "C17",
)  # the only logs
RECORD_VOCABULARY = ("C12", "C17")  # logs cut to Lake's fixed lines
RECORD_FINAL = ("pass", "fail", "error", "away")
EXPORT_KEYS = ("challenge_export", "solution_export")
RECORD_CAP = 1 << 20
RECORD_HALF = RECORD_CAP // 2
RECORD_BASE = "origin/master"
DUPSKIP_DETAIL = re.compile(r"dupskip_sha256 ([0-9a-f]{64})", re.ASCII)
STAMP_NAME = re.compile(r"[0-9]{8}T[0-9]{6}Z", re.ASCII)
_KERNEL = "(?:" + "|".join(re.escape(k) for k in KERNEL_ORDER) + ")"
C12_VOCABULARY = re.compile(
    "|".join(
        [
            f"Running {_KERNEL} kernel on solution",
            f"{_KERNEL} kernel accepts the solution",
            f"{_KERNEL}: accepted [0-9]+ declarations \\(--verified\\)",
            re.escape("Your solution is okay!"),
            f"{_KERNEL} kernel rejected the solution",
            f"Error while interacting with {_KERNEL} kernel",
            re.escape("WARNING: Sandbox disabled, this run is not trustworthy."),
        ]
    ),
    re.ASCII,
)


def _read_regular(path: Path) -> bytes:
    if path.is_symlink() or not path.is_file():
        raise RecordRefused(f"{path.name} is not a regular file")
    return path.read_bytes()


def _read_optional(path: Path) -> bytes | None:
    """The file's bytes, or None when the run has no such file."""
    if not path.is_symlink() and not path.exists():
        return None
    return _read_regular(path)


def _load_results(run_dir: Path) -> dict[str, Any]:
    try:
        raw = json.loads(_read_regular(run_dir / "results.json").decode("utf-8"))
    except (OSError, ValueError) as exc:
        raise RecordRefused(f"results.json cannot be read: {exc}") from exc
    checks = raw.get("checks") if isinstance(raw, dict) else None
    if not isinstance(checks, list) or not all(isinstance(c, dict) for c in checks):
        raise RecordRefused("results.json is not a run record with a checks list")
    _require_comparators(raw)
    _require_c10(raw)
    return raw


def _name_list(value: object) -> bool:
    """A sorted list of unique strings, as `_c10_record` writes names."""
    if not isinstance(value, list) or not all(isinstance(v, str) for v in value):
        return False
    return value == sorted(set(value))


def _c10_list_problem(record: dict[str, Any], passed: bool) -> str:
    if not _name_list(record["not_passed"]):
        return "not_passed is not a sorted list of unique names"
    if passed and record["not_passed"]:
        return "C10 passed but not_passed names a module"
    if not _name_list(record["away"]):
        return "away is not a sorted list of unique names"
    if passed and record["away"]:
        return "C10 passed but away names a module"
    for key in C10_LISTS:
        lists = record[key]
        if not isinstance(lists, dict) or set(lists) != {
            "observed",
            "missing",
            "extra",
        }:
            return f"{key} is not an object of observed, missing and extra"
        if not all(_name_list(v) for v in lists.values()):
            return f"{key} holds a list that is not sorted unique names"
        if passed and (lists["missing"] or lists["extra"]):
            return f"C10 passed but {key} has a missing or extra entry"
    return ""


def _c10_problem(record: object, passed: bool) -> str:
    """What is wrong with a `c10` record, or "" when it is well-formed."""
    if not isinstance(record, dict):
        return "the c10 record is not an object"
    if set(record) != C10_KEYS:
        return f"the keys are {sorted(record)}, not {sorted(C10_KEYS)}"
    return (
        _c10_measure_problem(record)
        or _own_limits_problem(record["own_limits"])
        or _c10_list_problem(record, passed)
    )


def _own_limit_ok(entry: object) -> bool:
    if not isinstance(entry, dict) or set(entry) != set(OWN_LIMIT_TYPES):
        return False
    if any(type(entry[key]) not in types for key, types in OWN_LIMIT_TYPES.items()):
        return False
    figures = [v for v in entry.values() if isinstance(v, int | float)]
    return all(0 <= v <= C10_MEASURE_MAX for v in figures)


def _own_limits_problem(value: object) -> str:
    if not isinstance(value, list) or not all(map(_own_limit_ok, value)):
        return "own_limits is not a list of module, limit_gib, peak_rss_kb and seconds"
    return ""


def _c10_measure_problem(record: dict[str, Any]) -> str:
    for key, types in C10_MEASURES.items():
        value = record[key]
        if type(value) not in types:  # exact: a bool is not an int here
            return f"{key} has the wrong type"
        # NaN fails every comparison
        if isinstance(value, int | float) and not 0 <= value <= C10_MEASURE_MAX:
            return f"{key} is not a figure from 0 to {C10_MEASURE_MAX}"
    if record["limit_gib"] != WORKER_MEMORY >> 30:
        return f"limit_gib is not {WORKER_MEMORY >> 30}"
    return ""


def _c10_never_started(check: dict[str, Any]) -> bool:
    """The entry `_not_run` writes for C10: there was no run, so there is no record."""
    written = (check.get("name"), check.get("status"), check.get("c10", ""))
    return written == (_not_run_name("C10"), "error", None)


def _require_c10(doc: dict[str, Any]) -> None:
    """R15: a version 2 run's C10 holds a well-formed record, unless it never started.
    A run without `results_version` is older than the record, so it holds none."""
    if "results_version" not in doc:
        if any("c10" in check for check in doc["checks"]):
            raise RecordRefused(
                "a check has a c10 key but results_version is absent: not an old run"
            )
        return
    version = doc["results_version"]
    if type(version) is not int or version != RESULTS_VERSION:
        raise RecordRefused(f"results_version {version!r} is not {RESULTS_VERSION}")
    entries = [check for check in doc["checks"] if check.get("id") == "C10"]
    if len(entries) > 1:
        raise RecordRefused("more than one C10 entry")
    passed = tuple(check.get("status") for check in entries) == ("pass",)
    if doc.get("verdict") == "pass" and not passed:
        raise RecordRefused("the verdict is pass without a passing C10 entry")
    for check in entries:
        _require_c10_entry(check)


def _require_c10_entry(check: dict[str, Any]) -> None:
    status = check.get("status")
    if status not in RECORD_FINAL:
        raise RecordRefused(f"C10: status {status!r} is not one the tool writes")
    if _c10_never_started(check):
        return
    problem = _c10_problem(check.get("c10"), status == "pass")
    if not problem and status == "pass":
        problem = _c10_count_problem(check)
    if problem:
        raise RecordRefused(f"C10: {problem}")


def _c10_count_problem(check: dict[str, Any]) -> str:
    counts = check.get("counts")
    found = counts.get("dupskips") if isinstance(counts, dict) else None
    observed = len(check["c10"]["dupskips"]["observed"])
    if type(found) is not int or found != observed:
        return f"the dupskips count {found!r} is not the {observed} observed"
    return ""


def _well_formed_export(entry: object) -> bool:
    if not isinstance(entry, dict) or set(entry) != {
        "sha256",
        "reference",
        "attestation",
    }:
        return False
    return all(v is None or isinstance(v, str) for v in entry.values())


def _well_formed_comparator(entry: object) -> bool:
    if not isinstance(entry, dict) or not isinstance(entry.get("name"), str):
        return False
    names = entry.get("theorem_names")
    if not isinstance(names, list) or not all(isinstance(n, str) for n in names):
        return False
    return all(_well_formed_export(entry.get(k)) for k in EXPORT_KEYS)


def _derived_attestation(export: dict[str, Any]) -> str | None:
    sha = export["sha256"]
    return None if sha is None else attest(sha, export["reference"])


def _refuse_untrue_attestation(entry: dict[str, Any]) -> None:
    for key in EXPORT_KEYS:
        export = entry[key]
        if export["attestation"] != _derived_attestation(export):
            raise RecordRefused(
                f"{entry['name']}: the stored attestation of {key} is not the one "
                "derived from its sha256 and reference"
            )


def _require_comparators(doc: dict[str, Any]) -> None:
    """R20: the comparator and sanity fields are structured and ours; refuse a run without."""
    cmps, sanity = doc.get("comparators"), doc.get("sanity_theorems")
    if not isinstance(cmps, list) or not all(_well_formed_comparator(c) for c in cmps):
        raise RecordRefused("results.json has no well-formed comparators list")
    if not isinstance(sanity, list) or not all(isinstance(n, str) for n in sanity):
        raise RecordRefused("results.json has no well-formed sanity_theorems list")
    for entry in cmps:
        _refuse_untrue_attestation(entry)


def _origin_git(repo: Path, *args: str) -> Proc:
    argv = ["git", "-C", str(repo), *args]
    return run(argv, timeout=NET_TIMEOUT, env=_git_free_env(GIT_EXTRA_ENV))


def _origin_blob(repo: Path, rel: str) -> str | None:
    proc = _origin_git(repo, "rev-parse", "--verify", "--quiet", f"{RECORD_BASE}:{rel}")
    return proc.out.strip() if proc.rc == 0 and proc.out.strip() else None


def _origin_json(repo: Path, rel: str) -> dict[str, Any]:
    proc = _origin_git(repo, "show", f"{RECORD_BASE}:{rel}")
    try:
        found = json.loads(proc.out) if proc.rc == 0 else None
    except ValueError:
        found = None
    if not isinstance(found, dict):
        raise RecordRefused(f"{rel} at {RECORD_BASE} is not a readable JSON object")
    return found


def _fetch_origin(repo: Path) -> None:
    proc = _origin_git(repo, "fetch", "--no-tags", "origin", "master")
    if proc.rc != 0 or proc.timed_out:
        tail = proc.err.strip()[-200:]
        raise RecordRefused(f"git fetch origin master failed: {tail}")


def _refuse_malformed_lean_patches(tools: dict[str, Any]) -> None:
    """A `lean_patch` key without an object holding a string `path` cannot be attested."""
    for key, entry in tools.items():
        if not key.startswith("leanprover/lean4:") or not isinstance(entry, dict):
            continue
        source = entry.get("source")
        if not isinstance(source, dict) or "lean_patch" not in source:
            continue
        patch = source["lean_patch"]
        if not isinstance(patch, dict) or not isinstance(patch.get("path"), str):
            raise RecordRefused(
                f"{key}: source.lean_patch has no path in audits/tools.json"
            )


def _tool_patches(tools: dict[str, Any], toolchain: object) -> list[str]:
    pins = tools.get(toolchain) if isinstance(toolchain, str) else None
    if not isinstance(pins, dict):
        raise RecordRefused(f"toolchain {toolchain!r} has no pins in audits/tools.json")
    patches = [t.get("patch") for t in pins.values() if isinstance(t, dict)]
    return [patch for patch in patches if isinstance(patch, str)]


def _comparator_inputs(comparators: Any) -> list[str]:
    """The files each reviewed comparator takes from this repo."""
    found = []
    for cmp in comparators if isinstance(comparators, list) else []:
        if not isinstance(cmp, dict):
            continue
        keys: tuple[str, ...] = ("targets",)
        if cmp.get("challenge_source") == "audits":
            keys = ("targets", "config", "challenge")
        found += [cmp[key] for key in keys if isinstance(cmp.get(key), str)]
    return found


def _required_inputs(doc: dict[str, Any], repo: Path) -> list[str]:
    """What a run must attest, derived from the reviewed files at `origin/master`."""
    family = doc.get("family")
    config_rel = f"audits/{family}/audit.json"
    config = _origin_json(repo, config_rel)
    required = [
        SCRIPT_REL,
        SOURCES_REL,
        TOOLCHAIN_REL,
        MATHLIB_REL,
        JOBS_REL,
        EXPORT_CHECK_REL,
        config_rel,
        "audits/tools.json",
    ]
    if isinstance(config.get("sanity"), str):
        required.append(config["sanity"])
    required += _comparator_inputs(config.get("comparators"))
    tools = _origin_json(repo, "audits/tools.json")
    required += _tool_patches(tools, doc.get("toolchain"))
    _refuse_malformed_lean_patches(tools)
    required += _lean_patches(tools)
    return list(dict.fromkeys(required))


def _refuse_unreviewed(doc: dict[str, Any], repo: Path) -> None:
    """R20: a recorded result is always about the reviewed inputs of a clean tree."""
    state = doc.get("verdict")
    if state not in RECORD_FINAL:
        raise RecordRefused(f"verdict is {state!r}, not a finished run")
    if doc.get("tree_clean") is not True:
        raise RecordRefused("tree_clean is not true: the tree had local changes")
    inputs = doc.get("inputs")
    if not isinstance(inputs, dict) or not inputs:
        raise RecordRefused("inputs is missing or empty")
    _fetch_origin(repo)
    for rel in _required_inputs(doc, repo):
        if rel not in inputs:
            raise RecordRefused(f"required input {rel} is not attested")
    for rel, blob in sorted(inputs.items()):
        if blob is None or _origin_blob(repo, rel) != blob:
            raise RecordRefused(f"input {rel} differs from {RECORD_BASE}")
    _refuse_config_drift(doc, repo)


def _recorded_pins(doc: dict[str, Any]) -> list[tuple[Any, ...]]:
    """What the run says it audited, per comparator, in `audit.json`'s own terms."""
    return [
        (
            c["name"],
            c["theorem_names"],
            c["challenge_export"]["reference"],
            c["solution_export"]["reference"],
        )
        for c in doc["comparators"]
    ]


def _config_pins(config: dict[str, Any]) -> list[tuple[Any, ...]]:
    found = config.get("comparators")
    return [
        (
            c.get("name"),
            c.get("theorem_names"),
            c.get("reference_challenge_export_sha256"),
            c.get("reference_solution_export_sha256"),
        )
        for c in (found if isinstance(found, list) else [])
        if isinstance(c, dict)
    ]


def _refuse_config_drift(doc: dict[str, Any], repo: Path) -> None:
    """The recorded names, theorems, references and sanity list are `audit.json`'s own."""
    config = _origin_json(repo, f"audits/{doc.get('family')}/audit.json")
    recorded_tc, config_tc = doc.get("toolchain"), config.get("toolchain")
    if not isinstance(recorded_tc, str) or TOOLCHAIN.fullmatch(recorded_tc) is None:
        raise RecordRefused(
            f"toolchain {recorded_tc!r} is not a leanprover/lean4:vX.Y.Z toolchain"
        )
    if recorded_tc != config_tc:
        raise RecordRefused(
            f"toolchain {recorded_tc!r} differs from {config_tc!r} in audit.json "
            f"at {RECORD_BASE}"
        )
    if _recorded_pins(doc) != _config_pins(config):
        raise RecordRefused(
            f"comparators differ from audits/.../audit.json at {RECORD_BASE}"
        )
    if doc["sanity_theorems"] != config.get("sanity_theorems"):
        raise RecordRefused(f"sanity_theorems differ from audit.json at {RECORD_BASE}")


def _own_run_family(doc: dict[str, Any], run_dir: Path, cache_root: Path) -> str:
    """The run's family, once it is a run of this cache: `<cache>/audit/runs/<family>/<stamp>`."""
    family = doc.get("family")
    if not isinstance(family, str) or FAMILY.fullmatch(family) is None:
        raise RecordRefused(f"family {family!r} is not a family name")
    if STAMP_NAME.fullmatch(run_dir.name) is None:
        raise RecordRefused(f"{run_dir.name!r} is not a run stamp")
    own = cache_root.resolve() / "audit" / "runs" / family / run_dir.name
    if run_dir.resolve() != own:
        raise RecordRefused(
            f"{run_dir.name} is not a run of family {family} in this cache"
        )
    return family


def _record_target(family: str, run_dir: Path, repo: Path) -> Path:
    target = repo / "docs" / "audits" / family / "runs" / run_dir.name
    if target.exists() or target.is_symlink():
        raise RecordRefused(f"{target.relative_to(repo)} exists; never overwritten")
    return target


def _hostname() -> str:
    return socket.gethostname()


def _record_pairs(run_dir: Path) -> list[tuple[re.Pattern[str], str]]:
    """Run directory and home as paths, then the hostname only where it stands alone."""
    pairs = _pairs_for([(run_dir, "<run>"), (Path.home(), "~")])
    host = _hostname()
    if host:
        alone = r"(?<![\w/-])" + re.escape(host) + r"(?![\w-])"
        pairs.append((re.compile(alone), "<host>"))
    return pairs


def _c12_vocabulary(text: str) -> str:
    """Keep only Lake's fixed lines; one line says how many others were withheld."""
    lines = text.split("\n")
    if lines[-1] == "":
        lines.pop()
    kept = [line for line in lines if C12_VOCABULARY.fullmatch(line)]
    withheld = len(lines) - len(kept)
    out = "".join(f"{line}\n" for line in kept)
    return out + (f"[{withheld} lines withheld]\n" if withheld else "")


def _cap_log(text: str) -> str:
    """About 1 MiB of kept log data plus the marker line (R20); a multibyte character cut at a slice edge decodes to U+FFFD, a few bytes more.

    The kept data is the first and last 512 KiB around a line counting the cut bytes.
    """
    data = text.encode("utf-8")
    if len(data) <= RECORD_CAP:
        return text
    marker = f"[... {len(data) - RECORD_CAP} bytes cut ...]".encode()
    joined = data[:RECORD_HALF] + b"\n" + marker + b"\n" + data[-RECORD_HALF:]
    return joined.decode("utf-8", errors="replace")


def _logged(check: dict[str, Any]) -> bool:
    """A check's log is published only when it names its own `logs/<id>.log` (N7)."""
    cid = check.get("id")
    return cid in RECORD_LOGGED and check.get("log") == f"logs/{cid}.log"


def _record_logs(
    tmp: Path,
    run_dir: Path,
    doc: dict[str, Any],
    pairs: list[tuple[re.Pattern[str], str]],
) -> None:
    """Copy the allow-listed logs the checks name; scrub, then cap."""
    (tmp / "logs").mkdir()
    for check in doc["checks"]:
        if not _logged(check):
            continue
        path = run_dir / "logs" / f"{check['id']}.log"
        text = _read_regular(path).decode("utf-8", errors="replace")
        if check["id"] in RECORD_VOCABULARY:
            text = _c12_vocabulary(text)
        (tmp / "logs" / path.name).write_text(
            _cap_log(_scrub(text, pairs)), encoding="utf-8"
        )


def _dupskip_summary(doc: dict[str, Any]) -> dict[str, Any] | None:
    """C10's own count and hash, read before its detail is redacted."""
    c10 = [
        c for c in doc["checks"] if c.get("id") == "C10" and c.get("status") == "pass"
    ]
    if not c10:
        return None
    counts, detail = c10[0].get("counts"), c10[0].get("detail")
    count = counts.get("dupskips") if isinstance(counts, dict) else None
    found = DUPSKIP_DETAIL.fullmatch(detail) if isinstance(detail, str) else None
    if not isinstance(count, int) or isinstance(count, bool) or count < 0 or not found:
        raise RecordRefused("C10 passed without a dupskips count and dupskip_sha256")
    return {"count": count, "sha256": found[1]}


def _manifest_summary(run_dir: Path) -> dict[str, Any] | None:
    data = _read_optional(run_dir / MANIFEST)
    if data is None:
        return None
    return {"sha256": hashlib.sha256(data).hexdigest(), "lines": len(data.splitlines())}


def _redact_check(check: dict[str, Any]) -> dict[str, Any]:
    """Only S0, C1 to C4, C14 and C18 publish text; every other check gets `<id>: <status>`.

    `sources` (the link fields of C14's entries) is kept for C14 alone, and `c10` for
    C10 alone.
    """
    out = dict(check)
    cid = check.get("id")
    if cid != "C14":
        out["sources"] = None
    if cid != "C10" and "c10" in out:  # a run without a version has no such key
        out["c10"] = None
    if cid not in RECORD_PUBLIC:
        code = f"{cid}: {check.get('status')}"
        out["detail"] = code
        out["reason"] = code
    if not _logged(check):
        out["log"] = None
    return out


def _record_results(run_dir: Path, doc: dict[str, Any]) -> dict[str, Any]:
    return {
        **doc,
        "checks": [_redact_check(check) for check in doc["checks"]],
        "dupskips": _dupskip_summary(doc),
        "manifest": _manifest_summary(run_dir),
    }


def _verified_sources(
    run_dir: Path, doc: dict[str, Any], repo: Path
) -> list[tuple[int, bytes]]:
    """Each `sources/<i>.lean` that still hashes to the attested config's `sha256` (R10).

    Only a run holding a C14 entry has sources to archive; one that stopped before
    C14 ran has none, and must still be recordable. A file that fails its pin is
    skipped, not refused: C14 already failed that run on it, and the failure is
    what the record publishes. `_refuse_unreviewed` has already shown the run's
    `audit.json` blob equals `origin/master`'s, so reading it there is reading
    what the run attested.
    """
    if not any(isinstance(c, dict) and c.get("id") == "C14" for c in doc["checks"]):
        return []
    config = _origin_json(repo, f"audits/{doc.get('family')}/audit.json")
    entries = config.get("statement_sources")
    found: list[tuple[int, bytes]] = []
    for i, entry in enumerate(entries if isinstance(entries, list) else []):
        rel = f"sources/{i}.lean"
        path = run_dir / rel
        if path.is_symlink() or not path.is_file():
            raise RecordRefused(f"{rel} is not a regular file")
        data = path.read_bytes()
        want = entry.get("sha256") if isinstance(entry, dict) else None
        if hashlib.sha256(data).hexdigest() == want:
            found.append((i, data))
    return found


def _job_files_of(recorded: Any) -> dict[str, tuple[str, str]]:
    """`{file name: (job name, hash)}` of `results.json`'s `jobs`; each name is checked
    before a path is built from it."""
    if not isinstance(recorded, dict) or not all(
        isinstance(k, str) and isinstance(v, str) for k, v in recorded.items()
    ):
        raise RecordRefused("jobs: not an object of name to sha256")
    try:
        return {audit_jobs.file_name(n): (n, h) for n, h in recorded.items()}
    except audit_jobs.JobError as exc:
        raise RecordRefused(f"jobs: {exc}") from exc


def _verified_job(
    path: Path, name: str, digest: str, pairs: list[tuple[re.Pattern[str], str]]
) -> bytes:
    """The bytes of a stored job that is `name`'s, hashes to `digest` and names no
    host path."""
    rel = f"{JOBS_DIR}/{path.name}"
    if path.is_symlink() or not path.is_file():
        raise RecordRefused(f"{rel} is not a regular file")
    data = path.read_bytes()
    try:
        text = data.decode("utf-8")
        job = audit_jobs.parse(text)
    except (UnicodeDecodeError, audit_jobs.JobError) as exc:
        raise RecordRefused(f"{rel} is not a job") from exc
    if job.name != name or audit_jobs.job_hash(job) != digest:
        raise RecordRefused(f"{rel} is not the job results.json names")
    if _scrub(text, pairs) != text:
        raise RecordRefused(f"{rel} names a host path")
    return data


def _verified_jobs(run_dir: Path, doc: dict[str, Any]) -> list[tuple[str, bytes]]:
    """Every job of `results.json`, from `jobs/`, which holds no other file (R23)."""
    wanted = _job_files_of(doc.get("jobs", {}))
    folder = run_dir / JOBS_DIR
    if folder.is_symlink() or (folder.exists() and not folder.is_dir()):
        raise RecordRefused(f"{JOBS_DIR} is not a directory")
    found = sorted(p.name for p in folder.iterdir()) if folder.is_dir() else []
    if found != sorted(wanted):
        raise RecordRefused(f"{JOBS_DIR}/ does not hold the jobs of results.json")
    pairs = _record_pairs(run_dir)
    return [(f, _verified_job(folder / f, *wanted[f], pairs)) for f in found]


def _planned_names(away: Any) -> list[str]:
    """`planned` of a well-formed `away` object of `results.json`."""
    if isinstance(away, dict):
        requested, planned = away.get("requested"), away.get("planned")
        if (
            isinstance(requested, list)
            and isinstance(planned, list)
            and all(isinstance(n, str) for n in (*requested, *planned))
        ):
            return planned
    raise RecordRefused("away: not an object of `requested` and `planned` names")


def _require_away_jobs(doc: dict[str, Any]) -> None:
    """An `away` run holds a job for everything it planned away, else that work could
    never be done and recorded."""
    if doc.get("verdict") != "away":
        return
    lacking = sorted(set(_planned_names(doc.get("away"))) - set(doc.get("jobs", {})))
    if lacking:
        raise RecordRefused(f"away: {lacking[0]} is planned away and has no job")


def _require_manifest(run_dir: Path, doc: dict[str, Any]) -> None:
    """The record publishes `manifest.txt`'s hash: it must be the one a passed C5 found."""
    passed = [
        c for c in doc["checks"] if c.get("id") == "C5" and c.get("status") == "pass"
    ]
    if not passed:
        return
    summary = _manifest_summary(run_dir)
    found = f"manifest_sha256 {summary['sha256']}" if summary else None
    if any(c.get("detail") != found for c in passed):
        raise RecordRefused(f"{MANIFEST} is missing or is not the one C5 wrote")


def _require_dependencies(run_dir: Path, doc: dict[str, Any]) -> None:
    value = doc.get("dependencies")
    if value is None:
        return
    data = _read_optional(run_dir / DEPENDENCIES)
    digest = value.get("sha256") if isinstance(value, dict) else None
    if data is None or digest != hashlib.sha256(data).hexdigest():
        raise RecordRefused(f"{DEPENDENCIES} is missing or does not hash to its value")


def _record_jobs(tmp: Path, jobs: list[tuple[str, bytes]]) -> None:
    if not jobs:
        return
    (tmp / JOBS_DIR).mkdir()
    for name, data in jobs:
        (tmp / JOBS_DIR / name).write_bytes(data)


def _record_sources(tmp: Path, sources: list[tuple[int, bytes]]) -> None:
    """Archive each source as `sources/<i>.lean.txt`, so stage 1 sees no stray `.lean`."""
    if not sources:
        return
    (tmp / "sources").mkdir()
    for i, data in sources:
        (tmp / "sources" / f"{i}.lean.txt").write_bytes(data)


def _record_manifests(tmp: Path, doc: dict[str, Any], cache_root: Path) -> None:
    """Copy each source tree's `MANIFEST.json` once it hashes to the digest the run recorded (R15)."""
    recorded = doc.get("source_toolchains")
    if recorded is None or recorded == {}:
        return
    if not isinstance(recorded, dict) or not all(
        isinstance(k, str) and isinstance(v, str) for k, v in recorded.items()
    ):
        raise RecordRefused("source_toolchains: not an object of toolchain to sha256")
    audited = doc.get("toolchain")
    if not isinstance(audited, str):
        raise RecordRefused("toolchain: not a string")
    expected = _source_set(audited)
    for toolchain in recorded:
        if toolchain not in expected:
            raise RecordRefused(
                f"source_toolchains: {toolchain!r} is not a source toolchain"
            )
    if set(recorded) != set(expected):  # R10 records every source tree or none
        raise RecordRefused(
            f"source_toolchains: keys {sorted(recorded)} are not exactly "
            f"{sorted(expected)}"
        )
    (tmp / "source_toolchains").mkdir()
    for toolchain, digest in recorded.items():
        tree = audit_toolchain.tree_dir(cache_root, toolchain)
        try:
            data = _read_regular(tree / "MANIFEST.json")
        except RecordRefused as exc:
            raise RecordRefused(f"{toolchain}: {exc}") from exc
        if hashlib.sha256(data).hexdigest() != digest:
            raise RecordRefused(
                f"{toolchain}: MANIFEST.json does not hash to the recorded {digest}"
            )
        name = audit_toolchain.elan_name(toolchain)
        (tmp / "source_toolchains" / f"{name}.MANIFEST.json").write_bytes(data)


class Attested(NamedTuple):
    """What `record` takes from the reviewed `audit.json` and the run's pinned files."""

    sources: list[tuple[int, bytes]]
    listed: frozenset[str]  # every entry of the three `expected_*` lists
    jobs: list[tuple[str, bytes]]  # (file name, the job's bytes)


def _listed_names(config: dict[str, Any]) -> frozenset[str]:
    lists = [config.get(f"expected_{key}") for key in C10_LISTS]
    return frozenset(
        n for v in lists if isinstance(v, list) for n in v if isinstance(n, str)
    )


def _record_into(
    tmp: Path,
    run_dir: Path,
    doc: dict[str, Any],
    attested: Attested,
    cache_root: Path,
) -> None:
    pairs = _record_pairs(run_dir)
    _record_logs(tmp, run_dir, doc, pairs)
    _record_manifests(tmp, doc, cache_root)
    _record_sources(tmp, attested.sources)
    _record_jobs(tmp, attested.jobs)
    hashes = _read_optional(run_dir / "exports.sha256")
    if hashes is not None:
        text = _scrub(hashes.decode("utf-8", errors="replace"), pairs)
        (tmp / "exports.sha256").write_text(text, encoding="utf-8")
    redacted = _scrubbed_results(_record_results(run_dir, doc), pairs, attested.listed)
    (tmp / "results.json").write_text(json.dumps(redacted, indent=1) + "\n", "utf-8")


def _set_modes(root: Path) -> None:
    """Directories 0o755 and files 0o644, whatever the umask."""
    for path in [root, *root.rglob("*")]:
        path.chmod(0o755 if path.is_dir() else 0o644)


def _record_copy(
    run_dir: Path,
    doc: dict[str, Any],
    target: Path,
    attested: Attested,
    cache_root: Path,
) -> None:
    """Claim the target with `mkdir` (it fails if it exists), build inside, undo on error."""
    target.parent.mkdir(parents=True, exist_ok=True)
    try:
        os.mkdir(target)
    except FileExistsError as exc:
        raise RecordRefused(f"{target.name} exists; never overwritten") from exc
    try:
        _record_into(target, run_dir, doc, attested, cache_root)
        _set_modes(target)
    except BaseException:
        shutil.rmtree(target)
        raise


def record(run_dir: Path, repo: Path, cache_root: Path) -> int:
    """Copy a finished run of reviewed inputs into `docs/audits/<family>/runs/` (R20).

    Only a run of this machine's own cache is recorded: `cache_root/audit/runs/<family>/`.
    """
    try:
        doc = _load_results(run_dir)
        family = _own_run_family(doc, run_dir, cache_root)
        _refuse_unreviewed(doc, repo)
        config = _origin_json(repo, f"audits/{family}/audit.json")
        sources = _verified_sources(run_dir, doc, repo)
        jobs = _verified_jobs(run_dir, doc)
        _require_away_jobs(doc)
        _require_manifest(run_dir, doc)
        _require_dependencies(run_dir, doc)
        attested = Attested(sources, _listed_names(config), jobs)
        target = _record_target(family, run_dir, repo)
        _record_copy(run_dir, doc, target, attested, cache_root)
    except RecordRefused as exc:
        print(f"audit-record: refused: {exc}", file=sys.stderr)
        return 1
    print(f"recorded {target.relative_to(repo)}")
    return 0


def _check_ids(text: str) -> set[str]:
    return {part.strip() for part in text.split(",") if part.strip()}


def _away_names(text: str) -> tuple[str, ...]:
    names = text.split(",")
    for name in names:
        module = name not in CHECKS and DOTTED.fullmatch(name) is not None
        if name not in MOVABLE_CHECKS and not module:
            raise argparse.ArgumentTypeError(f"{name!r} is not C9, C15 or a module")
    return tuple(sorted(set(names)))


def _positive_int(text: str) -> int:
    try:
        value = int(text)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"not an integer: {text!r}") from exc
    if value < 1:
        raise argparse.ArgumentTypeError(f"must be at least 1, not {value}")
    return value


def _positive_float(text: str) -> float:
    try:
        value = float(text)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"not a number: {text!r}") from exc
    if not math.isfinite(value) or value <= 0:
        raise argparse.ArgumentTypeError(f"must be a positive number, not {text!r}")
    return value


def _family_name(text: str) -> str:
    if FAMILY.fullmatch(text) is None:
        raise argparse.ArgumentTypeError(f"not a family name: {text!r}")
    return text


def _absolute_path(text: str) -> Path:
    path = Path(text)
    if not path.is_absolute():
        raise argparse.ArgumentTypeError(f"must be an absolute path: {text!r}")
    return path.resolve()


def _resolved_path(text: str) -> Path:
    return Path(text).resolve()


def _refuse_record_misuse(
    parser: argparse.ArgumentParser, args: argparse.Namespace
) -> None:
    others = (args.config, args.family, args.checks, args.jobs, args.away)
    if args.pins or args.partial or any(value is not None for value in others):
        parser.error("--record takes no other option")


def _refuse_misuse(parser: argparse.ArgumentParser, args: argparse.Namespace) -> None:
    """Usage errors that argparse's types cannot see (exit 2)."""
    if args.record is not None:
        _refuse_record_misuse(parser, args)
        return
    if args.config is None and args.family is None:
        parser.error("one of --config, --family or --record is required")
    if args.pins and (args.partial or args.checks is not None or args.jobs is not None):
        parser.error("--pins takes no --partial, --checks or --jobs")
    if args.partial and any(
        value is not None for value in (args.checks, args.jobs, args.cache_root)
    ):
        parser.error(
            "--partial only validates; it takes no --checks, --jobs or --cache-root"
        )
    if args.checks is not None and not args.checks:
        parser.error("--checks needs at least one check id")
    try:
        plan_checks(args.checks)
    except ValueError as exc:
        parser.error(str(exc))
    _refuse_away_misuse(parser, args)


def _refuse_away_misuse(
    parser: argparse.ArgumentParser, args: argparse.Namespace
) -> None:
    """`--away` needs a run whose plan holds what would have run the named work."""
    if args.away is None:
        return
    if args.pins or args.partial:
        parser.error("--away takes no --pins or --partial")
    needed = {name if name in MOVABLE_CHECKS else "C10" for name in args.away}
    left = sorted(needed - set(plan_checks(args.checks)))
    if left:
        parser.error(
            f"--away names work of {', '.join(left)}, which --checks leaves out"
        )


def _parse_args(argv: Sequence[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(prog="audit_external", description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--config", type=Path, help="path to audit.json")
    source.add_argument(
        "--family", type=_family_name, help="audits/<family>/audit.json in this repo"
    )
    parser.add_argument(
        "--partial",
        action="store_true",
        help="only validate a partial audit.json; run nothing",
    )
    parser.add_argument(
        "--pins",
        action="store_true",
        help="S0, fetch and closure only: print the pins, draft missing targets",
    )
    parser.add_argument(
        "--record",
        type=_resolved_path,
        metavar="RUN_DIR",
        help="record a finished run into docs/audits/<family>/runs/",
    )
    parser.add_argument("--checks", type=_check_ids, help="comma-separated check ids")
    parser.add_argument("--jobs", type=_positive_int, help="C10 worker limit")
    parser.add_argument(
        "--away",
        type=_away_names,
        help="comma-separated C9, C15 and modules not to run",
    )
    parser.add_argument("--timeout-scale", type=_positive_float, default=3.0)
    parser.add_argument(
        "--cache-root", type=_absolute_path, help="default ~/.cache/math-proofs"
    )
    args = parser.parse_args(argv)
    _refuse_misuse(parser, args)
    return args


def _default_cache_root() -> Path:
    return (Path.home() / ".cache" / "math-proofs").resolve()


OOMD = "systemd-oomd"
# The unit settings that let oomd kill what runs below the unit.
PRESSURE_SETTINGS = ("ManagedOOMMemoryPressure", "ManagedOOMSwap")
# What `is-active` prints for a unit that is not running; it exits 3 for more states.
STOPPED = ("inactive", "failed")


def _systemctl(*args: str) -> tuple[int, str, str]:
    """(exit code, stdout, stderr) of systemctl; `OSError` when it gives none."""
    try:
        done = subprocess.run(
            ["systemctl", *args],
            check=False,
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=30,
        )
    except subprocess.TimeoutExpired as exc:
        raise OSError("systemctl timed out") from exc
    return done.returncode, done.stdout, done.stderr


def _unit_settings(
    units: Sequence[str], flags: Sequence[str] = ()
) -> dict[str, dict[str, str]]:
    """Each unit's settings by `Id=`; `OSError` unless every one is readable."""
    asked = [part for name in ("Id", *PRESSURE_SETTINGS) for part in ("-p", name)]
    command = " ".join([*flags, "show"])
    code, out, err = _systemctl(*flags, "show", *asked, "--", *units)
    if code != 0:
        raise OSError(f"systemctl {command} exited {code}: {' '.join(err.split())}")
    found: dict[str, dict[str, str]] = {}
    for block in out.split("\n\n"):
        values = dict(line.split("=", 1) for line in block.splitlines() if "=" in line)
        found[values.get("Id", "")] = values
    for unit, name in itertools.product(units, PRESSURE_SETTINGS):
        if found.get(unit, {}).get(name) not in ("auto", "kill"):
            raise OSError(f"systemctl {command} gave no {name} of {unit}")
    return found


def _oomd_running() -> bool:
    """Whether oomd is, or may be, running; `OSError` when that cannot be told."""
    code, out, err = _systemctl("is-active", OOMD)
    if code == 4 or (code == 3 and out.strip() in STOPPED):  # 4: no such unit
        return False
    if code not in (0, 3):
        why = " ".join(err.split())
        raise OSError(f"systemctl is-active {OOMD} exited {code}: {why}")
    return True


def _kill_settings(units: Sequence[str], *, user: bool) -> list[str]:
    """Each setting of `units` that lets oomd kill, with the command that edits it."""
    found = _unit_settings(units, ("--user",) if user else ())
    manager = " of the user manager" if user else ""
    edit = "systemctl --user edit" if user else "sudo systemctl edit"
    return [
        f"{unit}{manager} has {name}=kill (set {name}=auto with "
        f"`{edit} {'-- ' if unit.startswith('-') else ''}{unit}`)"
        for unit, name in itertools.product(units, PRESSURE_SETTINGS)
        if found[unit][name] == "kill"
    ]


def pressure_killer(uid: int) -> str | None:
    """Why systemd-oomd may kill a step of user `uid`, or None when it may not.

    It kills below any unit set to `kill`. A step's scope asks
    `ManagedOOMPreference=omit`, but that does not cover swap kills or slices owned by
    root, and no real oomd kill was provoked to prove it. A setting that cannot be
    read is a refusal too.
    """
    units = (f"user@{uid}.service", f"user-{uid}.slice", "user.slice", "-.slice")
    asked = "is-active"
    try:
        if not _oomd_running():
            return None
        asked = "show"
        bad = _kill_settings(units, user=False)
        bad += _kill_settings(("app.slice", "-.slice"), user=True)
    except OSError as exc:
        return (
            f"whether {OOMD} may kill an audit step could not be read: "
            f"`systemctl {asked}` failed ({exc}); make it work here"
        )
    if bad:
        return f"{OOMD} may kill an audit step: {'; '.join(bad)}"
    return None


def _make_ctx(args: argparse.Namespace, cfg: AuditConfig) -> Ctx:
    cache_root = args.cache_root or _default_cache_root()
    tool_pins = None
    if not args.pins:
        tool_pins = load_tools(REPO_ROOT / "audits" / "tools.json", _toolchain(cfg))
    # only a run with scopes that gives a verdict is refused: --pins runs S0's short
    # probes and gives none
    if Ctx.scope and not args.pins:
        refusal = pressure_killer(os.getuid())
        if refusal is not None:
            raise SetupError(refusal)
    (cache_root / "audit-tools").mkdir(parents=True, exist_ok=True)
    return Ctx(
        cfg=cfg,
        run_dir=new_run_dir(cache_root, cfg.family),
        cache_root=cache_root,
        tools={},
        closure={},
        results=[],
        jobs=args.jobs,
        timeout_scale=args.timeout_scale,
        pins=tool_pins,
        repo_root=REPO_ROOT,
        scope=Ctx.scope,
        away_requested=args.away or (),
    )


def _record_main(run_dir: Path, cache_root: Path | None) -> int:
    try:
        return record(run_dir, REPO_ROOT, cache_root or _default_cache_root())
    except OSError as exc:
        print(f"audit-record: {exc}", file=sys.stderr)
        return 3


def main(argv: list[str] | None = None) -> int:
    args = _parse_args(argv)
    if args.record is not None:
        return _record_main(args.record, args.cache_root)
    config_path = args.config or REPO_ROOT / "audits" / args.family / "audit.json"
    try:
        cfg = load_config(config_path, partial=args.partial or args.pins)
    except ConfigError as exc:
        print(f"audit_external: {exc}", file=sys.stderr)
        return 2
    if args.partial:
        return 0
    try:
        ctx = _make_ctx(args, cfg)
    except ConfigError as exc:
        print(f"audit_external: {exc}", file=sys.stderr)
        return 2
    except (SetupError, OSError) as exc:
        print(f"audit: {cfg.family}: setup: {exc}", file=sys.stderr)
        return 3
    if args.pins:
        return pins(ctx)
    try:
        _collect_meta(ctx, config_path)
    except SetupError as exc:
        print(f"audit: {cfg.family}: setup: {exc}", file=sys.stderr)
        return 3
    with _term_as_interrupt():
        return run_audit(ctx, plan_checks(args.checks), subset=args.checks is not None)


if __name__ == "__main__":
    sys.exit(main())
