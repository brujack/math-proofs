"""Audit an externally published Lean proof family (spec 2026-12-16-external-proof-audit).

Task 1 scope: load and validate the reviewed inputs (`audits/<family>/audit.json`,
`audits/tools.json`). Later tasks add the run steps. Standard library only (R24).

Exit codes of `main`: 0 ok, 2 unreadable or invalid reviewed input.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

PLACEHOLDER = "<64 hex>"
HEX64 = re.compile(r"[0-9a-f]{64}")
HEX40 = re.compile(r"[0-9a-f]{40}")
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")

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
CMP_PARTIAL = ("name", "config", "challenge")
CMP_HASHES = (
    "config_sha256",
    "challenge_sha256",
    "reference_challenge_export_sha256",
    "reference_solution_export_sha256",
)


class ConfigError(Exception):
    """A reviewed input is missing, unreadable or invalid."""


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
    lean_options: dict[str, Any] | None = None
    expected_modules: int | None = None
    sanity: str | None = None
    sanity_theorems: tuple[str, ...] = ()
    expected_dupskips: tuple[str, ...] | None = None


def _read_object(path: Path) -> dict[str, Any]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise ConfigError(f"cannot read {path.name}: {exc}") from exc
    if not isinstance(data, dict):
        raise ConfigError(f"{path.name}: top level is not an object")
    return data


def _require(obj: dict[str, Any], keys: Sequence[str], where: str) -> None:
    for key in keys:
        if key not in obj:
            raise ConfigError(f"{where}: missing key {key}")


def _text(obj: dict[str, Any], key: str, where: str) -> str:
    value = obj[key]
    if not isinstance(value, str) or not value:
        raise ConfigError(f"{where}: {key} must be a non-empty string")
    return value


def _opt_text(obj: dict[str, Any], key: str, where: str) -> str | None:
    return _text(obj, key, where) if key in obj else None


def _int(obj: dict[str, Any], key: str, where: str) -> int | None:
    if key not in obj:
        return None
    value = obj[key]
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ConfigError(f"{where}: {key} must be a non-negative integer")
    return value


def _strings(obj: dict[str, Any], key: str, where: str) -> tuple[str, ...] | None:
    if key not in obj:
        return None
    value = obj[key]
    if not isinstance(value, list) or not all(isinstance(v, str) and v for v in value):
        raise ConfigError(f"{where}: {key} must be a list of non-empty strings")
    return tuple(value)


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


def _check_prefix(prefix: str, roots: tuple[str, ...]) -> None:
    if not IDENT.fullmatch(prefix):
        raise ConfigError(f"module_prefix {prefix!r} is not a plain identifier")
    for root in roots:
        head, _, tail = root.partition(".")
        parts = root.split(".")
        if head != prefix or not tail or not all(IDENT.fullmatch(p) for p in parts):
            raise ConfigError(f"closure root {root!r} is not a module under {prefix}")


def _load_comparator(raw: Any, index: int, *, partial: bool) -> Comparator:
    where = f"comparators[{index}]"
    if not isinstance(raw, dict):
        raise ConfigError(f"{where}: not an object")
    _require(raw, CMP_PARTIAL if partial else CMP_REQUIRED, where)
    hashes = {k: _hash(raw, k, where, partial=partial) for k in CMP_HASHES}
    return Comparator(
        name=_text(raw, "name", where),
        config=_text(raw, "config", where),
        challenge=_text(raw, "challenge", where),
        challenge_module=_opt_text(raw, "challenge_module", where),
        solution_module=_opt_text(raw, "solution_module", where),
        theorem_names=_strings(raw, "theorem_names", where) or (),
        targets=_opt_text(raw, "targets", where),
        **hashes,
    )


def _load_comparators(raw: Any, *, partial: bool) -> tuple[Comparator, ...]:
    if not isinstance(raw, list) or not raw:
        raise ConfigError("comparators must be a non-empty list")
    return tuple(_load_comparator(c, i, partial=partial) for i, c in enumerate(raw))


def _load_options(raw: dict[str, Any]) -> dict[str, Any] | None:
    if "lean_options" not in raw:
        return None
    options = raw["lean_options"]
    if not isinstance(options, dict):
        raise ConfigError("lean_options must be an object")
    return options


def load_config(path: Path, *, partial: bool = False) -> AuditConfig:
    """Load `audit.json`. `partial` is the `--pins` shape: placeholders allowed, few keys."""
    raw = _read_object(path)
    _require(raw, TOP_PARTIAL if partial else TOP_REQUIRED, path.name)
    roots = _strings(raw, "closure_roots", path.name) or ()
    if not roots:
        raise ConfigError("closure_roots must not be empty")
    prefix = _text(raw, "module_prefix", path.name)
    _check_prefix(prefix, roots)
    sha = _text(raw, "sha", path.name)
    if not HEX40.fullmatch(sha):
        raise ConfigError("sha must be 40 lowercase hex characters")
    return AuditConfig(
        family=_text(raw, "family", path.name),
        repo=_text(raw, "repo", path.name),
        sha=sha,
        subdir=_text(raw, "subdir", path.name),
        module_prefix=prefix,
        closure_roots=roots,
        comparators=_load_comparators(raw["comparators"], partial=partial),
        toolchain=_opt_text(raw, "toolchain", path.name),
        mathlib_rev=_opt_text(raw, "mathlib_rev", path.name),
        mathlib_packages=_int(raw, "mathlib_packages", path.name),
        lean_options=_load_options(raw),
        expected_modules=_int(raw, "expected_modules", path.name),
        sanity=_opt_text(raw, "sanity", path.name),
        sanity_theorems=_strings(raw, "sanity_theorems", path.name) or (),
        expected_dupskips=_strings(raw, "expected_dupskips", path.name),
    )


def load_tools(path: Path, toolchain: str) -> dict[str, Any]:
    """Return the tool pins for one audited toolchain from `tools.json`."""
    tools = _read_object(path)
    entry = tools.get(toolchain)
    if not isinstance(entry, dict):
        raise ConfigError(f"{path.name}: no tool pins for toolchain {toolchain}")
    return entry


def _parse_args(argv: Sequence[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(prog="audit_external", description=__doc__)
    parser.add_argument("--config", type=Path, required=True, help="path to audit.json")
    parser.add_argument(
        "--partial", action="store_true", help="accept a partial audit.json"
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = _parse_args(argv)
    try:
        load_config(args.config, partial=args.partial)
    except ConfigError as exc:
        print(f"audit_external: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
