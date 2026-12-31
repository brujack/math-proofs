#!/usr/bin/env python3
"""Check the project layout and README standard of math-proofs.

Usage: check_project_readmes.py [--root DIR] [--stage {1,2}] [--project NAME]
                                [--list-libs] [--list-challenge-libs]
                                [--challenge-preflight LIB] [--src-dir LIB]
                                [--forbidden-entries LIB]
                                [--manifest-has-mathlib]

The `[[lean_lib]]` entries of `lakefile.toml` are the only project list; every
project directory, README, CLAUDE.md and workflow must correspond to one.
Stage 1 is structural and never needs lake; stage 2 resolves README cells.

Exit codes: 0 clean, 1 findings or a failed cell resolution, 2 usage error, a
malformed lakefile or manifest, or lake missing with cells. `--manifest-has-mathlib`
is the exception: there 0 means mathlib is listed and 1 means it is not. Findings
from stage 1 skip stage 2: they can flag the very paths stage 2 would build.

Standard library only.
"""

import argparse
import bisect
import fnmatch
import functools
import itertools
import json
import logging
import math
import os
import re
import shutil
import signal
import subprocess
import sys
import traceback
from collections.abc import Callable
from pathlib import Path
from typing import NamedTuple
from urllib.parse import unquote, urlsplit

import tomllib

# `python3 -I` puts no script directory on sys.path, so the repo root goes on first.
# E402: no non-import statement may precede the import, so REPO_ROOT comes after.
# A duplicate entry when an importer already added the root is harmless.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from scripts.forbidden_tokens import FORBIDDEN_RE, LEFT_EDGE

REPO_ROOT = Path(__file__).resolve().parent.parent

PROJECT_RE = re.compile(r"^[a-z0-9]+(-[a-z0-9]+)*$")
# Workflows that belong to the repo rather than to a project.
REPO_WORKFLOWS = frozenset({"ci", "ci-gate", "scripts"})
TABLE_HEADING = "### From math to Lean"
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")

LINK_RE = re.compile(r"\]\(\s*<?([^)\s>]+)")
SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*:")
REFERENCE_ID_RE = re.compile(
    r"\bA\d{6}\b"  # OEIS
    r"|10\.\d{4,}/"  # DOI
    r"|(?i:arxiv:\s*|arxiv\.org/abs/)"  # arXiv needs its context marker
    r"(?:\d{4}\.\d{4,5}(?:v\d+)?|[a-z-]+(?:\.[A-Z]{2})?/\d{7})\b"
    r"|ISBN[\s:-]*\d"
)
GITHUB_RELATIVE_RE = re.compile(r"\.\./\.\./(?:issues|pulls)(?:[/?#]|$)")
DEFINITION_RE = re.compile(
    r"^ {0,3}\[(?!\^)[^\]]+\]:\s*<?([^\s>]+)>?"
    r"(?:\s+(?:\"[^\"]*\"|'[^']*'|\([^)]*\)))?\s*$"
)
LIST_ITEM_RE = re.compile(r" {0,3}(?:[-*+]|\d+[.)])\s")
SEPARATOR_CELL_RE = re.compile(r":?-+:?")
DASH = "—"

PROJECT_HEADINGS = (
    "What it proves",
    "Quick start",
    "The mathematics",
    "The proof in Lean",
    "Axioms",
    "Statement fidelity",
    "Build and test",
    "References",
)
REQUIRED_SUBHEADINGS = {
    "The mathematics": "What it rests on",
    "The proof in Lean": "From math to Lean",
}
ROOT_HEADINGS = (
    "Proofs",
    "Audits",
    "Quick Reference",
    "Development Setup",
    "Architectural Decisions",
    "License",
)
CI_BADGE = (
    "https://github.com/brujack/math-proofs/actions/workflows/{p}.yml"
    "/badge.svg?event=pull_request"
)
TABLE_COLUMNS = ["Step", "Mathematics", "Lean"]
ROOT_COLUMNS = ["Project", "Theorem", "CI"]
AUDIT_COLUMNS = ["Audit", "Proof", "Verdict"]
# Each audit family's row links its page on the published audit site (gh-pages).
SITE_URL = "https://brujack.github.io/math-proofs/"
AUDIT_LINK_RE = re.compile(re.escape(SITE_URL) + r"([a-z0-9][a-z0-9-]*)/")


# Exactly one backticked `<path>.lean:<dotted identifier>`; an identifier starts
# with a Unicode letter or `_`.
CELL_RE = re.compile(r"^`([^`:\s]+\.lean):([^\W\d][\w']*(?:\.[^\W\d][\w']*)*)`$")
PROJECT_LINK_RE = re.compile(r"([^/]+)/README\.md")
# A module name: dotted components, each of word characters or guillemet-escaped.
MODULE_NAME = r"(?:[\w.']|\u00ab[^\u00bb]*\u00bb)+"
FIRST_COMPONENT_RE = re.compile(r"(?:[\w']|\u00ab[^\u00bb]*\u00bb)+")
# After `import`, `all` and a modifier Lean needs no space before a guillemet-escaped
# name: `import\u00abEuclid\u00bb` is a valid import.
GAP = r"(?:\s+|(?=\u00ab))"
# One header command: `module`, `prelude` or an import; several may share a line. A
# module name must end at whitespace or end of file, so a name followed by any other
# character (one `\w` does not cover included) is not parsed.
HEADER_COMMAND_RE = re.compile(
    r"\s*(?:(?:module|prelude)(?![\w.'])"
    r"|(?:(?:public|meta|private)\s+)*import" + GAP + r"(?:all" + GAP + ")?"
    "(" + MODULE_NAME + r")(?=\s|\Z))"
)
# What begins an import command, whether or not it parses as one.
IMPORT_START_RE = re.compile(r"(?:(?:public|meta|private)\s+)*import(?![\w.'])")


# --- naming and project list -----------------------------------------------


def lib_name(project: str) -> str:
    """UpperCamelCase library of a kebab-case project: `fermat-little` -> `FermatLittle`."""
    return "".join(part.capitalize() for part in project.split("-"))


class InputError(Exception):
    """A repository file is unreadable or malformed; `main` reports it as exit 2."""


CHALLENGE_SUFFIX = "Challenge"


def has_challenge_suffix(lib: str) -> bool:
    """True for `<X>Challenge`; the bare name `Challenge` has no stem, so it is not."""
    return lib.endswith(CHALLENGE_SUFFIX) and len(lib) > len(CHALLENGE_SUFFIX)


def challenge_names(libs: list[tuple[str, str]]) -> frozenset[str]:
    """The challenge libraries: `<X>Challenge` is one exactly when a library named
    `<X>` is declared, whatever its srcDir, so a misplaced challenge library gets
    R1's srcDir finding. Any other `<X>Challenge` is a project library (R18)."""
    declared = {lib for lib, _ in libs}
    return frozenset(
        lib
        for lib in declared
        if has_challenge_suffix(lib) and lib.removesuffix(CHALLENGE_SUFFIX) in declared
    )


def split_libs(
    libs: list[tuple[str, str]],
) -> tuple[list[tuple[str, str]], list[tuple[str, str]]]:
    """`(project libraries, challenge libraries)`, each in declaration order."""
    challenges = challenge_names(libs)
    return (
        [entry for entry in libs if entry[0] not in challenges],
        [entry for entry in libs if entry[0] in challenges],
    )


def project_libs(libs: list[tuple[str, str]]) -> list[tuple[str, str]]:
    """The libraries that are not challenge libraries, in declaration order."""
    return split_libs(libs)[0]


def _entries(data: object, key: str, what: str, file: str) -> list[dict[str, object]]:
    """The table entries under `key`, each required to be a table holding a `name`."""
    if not isinstance(data, dict):
        raise InputError(f"{file}: top level is not an object")
    entries = data.get(key, [])
    if not isinstance(entries, list) or not all(
        isinstance(entry, dict) and isinstance(entry.get("name"), str)
        for entry in entries
    ):
        raise InputError(f"{file}: {what} entry has no name")
    return entries


def _lakefile(root: Path) -> dict[str, object]:
    """The parsed `lakefile.toml`; empty when absent."""
    try:
        with (root / "lakefile.toml").open("rb") as handle:
            return tomllib.load(handle)
    except FileNotFoundError:
        return {}
    except (OSError, ValueError) as err:
        raise InputError(f"lakefile.toml: {err}") from err


def declared_libs(root: Path) -> list[tuple[str, str]]:
    """`(lib, srcDir)` for each `[[lean_lib]]`; Lake's default srcDir is `.`."""
    libs = []
    for entry in _entries(_lakefile(root), "lean_lib", "[[lean_lib]]", "lakefile.toml"):
        src = entry.get("srcDir", ".")
        if not isinstance(src, str):
            raise InputError("lakefile.toml: srcDir is not a string")
        libs.append((str(entry["name"]), src))
    return libs


def default_targets(root: Path) -> list[str]:
    """The lakefile's `defaultTargets`; empty when the key is absent."""
    targets = _lakefile(root).get("defaultTargets", [])
    if not isinstance(targets, list) or not all(isinstance(t, str) for t in targets):
        raise InputError("lakefile.toml: defaultTargets is not a list of names")
    return targets


def _target_findings(root: Path, libs: list[tuple[str, str]]) -> list[str]:
    """`make build` with no LIB builds the default targets; Lake warns when there
    are none and `--wfail` turns that into a failure, so they must be exactly the
    declared project libraries: a challenge library is never a default target."""
    projects, challenge_pairs = split_libs(libs)
    declared = [lib for lib, _ in projects]
    challenges = {lib for lib, _ in challenge_pairs}
    targets = default_targets(root)
    findings = [
        f"lakefile.toml: defaultTargets is missing library {lib}"
        for lib in declared
        if lib not in targets
    ]
    findings += [
        f"lakefile.toml: defaultTargets names challenge library {name}"
        for name in targets
        if name in challenges
    ]
    findings += [
        f"lakefile.toml: defaultTargets names {name}, which is not a declared library"
        for name in targets
        if name not in declared and name not in challenges
    ]
    return findings


def manifest_has_mathlib(root: Path) -> bool:
    """True when `lake-manifest.json` lists a package named `mathlib`."""
    try:
        text = (root / "lake-manifest.json").read_text(encoding="utf-8")
        data = json.loads(text)
    except FileNotFoundError:
        return False
    except (OSError, ValueError) as err:
        raise InputError(f"lake-manifest.json: {err}") from err
    packages = _entries(data, "packages", "package", "lake-manifest.json")
    return any(pkg["name"] == "mathlib" for pkg in packages)


def valid_projects(libs: list[tuple[str, str]]) -> list[str]:
    """The srcDirs of libraries whose srcDir is a kebab-case project directory
    with `lib` as its UpperCamelCase; the srcDir, not the lib, names the project."""
    return sorted(src for lib, src in project_libs(libs) if _valid_lib(lib, src))


def _valid_lib(lib: str, src: str) -> bool:
    return PROJECT_RE.fullmatch(src) is not None and lib_name(src) == lib


RESERVED_LIBS = frozenset({"Init", "Std", "Lean", "Lake", "Mathlib"})
IDENTIFIER_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
MATHLIB_REV_RE = re.compile(r"[0-9a-f]{40}")
# Not part of a library, so never compiled by `lake build` of one; exempt from the
# orphan rule: the fixtures hold deliberate probes, CheckProofs.lean is the gate's own and
# ExportCheck.lean is the external audit's export checker, compiled by `make audit`.
# Exact paths, so any other new .lean file under scripts/ is still refused.
ORPHAN_EXEMPT_PREFIX = "tests/fixtures/"
ORPHAN_EXEMPT_FILES = frozenset(
    {"scripts/CheckProofs.lean", "scripts/ExportCheck.lean"}
)
# An external audit's sanity file is checked by `make audit` (C4), never by a library
# build. Exactly one directory level between `audits/` and the file.
ORPHAN_EXEMPT_GLOB = "audits/*/Sanity.lean"
# A challenge of an audit's own (R34): exempt only when its family's audit.json names it.
AUDIT_CHALLENGE_GLOB = "audits/*/*.lean"
# What R17 refuses through Lean's parser, which never reads an audit challenge, so a raw
# text match refuses them there. `sorry` is the one word such a file may hold.
CHALLENGE_EXTRA_RE = re.compile(
    LEFT_EDGE + r"(?:admit|axiom|example|unsafe|prelude)(?!\w)"
)


def _lib_findings(
    libs: list[tuple[str, str]], entries: list[dict[str, object]]
) -> list[str]:
    """Reserved library names (a library named `Lean` would shadow the toolchain's)
    and the exact `globs` that make Lake compile every module under `<Lib>.*`; a
    challenge library is exempt from the globs rule (it may declare none)."""
    challenges = challenge_names(libs)
    findings = [
        f"lakefile.toml: library name {lib} is reserved"
        for lib, _ in libs
        if lib in RESERVED_LIBS
    ]
    findings += [
        f'lakefile.toml: library {entry["name"]} must declare globs = ["{entry["name"]}.*"]'
        for entry in entries
        if entry["name"] not in challenges
        and entry.get("globs") != [f"{entry['name']}.*"]
    ]
    return findings


def _challenge_entry_findings(
    entry: dict[str, object], project_srcs: dict[str, str]
) -> list[str]:
    """R1 for one challenge library: its project library exists, its srcDir is
    `<project>/challenge` and it declares no globs."""
    name = str(entry["name"])
    stem = name.removesuffix(CHALLENGE_SUFFIX)
    if stem not in project_srcs:
        return [
            f"lakefile.toml: challenge library {name} has no project library {stem}"
        ]
    expected = f"{project_srcs[stem]}/challenge"
    if entry.get("srcDir", ".") != expected or "globs" in entry:
        return [
            (
                f"lakefile.toml: challenge library {name} must declare "
                f'srcDir = "{expected}" and no globs'
            )
        ]
    return []


def _challenge_findings(
    libs: list[tuple[str, str]], entries: list[dict[str, object]]
) -> list[str]:
    """Every project library has a `<Lib>Challenge` library at
    `<project>/challenge` without `globs`, and every challenge library belongs to a
    project library. A project library named `<X>Challenge` gets the R18 finding
    only: it would otherwise need a `<X>ChallengeChallenge` and look like a challenge
    library."""
    projects, _ = split_libs(libs)
    challenges = challenge_names(libs)
    project_srcs = dict(projects)
    declared = {str(entry["name"]) for entry in entries}
    findings = []
    for lib, src in projects:
        if not _valid_lib(lib, src):
            continue
        if has_challenge_suffix(lib):
            findings.append(
                f"lakefile.toml: library {lib} (srcDir {src}): a project library "
                f"name may not end in {CHALLENGE_SUFFIX}"
            )
        elif f"{lib}{CHALLENGE_SUFFIX}" not in declared:
            findings.append(
                f"lakefile.toml: project {lib} has no challenge library "
                f"{lib}{CHALLENGE_SUFFIX}"
            )
    for entry in entries:
        if entry["name"] in challenges:
            findings += _challenge_entry_findings(entry, project_srcs)
    return findings


LAKEFILE_KEYS = frozenset(
    {"name", "defaultTargets", "leanOptions", "require", "lean_lib"}
)
LAKEFILE_LIB_KEYS = frozenset({"name", "srcDir", "globs", "leanOptions"})


def _lakefile_key_findings(root: Path) -> list[str]:
    """R5: the lakefile's keys are an allow-list. A key Lake reads and this checker
    does not model (a package-level `srcDir`, a library's `roots`) would change which
    files are built without changing any rule's input."""
    data = _lakefile(root)
    findings = [
        f"lakefile.toml: key {key} is not allowed"
        for key in data
        if key not in LAKEFILE_KEYS
    ]
    for entry in _entries(data, "lean_lib", "[[lean_lib]]", "lakefile.toml"):
        findings += [
            f"lakefile.toml: library {entry['name']} key {key} is not allowed"
            for key in entry
            if key not in LAKEFILE_LIB_KEYS
        ]
    return findings


COMPARATOR_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
CHALLENGE_IMPORT_ROOTS = frozenset({"Init", "Std", "Lean", "Mathlib"})


class _DuplicateKeyError(ValueError):
    """A JSON object names one key twice; Lean's parser refuses it, Python keeps the last."""

    def __init__(self, key: str) -> None:
        super().__init__(key)
        self.key = key


def _no_duplicate_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    seen: dict[str, object] = {}
    for key, value in pairs:
        if key in seen:
            raise _DuplicateKeyError(key)
        seen[key] = value
    return seen


def _load_json_object(
    root: Path, where: str
) -> tuple[dict[str, object] | None, list[str]]:
    """The JSON object in `root/where`, or `(None, findings)` when the file is a
    symlink, missing, has a duplicate key, is not valid JSON (a nesting deep enough to
    overflow the parser counts) or is not an object."""
    if _symlink_in_path(root, where):
        return None, [f"{where}: must be a regular file, not a symlink"]
    try:
        data = json.loads(
            (root / where).read_text(encoding="utf-8"),
            object_pairs_hook=_no_duplicate_keys,
        )
    except FileNotFoundError:
        return None, [f"{where}: missing"]
    except _DuplicateKeyError as err:
        return None, [f"{where}: duplicate key {err.key}"]
    except RecursionError:
        return None, [f"{where}: is not valid JSON: nested too deeply"]
    except (OSError, ValueError) as err:
        return None, [f"{where}: is not valid JSON: {err}"]
    if not isinstance(data, dict):
        return None, [f"{where}: is not a JSON object"]
    return data, []


def _comparator_findings(root: Path, project: str, lib: str) -> list[str]:
    """R4: `<project>/comparator.json` has exactly the reviewed shape: the module
    names of the project, a non-empty list of distinct theorem names, no
    definitions, the three standard axioms in order and no other key."""
    where = f"{project}/comparator.json"
    data, problems = _load_json_object(root, where)
    if data is None:
        return problems
    names = data.get("theorem_names")
    expected: dict[str, tuple[bool, str]] = {
        "challenge_module": (
            data.get("challenge_module") == f"{lib}Challenge",
            f'must be "{lib}Challenge"',
        ),
        "solution_module": (data.get("solution_module") == lib, f'must be "{lib}"'),
        "theorem_names": (
            isinstance(names, list)
            and bool(names)
            and all(isinstance(name, str) for name in names)
            and len(set(names)) == len(names),
            "must be a non-empty list of distinct strings",
        ),
        "definition_names": (
            data.get("definition_names") == [],
            "must be exactly []",
        ),
        "permitted_axioms": (
            data.get("permitted_axioms") == COMPARATOR_AXIOMS,
            "must be exactly " + json.dumps(COMPARATOR_AXIOMS),
        ),
    }
    findings = [
        f"{where}: {key} {reason}" for key, (ok, reason) in expected.items() if not ok
    ]
    return findings + [
        f"{where}: key {key} is not allowed" for key in data if key not in expected
    ]


# An ASCII Lean dotted name (a subset: `pow_le_pow_left₀`, `List.get!` and `«…»` names are
# refused, fail closed): the one grammar for a forbidden constant and its module, so every
# entry stage 1 accepts is one `check-proofs.sh` can pass on as two words.
LEAN_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")


def _forbidden_load(root: Path, project: str) -> tuple[dict[str, str], list[str]]:
    """R4: `<project>/forbidden.json` is an object with exactly the key `forbidden`,
    whose value maps Lean constant names to Lean module names (it may be empty).
    Returns the table, empty when there are findings, and the findings."""
    where = "forbidden.json" if project == "." else f"{project}/forbidden.json"
    data, findings = _load_json_object(root, where)
    if data is None:
        return {}, findings
    findings = [] if "forbidden" in data else [f"{where}: key forbidden is missing"]
    findings += [
        f"{where}: key {key} is not allowed" for key in data if key != "forbidden"
    ]
    if "forbidden" not in data:
        return {}, findings
    table = data["forbidden"]
    if not isinstance(table, dict):
        findings.append(
            f"{where}: forbidden must be an object mapping names to modules"
        )
        return {}, findings
    entries: dict[str, str] = {}
    for name, module in table.items():
        shown = json.dumps(name)
        if not isinstance(module, str):
            findings.append(
                f"{where}: forbidden entry {shown}: module must be a string"
            )
        elif LEAN_NAME_RE.fullmatch(name) is None:
            findings.append(
                f"{where}: forbidden entry {shown}: name is not an ASCII Lean name"
            )
        elif LEAN_NAME_RE.fullmatch(module) is None:
            findings.append(
                f"{where}: forbidden entry {shown}: module {json.dumps(module)} "
                "is not an ASCII Lean name"
            )
        else:
            entries[name] = module
    return (entries if not findings else {}), findings


def _forbidden_findings(root: Path, project: str) -> list[str]:
    return _forbidden_load(root, project)[1]


def _challenge_import_findings(root: Path, path: str) -> list[str]:
    """R3: every header import of a challenge file names Init, Std, Lean or Mathlib,
    in any module-system form."""
    try:
        text = (root / path).read_bytes().decode("utf-8")
    except UnicodeDecodeError:
        return [f"{path}: cannot be scanned for imports: not valid UTF-8"]
    except OSError as err:
        return [f"{path}: cannot read to scan for imports: {err}"]
    imports, stuck = _read_header(text)
    findings = [
        f"{path}:{line}: challenge imports {module}; "
        "only Init, Std, Lean and Mathlib may be imported"
        for module, line in imports
        if _first_component(module) not in CHALLENGE_IMPORT_ROOTS
    ]
    if stuck is not None:
        # Fail closed: an import the reader cannot parse could hide any module.
        findings.append(f"{path}:{stuck}: challenge header line not understood")
    return findings


def _challenge_pairs(
    libs: list[tuple[str, str]], entries: list[dict[str, object]]
) -> list[tuple[str, str]]:
    """`(lib, project)` for each valid project library whose challenge library is
    declared as R1 requires; any other shape already has an R1 or R18 finding, and
    its challenge file and comparator.json would only repeat it."""
    projects, _ = split_libs(libs)
    project_srcs = dict(projects)
    by_name = {str(entry["name"]): entry for entry in entries}
    return [
        (lib, src)
        for lib, src in projects
        if _valid_lib(lib, src)
        and not has_challenge_suffix(lib)
        and f"{lib}{CHALLENGE_SUFFIX}" in by_name
        and not _challenge_entry_findings(
            by_name[f"{lib}{CHALLENGE_SUFFIX}"], project_srcs
        )
    ]


def _tracked_as_symlink(root: Path, path: str) -> bool:
    """Whether git's index records `path` with mode 120000, which a checkout with
    `core.symlinks=false` shows as a regular file."""
    listing = _git_ls_files(root, ["-s", "-z", "--", f":(literal){path}"])
    return any(rec.startswith(b"120000 ") for rec in listing.split(b"\0"))


def _symlink_in_path(root: Path, path: str) -> bool:
    """Whether the file is tracked as a link or it or any directory above it, below
    `root`, is a symlink in the working tree."""
    if _tracked_as_symlink(root, path):
        return True
    walked = root
    for part in path.split("/"):
        walked = walked / part
        if walked.is_symlink():
            return True
    return False


def _challenge_file_findings(
    root: Path, libs: list[tuple[str, str]], entries: list[dict[str, object]]
) -> list[str]:
    """R3 and R4 for every project that has its challenge library."""
    tracked = set(_tracked_lean_files(root))
    findings = []
    for lib, project in _challenge_pairs(libs, entries):
        path = f"{project}/challenge/{lib}{CHALLENGE_SUFFIX}.lean"
        if _symlink_in_path(root, path):
            findings.append(f"{path}: must be a regular file, not a symlink")
        elif path in tracked:
            findings += _challenge_import_findings(root, path)
        else:
            findings.append(f"{path}: missing")
        findings += _comparator_findings(root, project, lib)
        findings += _forbidden_findings(root, project)
    return findings


_PIN_FINDINGS = frozenset(
    {
        "lakefile.toml: only the pinned mathlib requirement is allowed",
        "lake-manifest.json: mathlib entry does not match the pinned requirement",
    }
)


def _core_only(root: Path) -> bool:
    """A project that requires nothing and whose manifest lists no package (the fidelity
    fixture): no code beyond the toolchain enters its build, so the mathlib pin has nothing
    to pin. Anything else, even an empty `[[require]]` with a listed package, is not."""
    if _lakefile(root).get("require", []) != []:
        return False
    try:
        data = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return False
    return isinstance(data, dict) and data.get("packages") == []


def challenge_preflight_findings(root: Path, lib: str) -> list[str]:
    """Every stage-1 structural finding (the lakefile and manifest allow-lists, R1, R2, R5,
    R18, C1's library, orphan, identifier and token rules), with R3, R4 and R7 for the one
    project `lib`; the README, CLAUDE.md and workflow rules are left out. The fidelity gate
    runs this before it builds or runs anything of the project: a key such as `roots` on the
    challenge library would otherwise have `lake build` compile a file nobody reviewed."""
    libs = declared_libs(root)
    if lib not in {name for name, _ in project_libs(libs)}:
        raise InputError(f"--challenge-preflight {lib} is not a project library")
    entries = _entries(_lakefile(root), "lean_lib", "[[lean_lib]]", "lakefile.toml")
    own = _challenge_file_findings(
        root,
        [(n, src) for n, src in libs if n in (lib, f"{lib}{CHALLENGE_SUFFIX}")],
        entries,
    )
    findings = (
        _srcdir_findings(libs)
        + _target_findings(root, libs)
        + check_structure(root, libs, challenge_files=own)
    )
    if _core_only(root):
        findings = [f for f in findings if f not in _PIN_FINDINGS]
    return findings


def _git_ls_files(root: Path, args: list[str]) -> bytes:
    """Stdout of `git ls-files <args>` in `root`, without the repository variables a
    hook exports; a root that is not a git repository is a usage error."""
    env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
    try:
        done = subprocess.run(
            ["git", "-C", str(root), "ls-files", *args],
            env=env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            check=False,
        )
    except OSError as err:
        raise InputError(f"cannot run git: {err}") from err
    if done.returncode != 0:
        detail = done.stderr.decode("utf-8", "replace").strip()
        raise InputError(f"git ls-files failed in {root}: {detail}")
    return done.stdout


def _tracked_lean_files(root: Path) -> list[str]:
    """`git ls-files '*.lean'` of `root`."""
    listing = _git_ls_files(root, ["-z", "--", "*.lean"])
    return [os.fsdecode(p) for p in listing.split(b"\0") if p]


def _printable(path: str) -> str:
    """`path` with undecodable bytes shown as `\\udcXX` escapes, so a finding about a
    non-UTF-8 filename can be printed."""
    return path.encode("utf-8", "backslashreplace").decode("utf-8")


def _in_library(path: str, lib: str, src: str, challenges: frozenset[str]) -> bool:
    # srcDir "." is already a layout finding (`_valid_lib`), so it needs no case here.
    base = f"{src}/"
    if lib in challenges:
        # A challenge library's only module is its root file (R18).
        return path == f"{base}{lib}.lean"
    return path == f"{base}{lib}.lean" or path.startswith(f"{base}{lib}/")


def _module_dir_findings(root: Path, libs: list[tuple[str, str]]) -> list[str]:
    """`globs = ["<Lib>.*"]` makes Lake fail when `<srcDir>/<Lib>/` does not exist
    and git cannot track an empty directory, so each library needs a tracked module
    under it."""
    tracked = _tracked_lean_files(root)
    return [
        f"lakefile.toml: library {lib} needs at least one module under {src}/{lib}/; "
        f'globs = ["{lib}.*"] requires the directory'
        for lib, src in libs
        if not any(path.startswith(f"{src}/{lib}/") for path in tracked)
    ]


def _plain_identifier_findings(root: Path, libs: list[tuple[str, str]]) -> list[str]:
    """Lake takes a module's name from its path, so a tracked `.lean` file of a
    library whose path (below the srcDir, `.lean` dropped) has a component that is
    not a plain Lean identifier is refused: a newline or space in a directory name
    can hide a module from any line- or word-split listing. Only `<srcDir>/<Lib>.lean`
    and `<srcDir>/<Lib>/` are examined; the project's README.md and CLAUDE.md are
    not modules."""
    findings = []
    challenges = challenge_names(libs)
    for path in _tracked_lean_files(root):
        for lib, src in libs:
            if not _in_library(path, lib, src, challenges):
                continue
            parts = path.removeprefix(f"{src}/").removesuffix(".lean").split("/")
            if not all(IDENTIFIER_RE.fullmatch(part) for part in parts):
                findings.append(
                    f"{path!r}: path component is not a plain Lean identifier"
                )
            break
    return findings


def _matches_segments(path: str, glob: str) -> bool:
    """`fnmatch`'s `*` crosses `/`, so the segment count is checked as well."""
    return path.count("/") == glob.count("/") and fnmatch.fnmatchcase(path, glob)


def _is_audit_sanity(path: str) -> bool:
    return _matches_segments(path, ORPHAN_EXEMPT_GLOB)


def _read_audit(root: Path, audit: str) -> object:
    """The parsed `audit.json`; raises `OSError` or `ValueError`."""
    return json.loads((root / audit).read_text(encoding="utf-8"))


def _names_challenge(data: object, path: str) -> bool:
    comparators = data.get("comparators") if isinstance(data, dict) else None
    return isinstance(comparators, list) and any(
        isinstance(entry, dict)
        and entry.get("challenge") == path
        and entry.get("challenge_source") == "audits"
        for entry in comparators
    )


def _is_audit_challenge(root: Path, path: str) -> bool:
    """A file its family's `audit.json` names, with no link to either of them."""
    if not _matches_segments(path, AUDIT_CHALLENGE_GLOB) or _is_audit_sanity(path):
        return False
    audit = f"{path.rsplit('/', 1)[0]}/audit.json"
    if _symlink_in_path(root, path) or _symlink_in_path(root, audit):
        return False
    try:
        data = _read_audit(root, audit)
    except (OSError, ValueError):
        return False  # not exempt, so the orphan rule reports the file
    return _names_challenge(data, path)


def _orphan_findings(root: Path, libs: list[tuple[str, str]]) -> list[str]:
    challenges = challenge_names(libs)
    return [
        f"{_printable(path)}: .lean file outside every library; it would never be "
        "compiled or checked"
        for path in _tracked_lean_files(root)
        if not path.startswith(ORPHAN_EXEMPT_PREFIX)
        and path not in ORPHAN_EXEMPT_FILES
        and not _is_audit_sanity(path)
        and not _is_audit_challenge(root, path)
        and not any(_in_library(path, lib, src, challenges) for lib, src in libs)
    ]


def _token_name(hit: re.Match[str]) -> str:
    """The token as reported, whitespace normalised: `native\\n:=` is `native :=`
    and `+ native` is `+native`."""
    word = "".join(hit.group(0).split())
    return "native :=" if word == "native:=" else word


def _library_files(root: Path, libs: list[tuple[str, str]]) -> list[str]:
    """Tracked `.lean` files inside a library, never one under `tests/fixtures/`: a
    library with an invalid `srcDir` there is a layout finding, not a scan target."""
    challenges = challenge_names(libs)
    return [
        path
        for path in _tracked_lean_files(root)
        if not path.startswith(ORPHAN_EXEMPT_PREFIX)
        and any(_in_library(path, lib, src, challenges) for lib, src in libs)
    ]


def _token_findings(
    root: Path, path: str, patterns: tuple[re.Pattern[str], ...] = (FORBIDDEN_RE,)
) -> list[str]:
    shown = _printable(path)
    try:
        text = (root / path).read_bytes().decode("utf-8")
    except UnicodeDecodeError:
        return [f"{shown}: cannot be scanned for forbidden tokens: not valid UTF-8"]
    except OSError as err:
        return [f"{shown}: cannot read to scan for forbidden tokens: {err}"]
    breaks = [at for at, char in enumerate(text) if char == "\n"]
    return [
        f"{shown}:{bisect.bisect_left(breaks, hit.start()) + 1}: forbidden token "
        f"{_token_name(hit)}"
        for pattern in patterns
        for hit in pattern.finditer(text)
    ]


def _audit_sanity_files(root: Path) -> list[str]:
    return [path for path in _tracked_lean_files(root) if _is_audit_sanity(path)]


def _audit_challenge_files(root: Path) -> list[str]:
    return [p for p in _tracked_lean_files(root) if _is_audit_challenge(root, p)]


def _token_scan(root: Path, libs: list[tuple[str, str]]) -> list[str]:
    """Forbidden tokens in every library file, audit `Sanity.lean` and audit
    challenge: an orphan exemption must not take a file out of the scan."""
    scanned = [
        finding
        for path in _library_files(root, libs) + _audit_sanity_files(root)
        for finding in _token_findings(root, path)
    ]
    return scanned + [
        finding
        for path in _audit_challenge_files(root)
        for finding in _token_findings(root, path, (FORBIDDEN_RE, CHALLENGE_EXTRA_RE))
    ]


def _sanity_reference_findings(root: Path) -> list[str]:
    """Each tracked `audits/<family>/Sanity.lean` is named by that family's
    `audit.json` `sanity` field; an absent, unparsable or non-matching one is a finding."""
    findings = []
    for path in _audit_sanity_files(root):
        shown = _printable(path)
        audit = path.removesuffix("Sanity.lean") + "audit.json"
        try:
            data = _read_audit(root, audit)
        except (OSError, ValueError) as err:
            findings.append(
                f"{shown}: cannot read {_printable(audit)} to confirm it: {err}"
            )
            continue
        if not isinstance(data, dict) or data.get("sanity") != path:
            findings.append(
                f"{shown}: not named by the `sanity` field of {_printable(audit)}"
            )
    return findings


MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
DEPENDENCY_OWNERS = frozenset({"leanprover-community", "leanprover"})
# A GitHub repository name; the first character excludes `.` and `..`.
REPO_SEGMENT_RE = re.compile(r"[A-Za-z0-9_-][A-Za-z0-9_.-]*")
MANIFEST_KEYS = frozenset(
    {"fixedToolchain", "lakeDir", "name", "packages", "packagesDir", "version"}
)
VOIDS_FILE = "audits/void-results.json"
REASONS_FILE = "audits/rejudge-reasons.json"
# The reviewed lists of the away audit results, each with the key of its entries.
AUDIT_LISTS = {VOIDS_FILE: "voids", REASONS_FILE: "reasons"}
RECORDED_RESULT_RE = re.compile(r"[0-9]{8}T[0-9]{6}Z-[A-Za-z0-9_.]+", re.ASCII)
RUNNER_BLOB_RE = re.compile(r"[0-9a-f]{40}", re.ASCII)


def _is_result(value: object) -> bool:
    return isinstance(value, str) and RECORDED_RESULT_RE.fullmatch(value) is not None


def _is_family(value: object) -> bool:
    return isinstance(value, str) and bool(value)


def _void_entry_ok(entry: dict[str, object]) -> bool:
    """A result, named with its family, or a runner's script blob."""
    by_result = "result" in entry
    named = {"result", "family"} if by_result else {"runner_blob"}
    if entry.keys() - {"clears_fail"} != named | {"reason"}:
        return False
    if not isinstance(entry.get("clears_fail", False), bool):
        return False
    if by_result:
        return _is_result(entry["result"]) and _is_family(entry["family"])
    blob = entry["runner_blob"]
    return isinstance(blob, str) and RUNNER_BLOB_RE.fullmatch(blob) is not None


def _reason_entry_ok(entry: dict[str, object]) -> bool:
    """An approval of one result's one rejudgment to one status."""
    number = entry.get("judgment")
    return (
        entry.keys() == {"family", "result", "judgment", "to", "reason"}
        and _is_family(entry["family"])
        and _is_result(entry["result"])
        and type(number) is int
        and number >= 1
        and entry["to"] in ("pass", "error")
    )


def _audit_entry_ok(rel: str, entry: object) -> bool:
    if not isinstance(entry, dict):
        return False
    reason = entry.get("reason")
    if not isinstance(reason, str) or not reason.strip():
        return False
    return _void_entry_ok(entry) if rel == VOIDS_FILE else _reason_entry_ok(entry)


def audit_list_findings(rel: str, data: object) -> list[str]:
    """Why `data` is not the reviewed list `rel`, which `AUDIT_LISTS` names."""
    key = AUDIT_LISTS[rel]
    if not (
        isinstance(data, dict)
        and data.keys() == {"version", key}
        and type(data["version"]) is int
        and data["version"] == 1
        and isinstance(data[key], list)
    ):
        return [f"{rel}: not an object of `version` 1 and the list `{key}`"]
    return [
        f"{rel}: entry {at} of `{key}` is not well formed"
        for at, entry in enumerate(data[key])
        if not _audit_entry_ok(rel, entry)
    ]


def _unique_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    found = dict(pairs)
    if len(found) != len(pairs):
        raise ValueError("a duplicate key")
    return found


def _finite(text: str) -> float:
    value = float(text)
    if not math.isfinite(value):
        raise ValueError(f"{text} is not a finite number")
    return value


def strict_json(data: bytes | str) -> object:
    """JSON with no duplicate key, `NaN` or infinite number; `ValueError` otherwise."""
    return json.loads(
        data,
        object_pairs_hook=_unique_keys,
        parse_constant=_finite,
        parse_float=_finite,
    )


def _reviewed_file_findings(
    root: Path, rel: str, judge: Callable[[object], list[str]]
) -> list[str]:
    """What is wrong with the reviewed JSON file `rel`: with the file, or by `judge`."""
    if _symlink_in_path(root, rel):
        return [f"{rel} is a symlink"]
    try:
        data = strict_json((root / rel).read_bytes())
    except (OSError, ValueError, RecursionError) as err:
        return [f"{rel}: cannot be read: {err}"]
    return judge(data)


def _audit_list_file_findings(root: Path) -> list[str]:
    findings = []
    for rel in AUDIT_LISTS:
        if (root / rel).exists() or (root / rel).is_symlink():
            judge = functools.partial(audit_list_findings, rel)
            findings += _reviewed_file_findings(root, rel, judge)
    return findings


KNOWN_BAD_FILE, KNOWN_BAD_PREFIX = "audits/known-bad.json", "known-bad-"


def _known_bad_findings(root: Path) -> list[str]:
    """`audits/known-bad.json` describes exactly the `known-bad-*` families."""
    path, families = root / KNOWN_BAD_FILE, audit_families(root)
    specimens = [f for f in families if f.startswith(KNOWN_BAD_PREFIX)]
    if not (path.exists() or path.is_symlink() or specimens):
        return []
    # not at the top: the worker and the build gates use this file alone
    from scripts import known_bad

    def judge(data: object) -> list[str]:
        return known_bad.findings(data, families)

    return _reviewed_file_findings(root, KNOWN_BAD_FILE, judge)


ENTRY_KEYS = frozenset(
    {
        "name",
        "type",
        "url",
        "rev",
        "inputRev",
        "scope",
        "subDir",
        "manifestFile",
        "inherited",
        "configFile",
    }
)
CONFIG_FILES = frozenset({"lakefile.lean", "lakefile.toml"})


def _pinned_rev(root: Path) -> str | None:
    """The lakefile's mathlib `rev` when its `[[require]]` is exactly the pinned
    mathlib, else None. A missing lakefile has no require, so it fails closed."""
    requires = _lakefile(root).get("require", [])
    if not isinstance(requires, list) or len(requires) != 1:
        return None
    require = requires[0]
    if not isinstance(require, dict) or set(require) != {"name", "scope", "rev"}:
        return None
    rev = require.get("rev")
    if (
        require.get("name") != "mathlib"
        or require.get("scope") != "leanprover-community"
        or not isinstance(rev, str)
        or MATHLIB_REV_RE.fullmatch(rev) is None
    ):
        return None
    return rev


def _require_findings(root: Path) -> list[str]:
    """Only the pinned mathlib may be required, and the manifest may hold no package
    but mathlib's own dependencies; any other source would put unreviewed code into
    the proof build."""
    rev = _pinned_rev(root)
    findings = []
    if rev is None:
        findings.append("lakefile.toml: only the pinned mathlib requirement is allowed")
    return findings + _manifest_findings(root, rev)


def _url_ok(url: object) -> bool:
    """`https://github.com/<owner>/<repo>` with an allowed owner and nothing else:
    no userinfo, port, query, fragment, `..` or extra path segment."""
    if not isinstance(url, str):
        return False
    try:
        parts = urlsplit(url)
    except ValueError:
        return False
    segments = parts.path.split("/")
    # `urlsplit` silently drops tabs and newlines and lower-cases the scheme, so the
    # URL Lake would fetch could differ from the one checked: demand the exact string.
    return (
        url == f"https://github.com/{'/'.join(segments[1:])}"
        and parts.scheme == "https"
        and parts.netloc == "github.com"
        and not parts.query
        and not parts.fragment
        and len(segments) == 3
        and segments[0] == ""
        and segments[1] in DEPENDENCY_OWNERS
        and REPO_SEGMENT_RE.fullmatch(segments[2]) is not None
    )


def _entry_ok(pkg: dict[str, object]) -> bool:
    """The layout Lake writes for a git package, with no field Lake could read
    as a path or a different source."""
    return (
        set(pkg) == ENTRY_KEYS
        and pkg["type"] == "git"
        and pkg["subDir"] is None
        and pkg["manifestFile"] == "lake-manifest.json"
        and isinstance(pkg["configFile"], str)
        and pkg["configFile"] in CONFIG_FILES
        and _url_ok(pkg["url"])
    )


def _mathlib_matches(pkg: dict[str, object], rev: str | None) -> bool:
    return (
        rev is not None
        and _entry_ok(pkg)
        and pkg["url"] == MATHLIB_URL
        and pkg["rev"] == rev
        and pkg["inputRev"] == rev
        and pkg["inherited"] is False
    )


def _top_level_ok(data: object) -> bool:
    return (
        isinstance(data, dict)
        and set(data) == MANIFEST_KEYS
        and data["lakeDir"] == ".lake"
        and data["packagesDir"] == ".lake/packages"
    )


def _manifest_findings(root: Path, rev: str | None) -> list[str]:
    """The manifest is an allow-list: Lake's top-level layout, every entry a git
    package of mathlib's own organizations, mathlib itself matching the lakefile's
    pin and every other entry inherited."""
    try:
        data = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    except FileNotFoundError:
        return ["lake-manifest.json: top-level fields do not match the expected layout"]
    except (OSError, ValueError) as err:
        raise InputError(f"lake-manifest.json: {err}") from err
    findings = []
    if not _top_level_ok(data):
        findings.append(
            "lake-manifest.json: top-level fields do not match the expected layout"
        )
    if not isinstance(data, dict) or "packages" not in data:
        return findings
    packages = _entries(data, "packages", "package", "lake-manifest.json")
    mathlib = [pkg for pkg in packages if pkg["name"] == "mathlib"]
    if len(mathlib) != 1 or not _mathlib_matches(mathlib[0], rev):
        findings.append(
            "lake-manifest.json: mathlib entry does not match the pinned requirement"
        )
    findings += [
        f"lake-manifest.json: package {pkg['name']} is not inherited from mathlib"
        for pkg in packages
        if pkg["name"] != "mathlib"
        and not (_entry_ok(pkg) and pkg["inherited"] is True)
    ]
    return findings


def check_structure(
    root: Path,
    libs: list[tuple[str, str]],
    challenge_files: list[str] | None = None,
) -> list[str]:
    """Findings of the integrity gate's structure rules: reserved names, globs,
    orphan `.lean` files, forbidden tokens and the requirement pin. R3, R4 and R7
    cover every project unless `challenge_files` supplies them already scoped."""
    entries = _entries(_lakefile(root), "lean_lib", "[[lean_lib]]", "lakefile.toml")
    if challenge_files is None:
        challenge_files = _challenge_file_findings(root, libs, entries)
    return (
        _lib_findings(libs, entries)
        + _challenge_findings(libs, entries)
        + challenge_files
        + _lakefile_key_findings(root)
        + _module_dir_findings(root, project_libs(libs))
        + _plain_identifier_findings(root, libs)
        + _orphan_findings(root, libs)
        + _token_scan(root, libs)
        + _sanity_reference_findings(root)
        + _audit_list_file_findings(root)
        + _known_bad_findings(root)
        + _require_findings(root)
    )


def _undeclared_dirs(
    root: Path, projects: set[str], challenges: frozenset[str]
) -> list[str]:
    """A directory holding `<Lib>.lean` for a library nothing declares; a declared
    challenge library at the wrong srcDir already has R1's finding."""
    findings = []
    for path in sorted(root.iterdir()):
        if not path.is_dir() or not PROJECT_RE.fullmatch(path.name):
            continue
        lib = lib_name(path.name)
        if (
            (path / f"{lib}.lean").is_file()
            and path.name not in projects
            and lib not in challenges
        ):
            findings.append(f"{path.name}/{lib}.lean: no [[lean_lib]] declares {lib}")
    return findings


def _workflow_findings(root: Path, projects: set[str]) -> list[str]:
    workflows = root / ".github" / "workflows"
    if not workflows.is_dir():
        return []
    findings = []
    for path in sorted(workflows.iterdir()):
        stem = path.stem
        if (
            path.suffix not in (".yml", ".yaml")
            or not PROJECT_RE.fullmatch(stem)
            or stem in REPO_WORKFLOWS
        ):
            continue
        if path.suffix == ".yaml":
            findings.append(
                f".github/workflows/{path.name}: project workflows use .yml"
            )
        elif stem not in projects:
            findings.append(f".github/workflows/{path.name} has no project {stem}")
    return findings


def _srcdir_findings(libs: list[tuple[str, str]]) -> list[str]:
    return [
        f"lakefile.toml: library {lib} has srcDir {src}, expected a kebab-case "
        f"directory whose UpperCamelCase is {lib}"
        for lib, src in project_libs(libs)
        if not _valid_lib(lib, src)
    ]


def check_project_list(root: Path) -> list[str]:
    """Findings where the lakefile, directories, READMEs, CLAUDE.md files and
    workflows do not correspond one to one."""
    libs = declared_libs(root)
    findings = _srcdir_findings(libs)
    findings += _target_findings(root, libs)
    findings += check_structure(root, libs)
    projects = valid_projects(libs)
    for project in projects:
        for rel in (
            f"{project}/{lib_name(project)}.lean",
            f"{project}/README.md",
            f"{project}/CLAUDE.md",
            f".github/workflows/{project}.yml",
        ):
            if not (root / rel).is_file():
                findings.append(f"{rel} is missing")
    findings += _undeclared_dirs(root, set(projects), challenge_names(libs))
    findings += _workflow_findings(root, set(projects))
    return findings


# --- markdown helpers ------------------------------------------------------


def _lines(path: Path) -> list[str]:
    return path.read_text(encoding="utf-8").splitlines()


def _fence_flags(lines: list[str]) -> list[bool]:
    """True for every line inside (or opening or closing) a fenced code block."""
    flags: list[bool] = []
    fence = ""
    for line in lines:
        marker = line.lstrip()[:3]
        if fence:
            flags.append(True)
            if marker == fence:
                fence = ""
        elif marker in ("```", "~~~"):
            fence = marker
            flags.append(True)
        else:
            flags.append(False)
    return flags


def _prose(lines: list[str]) -> list[tuple[int, str]]:
    """(index, line) pairs outside fenced code blocks."""
    flags = _fence_flags(lines)
    return [(i, line) for i, line in enumerate(lines) if not flags[i]]


def _headings(lines: list[str], prefix: str = "## ") -> list[tuple[int, str]]:
    return [
        (i, line[len(prefix) :].strip())
        for i, line in _prose(lines)
        if line.startswith(prefix)
    ]


def _section(lines: list[str], title: str) -> list[str]:
    """Body lines of the `## <title>` section, empty when absent."""
    marks = _headings(lines)
    for pos, (start, name) in enumerate(marks):
        if name == title:
            end = marks[pos + 1][0] if pos + 1 < len(marks) else len(lines)
            return lines[start + 1 : end]
    return []


def _raw_links(lines: list[str]) -> list[str]:
    """Inline `](target)` links and reference-style `[label]: target` definitions."""
    links = []
    for _, line in _prose(lines):
        links += [m.group(1) for m in LINK_RE.finditer(line)]
        definition = DEFINITION_RE.match(line)
        if definition:
            links.append(definition.group(1))
    return links


def _link_failure(root: Path, readme: Path, raw: str, skip_github: bool) -> str | None:
    if SCHEME_RE.match(raw) or raw.startswith("#"):
        return None
    if skip_github and GITHUB_RELATIVE_RE.match(raw):
        return None
    target = unquote(raw).split("#")[0].split("?")[0]
    if not target:
        return None
    where = readme.relative_to(root).as_posix()
    resolved = (readme.parent / target).resolve()
    if not resolved.is_relative_to(root.resolve()):
        return f"{where}: link {raw} leaves the repository"
    if not resolved.exists():
        return f"{where}: link {raw} does not exist"
    return None


def _check_links(root: Path, readme: Path, skip_github: bool = False) -> list[str]:
    failures = []
    for raw in _raw_links(_lines(readme)):
        message = _link_failure(root, readme, raw, skip_github)
        if message:
            failures.append(message)
    return failures


def _split_row(line: str) -> list[str]:
    """Cells of a table row; a backslash-escaped pipe is literal text (GFM)."""
    text = line.strip()
    text = text.removeprefix("|")
    text = text[:-1] if text.endswith("|") and not text.endswith("\\|") else text
    return [cell.strip() for cell in re.split(r"(?<!\\)\|", text)]


def _is_separator_row(line: str) -> bool:
    return all(SEPARATOR_CELL_RE.fullmatch(c) for c in _split_row(line))


def _table_rows(lines: list[str]) -> list[list[str]] | None:
    """Rows (header first, separator dropped) of the `### From math to Lean` table."""
    flags = _fence_flags(lines)
    for i, line in _prose(lines):
        if line.strip() != TABLE_HEADING:
            continue
        rows: list[list[str]] = []
        for j in range(i + 1, len(lines)):
            follow = lines[j]
            if flags[j]:
                if rows:
                    break
            elif re.match(r"#{1,6}\s", follow):
                break
            elif follow.lstrip().startswith("|"):
                cells = _split_row(follow)
                if not all(SEPARATOR_CELL_RE.fullmatch(c) for c in cells):
                    rows.append(cells)
            elif rows:
                break
        return rows or None
    return None


class _EntryCollector:
    """Collects the CommonMark blocks of a References section.

    A paragraph, a list item (with its indented and lazy continuation lines) and a
    table body row are one entry each.
    """

    def __init__(self) -> None:
        self.entries: list[str] = []
        self.open_block = False
        self.header_pending = False

    def end_block(self) -> None:
        self.open_block = self.header_pending = False

    def table_row(self, line: str, text: str) -> None:
        if _is_separator_row(text):
            if self.header_pending:
                self.entries.pop()
            self.end_block()
        else:
            self.entries.append(line)
            self.end_block()
            self.header_pending = True

    def list_item(self, line: str) -> None:
        self.entries.append(line)
        self.open_block, self.header_pending = True, False

    def text(self, line: str, text: str) -> None:
        if self.open_block:
            self.entries[-1] += " " + text
        else:
            self.list_item(line)


def _reference_entries(body: list[str]) -> list[str]:
    """Entries of a References section; HTML comments are not entries and a lone
    `Not applicable:` line is the empty-section marker."""
    collector = _EntryCollector()
    in_comment = False
    for line, fenced in zip(body, _fence_flags(body), strict=True):
        text = line.strip()
        if in_comment or text.startswith("<!--"):
            in_comment = "-->" not in text
        elif fenced or not text or text.startswith("#"):
            collector.end_block()
        elif text.startswith("|"):
            collector.table_row(line, text)
        elif LIST_ITEM_RE.match(line):
            collector.list_item(line)
        else:
            collector.text(line, text)
    entries = collector.entries
    if len(entries) == 1 and entries[0].strip().startswith("Not applicable:"):
        return []
    return entries


# --- project README --------------------------------------------------------


def _check_headings(
    where: str, lines: list[str], expected: tuple[str, ...]
) -> list[str]:
    found = [name for _, name in _headings(lines)]
    if found == list(expected):
        return []
    return [f"{where}: ## headings differ: expected {list(expected)}, found {found}"]


def _check_subheadings(project: str, lines: list[str]) -> list[str]:
    """Each required `###` must sit inside its `##` section; a section that is
    itself missing is the heading finding's business, not reported twice."""
    findings = []
    present = {name for _, name in _headings(lines)}
    for parent, child in REQUIRED_SUBHEADINGS.items():
        body = _section(lines, parent)
        if parent in present and child not in [
            name for _, name in _headings(body, "### ")
        ]:
            findings.append(
                f"{project}/README.md: missing ### {child} under ## {parent}"
            )
    return findings


def _check_badge(project: str, lines: list[str]) -> list[str]:
    marks = _headings(lines)
    head = "\n".join(lines[: marks[0][0]] if marks else lines)
    badge = CI_BADGE.format(p=project)
    if re.search(r"!\[[^\]]*\]\(" + re.escape(badge) + r"\)", head):
        return []
    return [f"{project}/README.md: CI badge for {project} missing before first ##"]


def _check_root_link(project: str, lines: list[str]) -> list[str]:
    """The README links `../README.md` before its first `##` heading."""
    marks = _headings(lines)
    head = lines[: marks[0][0]] if marks else lines
    if any(raw.split("#")[0] == "../README.md" for raw in _raw_links(head)):
        return []
    return [f"{project}/README.md: no link to ../README.md"]


def _check_references(project: str, lines: list[str]) -> list[str]:
    return [
        f"{project}/README.md: reference without an OEIS, DOI, arXiv or ISBN "
        f"identifier: {entry.strip()}"
        for entry in _reference_entries(_section(lines, "References"))
        if not REFERENCE_ID_RE.search(entry)
    ]


def _lean_rows(lines: list[str]) -> tuple[list[list[str]], list[str]]:
    """The body rows of the From math to Lean table and its structural findings:
    a wrong header, or a row whose cell count is not the header's."""
    rows = _table_rows(lines)
    if not rows:
        return [], []
    if rows[0] != TABLE_COLUMNS:
        return [], [
            "From math to Lean table header is not " + " | ".join(TABLE_COLUMNS)
        ]
    findings = [
        f"From math to Lean row has {len(row)} cells, expected {len(TABLE_COLUMNS)}: "
        f"| {' | '.join(row)} |"
        for row in rows[1:]
        if len(row) != len(TABLE_COLUMNS)
    ]
    return [row for row in rows[1:] if len(row) == len(TABLE_COLUMNS)], findings


def _cell_failures(root: Path, project: str, cell: str) -> list[str]:
    """Why a non-dash Lean cell fails: its grammar, or its path."""
    match = CELL_RE.fullmatch(cell)
    if match is None:
        return [f"From math to Lean cell is neither {DASH} nor `<path>:<Name>`: {cell}"]
    base = (root / project).resolve()
    target = (base / match.group(1)).resolve()
    if target.is_relative_to(base) and target.is_file():
        return []
    return [
        f"From math to Lean cell path {match.group(1)} is not a file under {project}/"
    ]


def _check_table(root: Path, project: str, lines: list[str]) -> list[str]:
    rows, findings = _lean_rows(lines)
    lean_cells = [row[2] for row in rows if row[2] != DASH]
    for cell in lean_cells:
        findings += _cell_failures(root, project, cell)
    if not lean_cells and not findings:
        findings.append("From math to Lean table cites no Lean declaration")
    return [f"{project}/README.md: {text}" for text in findings]


def cells(root: Path, project: str) -> list[tuple[str, str]]:
    """`(path, Name)` of each well-formed non-`—` cell, in table order."""
    readme = root / project / "README.md"
    if not readme.is_file():
        return []
    found = []
    for row in _lean_rows(_lines(readme))[0]:
        match = CELL_RE.fullmatch(row[2])
        if match:
            found.append((match.group(1), match.group(2)))
    return found


# --- imports ---------------------------------------------------------------


def _strip_comments(text: str) -> str:
    """`text` with Lean comments blanked: `--` to end of line, and `/- ... -/`,
    which nests; inside a block comment `--` is inert, so `--/` closes it. An
    unterminated block comment swallows the rest of the file. Newlines inside a
    block comment are kept, so a line number in the result is the line in `text`."""
    out: list[str] = []
    depth = i = 0
    while i < len(text):
        pair = text[i : i + 2]
        if depth == 0 and pair == "--":
            end = text.find("\n", i)
            i = len(text) if end == -1 else end
        elif pair == "/-":
            depth, i = depth + 1, i + 2
            out.append(" ")
        elif pair == "-/" and depth > 0:
            depth, i = depth - 1, i + 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def _read_header(text: str) -> tuple[list[tuple[str, int]], int | None]:
    """`(imports, stuck)`: `(module, line)` for each header `import` command, the
    leading run of `module`, `prelude` and import commands with comments and
    whitespace between them, and the line where the run stopped on text that begins
    an import (or a modifier then `import`) but does not parse as one, else None.
    Lines are 1-based in `text` itself, comments included."""
    code = _strip_comments(text)

    def line_of(offset: int) -> int:
        return code.count("\n", 0, offset) + 1

    found: list[tuple[str, int]] = []
    pos = 0
    while match := HEADER_COMMAND_RE.match(code, pos):
        if match.group(1) is not None:
            command = match.start() + len(match.group()) - len(match.group().lstrip())
            found.append((match.group(1), line_of(command)))
        pos = match.end()
    rest = len(code) - len(code[pos:].lstrip())
    stuck = line_of(rest) if IMPORT_START_RE.match(code, rest) else None
    return found, stuck


def _header_import_lines(text: str) -> list[tuple[str, int]]:
    """`(module, line)` for each header `import` command."""
    return _read_header(text)[0]


def _header_imports(text: str) -> list[str]:
    """Modules named by the header's `import` commands, in order."""
    return [module for module, _ in _header_import_lines(text)]


def _first_component(module: str) -> str:
    """The module's first dotted component, with guillemet escapes removed."""
    match = FIRST_COMPONENT_RE.match(module)
    first = match.group() if match else module
    return first.replace("\u00ab", "").replace("\u00bb", "")


def _lean_files(project_dir: Path) -> list[Path]:
    return sorted(
        path
        for path in project_dir.rglob("*.lean")
        if path.is_file()
        and not any(
            part.startswith(".") for part in path.relative_to(project_dir).parts
        )
    )


def _check_imports(root: Path, project: str, projects: list[str]) -> list[str]:
    """An import naming another project's library, or a module under it."""
    others = {lib_name(other): other for other in projects if other != project}
    findings = []
    for path in _lean_files(root / project):
        text = path.read_text(encoding="utf-8")
        rel = path.relative_to(root / project).as_posix()
        for module in _header_imports(text):
            other = others.get(_first_component(module))
            if other is not None:
                findings.append(
                    f"{project}/{rel}: imports {module} from project {other}"
                )
    return findings


def check_project(root: Path, project: str) -> list[str]:
    """Every stage-1 finding for one project; a missing README is reported by
    `check_project_list`, not here."""
    readme = root / project / "README.md"
    if not readme.is_file():
        return []
    lines = _lines(readme)
    findings = _check_headings(f"{project}/README.md", lines, PROJECT_HEADINGS)
    findings += _check_subheadings(project, lines)
    findings += _check_badge(project, lines)
    findings += _check_links(root, readme)
    findings += _check_root_link(project, lines)
    findings += _check_references(project, lines)
    findings += _check_table(root, project, lines)
    findings += _check_imports(root, project, valid_projects(declared_libs(root)))
    return findings


# --- root README -----------------------------------------------------------


def _project_rows(body: list[str]) -> tuple[list[str], list[list[str]]]:
    """Structural findings of the `## Proofs` tables and their body rows."""
    findings: list[str] = []
    rows: list[list[str]] = []
    in_table, topic = False, False
    for line, fenced in zip(body, _fence_flags(body), strict=True):
        text = line.strip()
        if fenced or not text.startswith("|"):
            in_table = False
            topic = topic or (not fenced and text.startswith("### "))
            continue
        cells_ = _split_row(line)
        if not in_table:
            in_table = True
            if cells_ != ROOT_COLUMNS:
                findings.append(
                    "README.md: ## Proofs table header is not "
                    + " | ".join(ROOT_COLUMNS)
                )
            if not topic:
                findings.append(
                    "README.md: ## Proofs table is not under a ### topic heading"
                )
        elif not _is_separator_row(line):
            rows.append(cells_)
    return findings, rows


def _row_project(cell: str) -> str | None:
    """The project a row's first cell links as `<project>/README.md`."""
    for link in LINK_RE.finditer(cell):
        target = link.group(1).split("#")[0].removeprefix("./")
        match = PROJECT_LINK_RE.fullmatch(target)
        if match:
            return match.group(1)
    return None


def _row_findings(rows: list[list[str]], projects: list[str]) -> list[str]:
    findings, seen = [], []
    for row in rows:
        project = _row_project(row[0])
        if project is None:
            findings.append(
                f"README.md: ## Proofs row has no <project>/README.md link: {row[0]}"
            )
        elif project not in projects:
            findings.append(f"README.md: row names undeclared project {project}")
        elif project in seen:
            findings.append(
                f"README.md: project {project} has more than one row under ## Proofs"
            )
        else:
            seen.append(project)
    findings += [
        f"README.md: project {project} has no row under ## Proofs"
        for project in projects
        if project not in seen
    ]
    return findings


def _audit_rows(body: list[str]) -> tuple[list[str], list[list[str]]]:
    """Structural findings of the `## Audits` tables and their body rows."""
    findings: list[str] = []
    rows: list[list[str]] = []
    in_table = False
    for line, fenced in zip(body, _fence_flags(body), strict=True):
        if fenced or not line.strip().startswith("|"):
            in_table = False
            continue
        if not in_table:
            in_table = True
            if _split_row(line) != AUDIT_COLUMNS:
                findings.append(
                    "README.md: ## Audits table header is not "
                    + " | ".join(AUDIT_COLUMNS)
                )
        elif not _is_separator_row(line):
            rows.append(_split_row(line))
    return findings, rows


def audit_families(root: Path) -> list[str]:
    """Every `audits/<family>/` holding an `audit.json`: the audits the README lists."""
    return sorted(p.parent.name for p in (root / "audits").glob("*/audit.json"))


def _row_family(cell: str) -> str | None:
    """The audit family a row's first cell links on the audit site, as a link target."""
    for link in LINK_RE.finditer(cell):
        match = AUDIT_LINK_RE.fullmatch(link.group(1))
        if match:
            return match.group(1)
    return None


def _audit_row_findings(rows: list[list[str]], families: list[str]) -> list[str]:
    findings, seen = [], []
    for row in rows:
        family = _row_family(row[0])
        if family is None:
            findings.append(
                f"README.md: ## Audits row has no {SITE_URL}<family>/ link: {row[0]}"
            )
        elif family not in families:
            findings.append(f"README.md: ## Audits row names unknown audit {family}")
        elif family in seen:
            findings.append(
                f"README.md: audit {family} has more than one row under ## Audits"
            )
        else:
            seen.append(family)
    findings += [
        f"README.md: audit {family} has no row under ## Audits"
        for family in families
        if family not in seen
    ]
    return findings


def check_root(root: Path) -> list[str]:
    """Stage-1 findings for the root README: headings, links, and one-to-one
    correspondences between its project rows and the declared projects, and
    between its audit rows and the audit families."""
    readme = root / "README.md"
    if not readme.is_file():
        return ["README.md is missing"]
    lines = _lines(readme)
    findings = _check_headings("README.md", lines, ROOT_HEADINGS)
    table_findings, rows = _project_rows(_section(lines, "Proofs"))
    findings += table_findings
    findings += _row_findings(rows, valid_projects(declared_libs(root)))
    audit_findings, audit_rows = _audit_rows(_section(lines, "Audits"))
    findings += audit_findings
    findings += _audit_row_findings(audit_rows, audit_families(root))
    return findings + _check_links(root, readme, skip_github=True)


AGENTS_HEADER = [
    "# math-proofs — Agent Instructions",
    "",
    "<!-- Mirrors CLAUDE.md. Keep in sync. -->",
]


HTML_COMMENT_RE = re.compile(r"<!--.*?(?:-->|\Z)", re.DOTALL)


def _shown_lines(path: Path) -> list[str]:
    """The lines of `path` without HTML comments; none when the file is absent."""
    if not path.is_file():
        return []
    return HTML_COMMENT_RE.sub("", path.read_text(encoding="utf-8")).splitlines()


def _linked_files(source: Path, lines: list[str]) -> set[Path]:
    """The files that the links in `lines` of `source`, fenced code aside, point at."""
    targets = [
        unquote(raw).split("#")[0].split("?")[0]
        for raw in _raw_links(lines)
        if not SCHEME_RE.match(raw)
    ]
    return {(source.parent / target).resolve() for target in targets if target}


def _adr_findings(root: Path) -> list[str]:
    """Every `docs/adr/NNNN-*.md` is linked from the root README's ADR section and
    from the ADR index, and every link in the index leads somewhere."""
    adrs = sorted((root / "docs" / "adr").glob("[0-9]" * 4 + "-*.md"))
    readme, index = root / "README.md", root / "docs" / "adr" / "README.md"
    section = _section(_shown_lines(readme), "Architectural Decisions")
    listed = _linked_files(readme, section)
    indexed = _linked_files(index, _shown_lines(index))
    findings = [
        f"README.md: ## Architectural Decisions does not link docs/adr/{adr.name}"
        for adr in adrs
        if adr.resolve() not in listed
    ]
    findings += [
        f"docs/adr/README.md: does not link {adr.name}"
        for adr in adrs
        if adr.resolve() not in indexed
    ]
    return findings + (_check_links(root, index) if index.is_file() else [])


def _mirror_findings(root: Path) -> list[str]:
    """`AGENTS.md` is its own header, then `CLAUDE.md` below the title, line for line."""
    claude, agents = root / "CLAUDE.md", root / "AGENTS.md"
    if not claude.is_file() and not agents.is_file():
        return []
    for path, other in ((claude, agents), (agents, claude)):
        if not path.is_file():
            return [f"{path.name} is missing beside {other.name}"]
    # split, not splitlines: a missing final newline is a difference too
    want = AGENTS_HEADER + claude.read_text(encoding="utf-8").split("\n")[1:]
    have = agents.read_text(encoding="utf-8").split("\n")
    if have == want:
        return []
    pairs = enumerate(itertools.zip_longest(want, have), start=1)
    line = next(number for number, (a, b) in pairs if a != b)
    return [
        (
            f"AGENTS.md:{line}: does not mirror CLAUDE.md; below its {len(AGENTS_HEADER)}"
            "-line header it must equal CLAUDE.md below the title"
        )
    ]


def check_docs_drift(root: Path) -> list[str]:
    """Stage-1 findings where a list or a mirror kept by hand has fallen behind."""
    return _adr_findings(root) + _mirror_findings(root)


# --- stage 2: cell resolution -----------------------------------------------

# Generous: a Mathlib build in a project's CI can be long.
BUILD_TIMEOUT = 1800
CHECK_FILE = Path(".lake") / "readme-check" / "Check.lean"
DIAGNOSTIC_RE = re.compile(r"\b(?:error|warning)\b")
# `path:line:col: kind: message`, the first line of a Lean diagnostic; the lines after
# it, up to the next one, continue its message.
DIAGNOSTIC_HEADER_RE = re.compile(r"^(\S.*?):(\d+):\d+: ([a-z]+): (.*)$")
# Lean decides where a declaration lives: `getModuleIdxFor?` is the whole check.
CHECK_PRELUDE = """\
import Lean
{imports}
set_option autoImplicit false

open Lean in
def expectModule (cell : String) (decl mod : Name) : CoreM Unit := do
  let env ← getEnv
  match env.getModuleIdxFor? decl with
  | none => throwError "cell {{cell}}: unknown declaration"
  | some idx =>
    let actual := env.header.moduleNames[idx.toNat]!
    if actual != mod then
      throwError "cell {{cell}}: declared in {{actual}}"
"""

# (project, path, name) of one README cell.
Cell = tuple[str, str, str]


class ResolutionError(Exception):
    """A build or Lean run failed; `main` reports it as exit 1, after printing any
    `findings` already collected, so none is dropped."""

    def __init__(self, message: str, findings: list[str] | None = None) -> None:
        super().__init__(message)
        self.findings = findings or []


def _module(path: str) -> str:
    """`Probe/A.lean` -> `Probe.A`: the path is relative to the project directory,
    which is the library's srcDir, so it spells Lake's module name."""
    return path.removesuffix(".lean").replace("/", ".")


def _first_error_line(output: str) -> str | None:
    """The first Lean or Lake diagnostic (a line naming an error or warning; under
    `--wfail` a warning such as `declaration uses `sorry`` is what failed the build,
    and it precedes the closing `error: build failed`), else the first non-empty
    line. Lake's `trace:` command echo is never a diagnostic."""
    lines = [line.strip() for line in output.splitlines() if line.strip()]
    diagnostic = (
        line
        for line in lines
        if DIAGNOSTIC_RE.search(line) and not line.startswith("trace:")
    )
    return next(diagnostic, lines[0] if lines else None)


def _kill_group(proc: "subprocess.Popen[str]") -> None:
    """SIGKILL the child's process group and reap it."""
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass  # the group exited before the kill
    proc.communicate()


def _exec(root: Path, argv: list[str]) -> tuple[int, str]:
    """Run `argv` in `root` without git's repository variables (lake runs git on its
    packages, and a worktree hook exports `GIT_DIR`); returns the exit code and
    the combined output. The child leads its own process group, so a timeout or an
    interrupt kills what make and lake spawned, not just the direct child."""
    env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
    try:
        proc = subprocess.Popen(
            argv,
            cwd=root,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            start_new_session=True,
        )
    except OSError as err:
        raise ResolutionError(f"cannot run {argv[0]}: {err}") from err
    with proc:
        try:
            output, _ = proc.communicate(timeout=BUILD_TIMEOUT)
        except BaseException as err:
            # Timeout, Ctrl-C or any other exit: the child leads its own session, so
            # nothing else would stop it and it would outlive the checker.
            _kill_group(proc)
            if isinstance(err, subprocess.TimeoutExpired):
                raise ResolutionError(
                    f"`{' '.join(argv)}` timed out after {BUILD_TIMEOUT} s"
                ) from err
            raise
    return proc.returncode, output


def _exec_checked(root: Path, argv: list[str]) -> None:
    code, output = _exec(root, argv)
    if code != 0:
        detail = _first_error_line(output) or f"`{' '.join(argv)}` exited {code}"
        raise ResolutionError(detail)


def _build(root: Path, project: str, found: list[tuple[str, str]]) -> None:
    """Build the library through `make build` (Mathlib cache rules included), then
    each cited module: a module outside the library's import closure is not built
    by the library target and could otherwise resolve against a stale artifact."""
    makefile = REPO_ROOT / "Makefile"
    lib = f"LIB={lib_name(project)}"
    _exec_checked(root, ["make", "-C", str(root), "-f", str(makefile), "build", lib])
    for module in dict.fromkeys(_module(path) for path, _ in found):
        _exec_checked(root, ["lake", "build", "--wfail", module])


def _check_source(wanted: list[Cell]) -> tuple[str, dict[int, Cell]]:
    """The Check.lean text and the line of each `#eval` mapped to its cell."""
    modules = list(dict.fromkeys(_module(path) for _, path, _ in wanted))
    imports = "\n".join(f"import {module}" for module in modules)
    lines = [*CHECK_PRELUDE.format(imports=imports).splitlines(), ""]
    by_line = {}
    for cell in wanted:
        _, path, name = cell
        module = _module(path)
        lines.append(f'#eval expectModule "{module}:{name}" `{name} `{module}')
        by_line[len(lines)] = cell
    return "\n".join(lines) + "\n", by_line


class LeanError(NamedTuple):
    """One Lean error: where it is, its first line, its message, its continuation."""

    path: str
    line: int
    header: str
    text: str
    rest: list[str]

    def message(self) -> str:
        return "; ".join([self.text, *self.rest])

    def raw(self) -> str:
        return "; ".join([self.header, *self.rest])


def _lean_errors(output: str) -> list[LeanError]:
    """The errors in `output`; lines after an error header, up to the next
    diagnostic, continue it."""
    errors: list[LeanError] = []
    inside = False
    for raw in output.splitlines():
        match = DIAGNOSTIC_HEADER_RE.match(raw)
        if match:
            inside = match.group(3) == "error"
            if inside:
                errors.append(
                    LeanError(
                        match.group(1),
                        int(match.group(2)),
                        raw.strip(),
                        match.group(4),
                        [],
                    )
                )
        elif inside and raw.strip():
            errors[-1].rest.append(raw.strip())
    return errors


def _lean_findings(root: Path, wanted: list[Cell]) -> list[str]:
    """Run the generated Check.lean; each Lean error in it maps back to its cell,
    one finding per cell (the first error's full text). An error that maps to no
    cell, in another file or on a line no cell owns, is a resolution failure, raised
    after the mapped findings so none is dropped."""
    source, by_line = _check_source(wanted)
    target = root / CHECK_FILE
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(source, encoding="utf-8")
    code, output = _exec(root, ["lake", "env", "lean", str(CHECK_FILE)])
    findings: dict[int, str] = {}
    unmapped = []
    for error in _lean_errors(output):
        cell = by_line.get(error.line) if error.path == CHECK_FILE.as_posix() else None
        if cell is None:
            unmapped.append(error.raw())
        elif error.line not in findings:
            project, cell_path, name = cell
            findings[error.line] = (
                f"{project}/README.md: From math to Lean cell {cell_path}:{name} "
                f"does not resolve: {error.message()}"
            )
    ordered = [findings[line] for line in sorted(findings)]
    if unmapped:
        raise ResolutionError("; ".join(unmapped), ordered)
    if code != 0 and not ordered:
        raise ResolutionError(
            _first_error_line(output) or f"`lake env lean` exited {code}"
        )
    return ordered


def resolve_cells(root: Path, projects: list[str]) -> tuple[list[str], int]:
    """Stage 2 for `projects`: `(findings, cells checked)`. Never touches lake
    or make when no project has a cell."""
    per_project = [(project, cells(root, project)) for project in projects]
    per_project = [(project, found) for project, found in per_project if found]
    if not per_project:
        return [], 0
    if shutil.which("lake") is None:
        raise InputError("lake not found; cells cannot be resolved")
    for project, found in per_project:
        _build(root, project, found)
    wanted = [(p, path, name) for p, found in per_project for path, name in found]
    return _lean_findings(root, wanted), len(wanted)


# --- entry point -----------------------------------------------------------


def _parser(root: Path) -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Check the project layout and READMEs."
    )
    parser.add_argument("--root", type=Path, default=root, help="repository root")
    parser.add_argument(
        "--stage",
        type=int,
        choices=(1, 2),
        default=None,
        help="1: structural checks only; 2: cell resolution (default: both)",
    )
    only = parser.add_mutually_exclusive_group()
    only.add_argument("--project", help="run stage 2 for this project only")
    only.add_argument(
        "--list-libs",
        action="store_true",
        help="print one declared project library per line",
    )
    only.add_argument(
        "--list-challenge-libs",
        action="store_true",
        help="print one declared challenge library per line",
    )
    only.add_argument(
        "--challenge-preflight",
        metavar="LIB",
        help=(
            "print the stage-1 findings except the README, CLAUDE.md and workflow "
            "rules (R3, R4 and R7 for this project only); exit 1 if any"
        ),
    )
    only.add_argument(
        "--src-dir",
        metavar="LIB",
        help="print the srcDir of one declared project library",
    )
    only.add_argument(
        "--forbidden-entries",
        metavar="LIB",
        help=(
            "print one `name module` pair per line of the library's forbidden.json "
            "after R4 validation; exit 1 on any finding, 0 with no output when absent"
        ),
    )
    only.add_argument(
        "--manifest-has-mathlib",
        action="store_true",
        help="exit 0 when lake-manifest.json lists mathlib, else 1",
    )
    return parser


def _report(findings: list[str]) -> bool:
    """Print one finding per line; True when there were any."""
    for message in findings:
        print(message)
    return bool(findings)


def _run_preflight(args: argparse.Namespace) -> int:
    findings = challenge_preflight_findings(args.root, args.challenge_preflight)
    for message in findings:
        print(message)
    return 1 if findings else 0


def _run_list(args: argparse.Namespace, libs: list[tuple[str, str]]) -> int:
    if args.forbidden_entries is not None:
        return _run_forbidden_entries(args, libs)
    if args.src_dir is not None:
        return _run_src_dir(args, libs)
    listed = split_libs(libs)[1 if args.list_challenge_libs else 0]
    for lib, _ in listed:
        print(lib)
    return 0


def _run_src_dir(args: argparse.Namespace, libs: list[tuple[str, str]]) -> int:
    src = dict(project_libs(libs)).get(args.src_dir)
    if src is None:
        raise InputError(f"--src-dir {args.src_dir} is not a project library")
    print(src)
    return 0


def _run_forbidden_entries(
    args: argparse.Namespace, libs: list[tuple[str, str]]
) -> int:
    src = dict(project_libs(libs)).get(args.forbidden_entries)
    if src is None:
        raise InputError(
            f"--forbidden-entries {args.forbidden_entries} is not a project library"
        )
    rel = "forbidden.json" if src == "." else f"{src}/forbidden.json"
    if not os.path.lexists(args.root / rel):
        return 0
    entries, findings = _forbidden_load(args.root, src)
    if _report(findings):
        return 1
    for name, module in entries.items():
        print(f"{name} {module}")
    return 0


def _run(args: argparse.Namespace) -> int:
    if not args.root.is_dir():
        raise InputError(f"{args.root}: not a directory")
    if args.manifest_has_mathlib:
        return 0 if manifest_has_mathlib(args.root) else 1
    if args.challenge_preflight is not None:
        return _run_preflight(args)
    libs = declared_libs(args.root)
    if (
        args.list_libs
        or args.list_challenge_libs
        or args.src_dir is not None
        or args.forbidden_entries is not None
    ):
        return _run_list(args, libs)
    projects = valid_projects(libs)
    if args.project is not None and args.project not in projects:
        raise InputError(f"--project {args.project} is not a declared project")
    findings = (
        check_project_list(args.root)
        + check_root(args.root)
        + check_docs_drift(args.root)
    )
    for project in projects:
        findings += check_project(args.root, project)
    if _report(findings):
        return 1
    resolved = 0
    if args.stage != 1:
        scope = projects if args.project is None else [args.project]
        findings, resolved = resolve_cells(args.root, scope)
        if _report(findings):
            return 1
    print(f"{len(projects)} projects checked, {resolved} cells resolved")
    return 0


def main(argv: list[str], root: Path = REPO_ROOT) -> int:
    args = _parser(root).parse_args(argv)
    try:
        return _run(args)
    except InputError as err:
        print(f"check_project_readmes: {err}", file=sys.stderr)
        return 2
    except ResolutionError as err:
        for finding in err.findings:
            print(finding)
        print(f"check_project_readmes: cell resolution failed: {err}", file=sys.stderr)
        return 1
    except Exception:
        # Fail closed: an uncaught crash exits 1, which `--manifest-has-mathlib`
        # defines as "no mathlib", so `make build` would skip the cache and pass.
        # The last traceback line is "<Type>: <msg>"; the logger adds the full traceback.
        summary = traceback.format_exc().splitlines()[-1]
        logging.getLogger(__name__).exception(
            "check_project_readmes: internal error: %s", summary
        )
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
